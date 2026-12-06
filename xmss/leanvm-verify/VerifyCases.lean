import Lean.Data.Json
import Statement.LeanXmss

/-!
Runs the `verify` of leanVM's statement of leanXMSS on directories of `verify` cases and on files
of signatures, for `xmss/leanvm-verify.sh`.

An argument is a directory with a directory per case, which has a `data.yaml` in the flat form
of leanVM's cases: the public key, the message and the signature in single quotes, in this order,
and then the output.

An argument that ends in `.json` is a file of signatures, as `leanxmss_pop.json` is. It is read
as JSON. Every object that has a `signature`, at any depth, has an `xmssPubkey`, a `message` and
`verifies`, which says whether the signature verifies.

The answer is `null` for a field of the wrong length, and otherwise what
`LeanXmss.verifyWithKeccak` returns. The statement takes a key, a message and a signature as
values, which have no wrong length, so the lengths are checked here. It prints the cases whose
output is another one and the signatures whose answer isn't the one that `verifies` says, and
fails if there is any.
-/

open HashSig (Digest PublicKey)

def nibble (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

/-- The bytes of a `0x` hex string. -/
def unhex (text : String) : Option ByteArray := do
  let digits ← match text.toList with
    | '0' :: 'x' :: digits => some digits.toArray
    | _ => none
  if digits.size % 2 ≠ 0 then none
  let mut bytes := ByteArray.empty
  for i in [0:digits.size / 2] do
    bytes := bytes.push ((← nibble digits[2 * i]!) * 16 + (← nibble digits[2 * i + 1]!))
  return bytes

/-- Whether `text` ends with `field`, which is the name of a field and its colon. -/
def namesField (text field : String) : Bool :=
  (text.splitOn field).getLast? == some " "

/-- The three fields of a case and its output, from its `data.yaml`. -/
def parse (text : String) : Option (ByteArray × ByteArray × ByteArray × String) := do
  let [first, key, second, message, third, signature, rest] := text.splitOn "'" | none
  if !(namesField first "public_key:" && namesField second "message:"
      && namesField third "signature:") then none
  let [_, output] := rest.splitOn "output: " | none
  let output := String.ofList (output.toList.takeWhile Char.isAlpha)
  return (← unhex key, ← unhex message, ← unhex signature, output)

/-- The `count` bytes at `offset` as a little-endian number. -/
def numberAt (bytes : ByteArray) (offset count : Nat) : Nat :=
  (bytes.extract offset (offset + count)).toList.foldr (fun byte rest ↦ byte.toNat + 256 * rest) 0

/-- The 16 bytes at `offset`. -/
def digestAt (bytes : ByteArray) (offset : Nat) : Digest :=
  BitVec.ofNat 128 (numberAt bytes offset 16)

/-- A public key from its 32 bytes: the root, and then the public parameter. -/
def publicKeyOf (bytes : ByteArray) : PublicKey := ⟨digestAt bytes 0, digestAt bytes 16⟩

/-- A signature from its 1556 bytes: the leaf index in 4 bytes, the randomizer, the 64 chain
values, and the 32 siblings of the path from the leaf up. -/
def signatureOf (bytes : ByteArray) : LeanXmss.Signature :=
  ⟨(BitVec.ofNat 32 (numberAt bytes 0 4)).toFin,
    digestAt bytes 4,
    fun chain ↦ digestAt bytes (20 + 16 * chain.val),
    fun level ↦ digestAt bytes (20 + 16 * 64 + 16 * level.val)⟩

def answer (key message signature : ByteArray) : String :=
  if key.size ≠ 32 ∨ message.size ≠ 32 ∨ signature.size ≠ 1556 then "null"
  else if LeanXmss.verifyWithKeccak (publicKeyOf key) (BitVec.ofNat 256 (numberAt message 0 32))
      (signatureOf signature) then "true"
  else "false"

/-- Every object of a JSON value that has a `signature`, at any depth. Lean keeps the fields of
an object by name, so they aren't in the order of the file. -/
partial def signed (value : Lean.Json) : Array Lean.Json :=
  match value with
  | .arr items => items.flatMap signed
  | .obj fields =>
    let inside := fields.foldl (fun found _ field ↦ found ++ signed field) #[]
    if (value.getObjVal? "signature").isOk then #[value] ++ inside else inside
  | _ => #[]

/-- The bytes of the hex string in the field `name` of an object. -/
def bytesOf (object : Lean.Json) (name : String) : Option ByteArray :=
  (object.getObjValAs? String name).toOption >>= unhex

/-- Runs the cases of a directory, and returns how many have another output than leanVM's. -/
def checkCases (dir : String) : IO Nat := do
  let entries := (← System.FilePath.readDir dir).qsort (·.fileName < ·.fileName)
  let mut cases := 0
  let mut wrong := 0
  for entry in entries do
    let file := entry.path / "data.yaml"
    if !(← file.pathExists) then continue
    let some (key, message, signature, expected) := parse (← IO.FS.readFile file)
      | throw (IO.userError s!"{file} isn't a verify case")
    cases := cases + 1
    let got := answer key message signature
    if got ≠ expected then
      wrong := wrong + 1
      IO.println s!"{entry.fileName}: leanVM says {got}, the case says {expected}"
  if cases = 0 then throw (IO.userError s!"no cases in {dir}")
  IO.println s!"{dir}: {cases} cases"
  return wrong

/-- Runs the signatures of a file, and returns how many have another answer than the file says. -/
def checkSignatures (file : String) : IO Nat := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let objects := signed json
  if objects.isEmpty then throw (IO.userError s!"{file} has no signatures")
  let mut wrong := 0
  for object in objects do
    -- Each object has a key of its own, which says where it is in the file.
    let .ok name := object.getObjValAs? String "xmssPubkey"
      | throw (IO.userError s!"{file}: a signature with no xmssPubkey")
    let entry := s!"{file}, the signature under {name}"
    let some key := unhex name | throw (IO.userError s!"{entry}: its key isn't hex")
    let some message := bytesOf object "message"
      | throw (IO.userError s!"{entry}: no message in hex")
    let some signature := bytesOf object "signature"
      | throw (IO.userError s!"{entry}: no signature in hex")
    let .ok verifies := object.getObjValAs? Bool "verifies"
      | throw (IO.userError s!"{entry}: it doesn't say whether it verifies")
    let got := answer key message signature
    if (got == "true") ≠ verifies then
      wrong := wrong + 1
      IO.println s!"{entry}: leanVM says {got}, and the file says that verifies is {verifies}"
  IO.println s!"{file}: {objects.size} signatures"
  return wrong

def main (paths : List String) : IO UInt32 := do
  let mut wrong := 0
  for path in paths do
    wrong := wrong + (← if path.endsWith ".json" then checkSignatures path else checkCases path)
  if wrong ≠ 0 then
    IO.eprintln s!"error: leanVM's verify gives another answer than expected {wrong} times"
    return 1
  return 0

import EthLib.Cryptography.Exports.Xmss

/-!
Runs EthLib's leanXMSS `verify` on directories of `verify` cases and on files of signatures, for
`xmss/ethlib-verify.sh`.

An argument is a directory with a directory per case, which has a `data.yaml` in the flat form
of EthLib's cases: the public key, the message and the signature in single quotes, in this order,
and then the output.

An argument that ends in `.json` is a file of signatures, as `leanxmss_pop.json` is: each of its
objects has an `xmssPubkey`, a `message` and a `signature`, in this order, and the signature
has to verify.

The answer is the one of `verifyExport`, which EthLib's Python binding calls: `null` for a field
of the wrong length, and otherwise whether the signature verifies. It prints the cases whose
output is another one and the signatures that don't verify, and fails if there is any.
-/

open EthLib.Cryptography.Xmss.Exports (verifyExport)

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

def answer (key message signature : ByteArray) : String :=
  match verifyExport key message signature with
  | .ok 1 => "true"
  | .ok _ => "false"
  | .error _ => "null"

/-- The string field `name` of `text`, which is JSON as the generator of `xmss/` writes it. If
there are several, it is the first one. -/
def field (text name : String) : Option String :=
  match text.splitOn s!"\"{name}\": \"" with
  | _ :: rest :: _ => (rest.splitOn "\"").head?
  | _ => none

/-- The key, the message and the signature of every object of a file of signatures. -/
def signatures (text : String) : Option (List (ByteArray × ByteArray × ByteArray)) :=
  ((text.splitOn "\"xmssPubkey\": \"").drop 1).mapM fun object => do
    let key ← (object.splitOn "\"").head?
    return (← unhex key, ← unhex (← field object "message"), ← unhex (← field object "signature"))

/-- Runs the cases of a directory, and returns how many have another output than EthLib's. -/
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
      IO.println s!"{entry.fileName}: EthLib says {got}, the case says {expected}"
  if cases = 0 then throw (IO.userError s!"no cases in {dir}")
  IO.println s!"{dir}: {cases} cases"
  return wrong

/-- Runs the signatures of a file, and returns how many EthLib doesn't accept. -/
def checkSignatures (file : String) : IO Nat := do
  let text ← IO.FS.readFile file
  let some signed := signatures text | throw (IO.userError s!"{file} isn't a file of signatures")
  -- An object without one of the three fields would take the field of the next object.
  if signed.isEmpty ∨ signed.length + 1 ≠ (text.splitOn "\"signature\": \"").length
      ∨ signed.length + 1 ≠ (text.splitOn "\"message\": \"").length then
    throw (IO.userError s!"{file} isn't a file of signatures")
  let mut wrong := 0
  let mut index := 0
  for (key, message, signature) in signed do
    let got := answer key message signature
    if got ≠ "true" then
      wrong := wrong + 1
      IO.println s!"{file}, signature {index}: EthLib says {got}, and it has to verify"
    index := index + 1
  IO.println s!"{file}: {signed.length} signatures"
  return wrong

def main (paths : List String) : IO UInt32 := do
  let mut wrong := 0
  for path in paths do
    wrong := wrong + (← if path.endsWith ".json" then checkSignatures path else checkCases path)
  if wrong ≠ 0 then
    IO.eprintln s!"error: EthLib's verify gives another answer than expected {wrong} times"
    return 1
  return 0

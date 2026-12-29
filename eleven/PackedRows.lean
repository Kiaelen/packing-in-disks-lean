module
public meta import Init.Meta
public import ElevenTable

public section

/-!
# Inline syntax for packed matrix rows

The elaborated result is an ordinary term built from if-then-else,
an optional prior row and two natural-number literals per new row.
No files or external processes are accessed. The stored words are
an untrusted shorthand. Every use of a table is checked separately
by the same Lean theorems as an explicitly written table.
-/

namespace ElevenPilot.Path.PackedRows
open Lean

/-- Groups of 128 little-endian 16-bit words. A length word below 32768
introduces a literal run. Larger length words introduce a back-reference,
whose next word specifies the positive distance. -/
private meta def unpack (blocks : Array NumLit) (count size : Nat) : MacroM (Array Nat) := do
  if count > blocks.size*128 || size > 4000000 then
    Macro.throwError "invalid packed size"
  let mut data := Array.emptyWithCapacity size
  let mut pos := 0
  let mut literal := 0
  let mut repeatLen := 0
  for block in blocks do
    let mut bits := block.getNat
    for _ in [0:128] do
      if pos >= count then break
      pos := pos+1
      let item := bits &&& 65535
      bits := bits >>> 16
      if literal > 0 then
        if data.size ≥ size then Macro.throwError "excess literals"
        data := data.push item
        literal := literal-1
      else if repeatLen > 0 then
        if item == 0 || data.size < item || data.size+repeatLen > size then
          Macro.throwError "invalid back-reference"
        for _ in [0:repeatLen] do
          let word := data[data.size-item]!
          data := data.push word
        repeatLen := 0
      else if item ≥ 32768 then
        repeatLen := item-32768
      else
        literal := item
  if data.size != size || literal != 0 || repeatLen != 0 then
    Macro.throwError "wrong decoded size"
  return data

private meta def lanes (data : Array Nat) (start width : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [0:width] do
    x := (x <<< 20) + data[start+width-1-i]!
  return x

private meta def term (index prior : Term) (data : Array Nat) (width pos : Nat) :
    Nat → MacroM (Term × Nat)
  | 0 => Macro.throwError "excessive tree depth"
  | d+1 => do
    if pos ≥ data.size then Macro.throwError "missing tree node"
    let tag := data[pos]!
    if tag == 1 then return (prior,pos+1)
    if tag == 0 then
      if pos+1+2*width > data.size then Macro.throwError "incomplete row"
      let lo : Term := quote (lanes data (pos+1) width)
      let hi : Term := quote (lanes data (pos+1+width) width)
      let row ← `((⟨$lo,$hi⟩ : ElevenPilot.Path.Row))
      return (row,pos+1+2*width)
    let (a,n) ← term index prior data width (pos+1) d
    let (b,m) ← term index prior data width n d
    let k : Term := quote (tag-2)
    let next ← `(if $index < $k then $a else $b)
    return (next,m)

macro "packedRows%(" index:term "," prior:term "," width:num "," count:num ","
    size:num "," "[" blocks:num,* "]" ")" : term => do
  let data ← unpack blocks.getElems count.getNat size.getNat
  let (result,stop) ← term index prior data width.getNat 0 32
  if stop != data.size then Macro.throwError "unused packed words"
  return result

end ElevenPilot.Path.PackedRows

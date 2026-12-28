module

public import GridBounds

@[expose] public section

/-!
A rational witness for the eleven-square bound, verified by integer arithmetic.
The constants below were independently rounded from the algebraic solution
of the contact equations after placing square 7 in the horizontal frame.
The construction uses a slight expansion of centers and rational frames.

The starting geometry for those equations is Kovacic's arrangement.
Packing Arena credits its source coordinates to Yanis Gomes, CC BY 4.0.
https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json
https://creativecommons.org/licenses/by/4.0/
-/
namespace Eleven

/-- Oriented first axis (u/d,v/d) and local center (a/D,b/D). -/
structure Datum where
  u : ℤ
  v : ℤ
  d : ℤ
  a : ℤ
  b : ℤ

def D : ℤ := 10000000000000000000000000000
def B : ℤ := 22138668461332864488400430000

def table (i : Fin 11) : Datum :=
  match i.val with
  | 0 => ⟨1,0,1,14762294617007536925670616280,-4978594726283325263844728220⟩
  | 1 => ⟨1,0,1,4762294617007536925670616180,-5401841942189934866370944318⟩
  | 2 => ⟨1,0,1,14740619989775855090404312097,5021405273716674736155271880⟩
  | 3 => ⟨353630881393195853383791813253,-188362244337121817852494895004,400668360825566227498122340045,-16566655773225816978692841180,0⟩
  | 4 => ⟨799375538448942534128039934545,-342982411975968715910318743632,869849519397113843194943389393,0,16566655773225816978692841180⟩
  | 5 => ⟨1,0,1,-6404333265725451125352779226,-13975295096653499174952900688⟩
  | 6 => ⟨1,0,1,-5237705382992463074329383920,-3500000000000000000000000035⟩
  | 7 => ⟨799375538448942534128039934545,-342982411975968715910318743632,869849519397113843194943389393,-329532166546525880510906612,6566655773225816978692841080⟩
  | 8 => ⟨1,0,1,3595666734274548874647220874,-15401841942189934866370944418⟩
  | 9 => ⟨1,0,1,-15237705382992463074329384020,-3975295096653499174952900588⟩
  | _ => ⟨353630881393195853383791813253,-188362244337121817852494895004,400668360825566227498122340045,-11282525640723384459625591206,10000000000000000000000000100⟩

abbrev Axis := ℤ × ℤ

def axis (p q : Datum) (i : Fin 8) : Axis :=
  match i.val with
  | 0 => (p.u,p.v)
  | 1 => (-p.u,-p.v)
  | 2 => (-p.v,p.u)
  | 3 => (p.v,-p.u)
  | 4 => (q.u,q.v)
  | 5 => (-q.u,-q.v)
  | 6 => (-q.v,q.u)
  | _ => (q.v,-q.u)

def ca (p : Datum) (e : Axis) : ℤ := e.1*p.u+e.2*p.v
def cb (p : Datum) (e : Axis) : ℤ := e.2*p.u-e.1*p.v
def center (p : Datum) (e : Axis) : ℤ := ca p e*p.a+cb p e*p.b
def width (p : Datum) (e : Axis) : ℤ := |ca p e|+|cb p e|

abbrev Fits (p : Datum) : Prop := 0 < p.d ∧ p.u^2+p.v^2=p.d^2 ∧
  (2*|p.a|+D)^2+(2*|p.b|+D)^2 < (2*B)^2

abbrev Gap (p q : Datum) (e : Axis) : Prop :=
  (2*center p e+D*width p e)*q.d < (2*center q e-D*width q e)*p.d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem all_fit : ∀ i, Fits (table i) := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem all_separated : ∀ i j : Fin 11, i < j →
    ∃ k, Gap (table i) (table j) (axis (table i) (table j) k) := by decide +kernel

end Eleven

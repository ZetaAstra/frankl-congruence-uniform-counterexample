import ConBase
namespace Zeta.Segovia29.Uniform
set_option maxHeartbeats 200000000
set_option maxRecDepth 300000
/-- A constructive finite decision procedure; the affirmative existence proof
is in Prop and the branch is decided solely by finite universal enumeration. -/
instance decideFinExists {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  if h : ∀ i, ¬p i then isFalse (fun ⟨i,hi⟩ => h i hi)
  else isTrue (Classical.byContradiction (fun no => h (fun i hi => no ⟨i,hi⟩)))

abbrev Id := Fin 29
def maskOf (i : Id) : Mask := (#[0,1,32,33,35,37,39,64,65,73,81,89,96,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,127] : Array Mask)[i.val]!
def gate (i : Gen) : Gen := if i.val ≤ 2 then 5 else 6
def extra (i : Gen) := 0 < i.val && i.val < 5
def bitJoin (i : Gen) (f : Gen → Bool) : Bool :=
  f i || (extra i && f 0 && f (gate i))
theorem bitForm : ∀ (x y : Point) (i : Gen),
    present (cup x y) i = bitJoin i (fun j => present x j || present y j) ∧
    present (cap x y) i = (present x i && present y i) := by decide
theorem gateKept : ∀ (a : Id) (i : Gen), kept (maskOf a) i = true → extra i = true →
    kept (maskOf a) 0 = true ∧ kept (maskOf a) (gate i) = true := by decide

def probe (m : Mask) := (#[0,0,46,494,46,494,46,494,51,639,46,494,46,494,46,494,51,639,46,494,46,494,46,494,51,639,46,494,46,494,46,494,0,0,46,0,46,0,46,0,51,639,46,639,46,639,46,639,51,639,46,639,46,639,46,639,51,639,46,639,46,639,46,639,0,0,46,494,46,494,46,494,51,0,46,494,46,494,46,494,51,0,46,494,46,494,46,494,51,0,46,494,46,494,46,494,0,0,46,0,46,0,46,0,51,0,46,0,46,0,46,0,51,0,46,0,46,0,46,0,51,0,46,0,46,0,46,0] : Array Nat)[m.val]!
def probed (m : Mask) : Point × Point × Point :=
  (Fin.ofNat (probe m / 841), Fin.ofNat ((probe m / 29) % 29),Fin.ofNat (probe m % 29))
def Bad (m : Mask) : Prop :=
  let (x,y,z) := probed m
  key m x = key m y ∧ key m (cup x z) ≠ key m (cup y z)
instance (m : Mask) : Decidable (Bad m) := by unfold Bad; dsimp only; infer_instance
theorem listOrProbe : ∀ m : Mask, (∃ i, maskOf i = m) ∨ Bad m := by decide

def LEcode (a b : Id) := ∀ i : Gen, kept (maskOf a) i = false → kept (maskOf b) i = false
instance (a b : Id) : Decidable (LEcode a b) := inferInstanceAs (Decidable (∀ _ : Gen, _))
theorem modelFits : ∀ (a : Id) (i : Gen), kept (maskOf a) i = false ↔
    key (maskOf a) (germ i) = key (maskOf a) (foot i) := by decide
theorem codeAntisymm : ∀ a b : Id, LEcode a b → LEcode b a → a = b := by decide
end Zeta.Segovia29.Uniform

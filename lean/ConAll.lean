import ConReal
import ConMasks

namespace Zeta.Segovia29.Uniform
set_option maxHeartbeats 200000000
set_option maxRecDepth 300000

theorem keyExt {m : Mask} {x y : Point} :
    key m x = key m y ↔ ∀ i, kept m i = true → present x i = present y i := by
  constructor
  · intro e i hi
    have a := congrArg (fun (z : Nat) => z.testBit i.val) e
    simp only [key,Nat.testBit_and] at a
    change (present x i && kept m i) = (present y i && kept m i) at a
    simpa [hi] using a
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [key,Nat.testBit_and]
    by_cases hn : n < 7
    · let i : Gen := ⟨n,hn⟩
      change (present x i && kept m i) = (present y i && kept m i)
      cases t : kept m i with
      | false => simp
      | true => simp [h i t]
    · have limit : m.val < 2 ^ n := Nat.lt_of_lt_of_le m.isLt
          (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ n))
      simp [Nat.testBit_lt_two_pow limit]

def model (a : Id) : Con where
  r x y := key (maskOf a) x = key (maskOf a) y
  eqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  join_congr := by
    intro x y u v h g
    apply keyExt.mpr
    intro i hi
    rw [(bitForm x u i).1, (bitForm y v i).1]
    have b (j : Gen) (hj : kept (maskOf a) j = true) :
        (present x j || present u j) = (present y j || present v j) := by
      rw [keyExt.mp h j hj,keyExt.mp g j hj]
    cases e : extra i with
    | false => simp [bitJoin,e,b i hi]
    | true =>
      obtain ⟨b0,bg⟩ := gateKept a i hi e
      simp [bitJoin,e,b i hi,b 0 b0,b _ bg]
  meet_congr := by
    intro x y u v h g
    apply keyExt.mpr
    intro i hi
    rw [(bitForm x u i).2,(bitForm y v i).2,keyExt.mp h i hi,keyExt.mp g i hi]

theorem conExt {A B : Con} (h : ∀ x y, A.r x y ↔ B.r x y) : A = B := by
  cases A with
  | mk a ea ja ma =>
    cases B with
    | mk b eb jb mb =>
      have eq : a = b := funext (fun x => funext (fun y => propext (h x y)))
      subst b
      rfl

theorem allCongruences (R : Con) : ∃ i, R = model i := by
  obtain ⟨m,fit⟩ := hasMask R
  rcases listOrProbe m with ⟨i,h⟩ | fail
  · subst m
    exact ⟨i,conExt (conRepresentation fit)⟩
  · obtain ⟨eq,n⟩ := fail
    have e := (conRepresentation fit _ _).mpr eq
    exact False.elim (n (preserveKey fit (R.join_congr e (R.eqv.refl (probed m).2.2))))

def Le (A B : Con) := ∀ x y, A.r x y → B.r x y
theorem orderRepresentation (a b : Id) : Le (model a) (model b) ↔ LEcode a b := by
  constructor
  · intro le i h
    exact (modelFits b i).mpr (le _ _ ((modelFits a i).mp h))
  · intro le x y h
    have d : ∀ i, kept (maskOf a) i = false → (model b).r (germ i) (foot i) :=
      fun i hi => (modelFits b i).mp (le i hi)
    exact fromKey d h

theorem modelInjective {a b : Id} (h : model a = model b) : a = b := by
  apply codeAntisymm
  · apply (orderRepresentation _ _).mp
    rw [h]
    exact fun _ _ e => e
  · apply (orderRepresentation _ _).mp
    rw [h]
    exact fun _ _ e => e

#print axioms allCongruences
#print axioms orderRepresentation
#print axioms modelInjective

end Zeta.Segovia29.Uniform

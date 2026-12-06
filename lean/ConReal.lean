import ConDescent

namespace Zeta.Segovia29.Uniform
set_option maxRecDepth 300000
set_option maxHeartbeats 200000000

private theorem sevenCases : ∀ j : Gen, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide

theorem hasMask (R : Con) : ∃ m, Fits m R := by
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  let f (i : Gen) := !decide (R.r (germ i) (foot i))
  refine ⟨pack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6), ?_⟩
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    exact sevenCases i
  rw [packBits]
  rcases h with h|h|h|h|h|h|h <;> subst i <;>
    change ((!decide _) = false ↔ _) <;> simp

theorem preserveKey {R : Con} {m : Mask} (fit : Fits m R) {x y} (h : R.r x y) :
    key m x = key m y := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [key, Nat.testBit_and]
  by_cases hs : n < 7
  · let i : Gen := ⟨n,hs⟩
    change (present x i && kept m i) = (present y i && kept m i)
    cases hk : kept m i with
    | false => simp
    | true =>
      have hp := R.join_congr (R.meet_congr h (R.eqv.refl (germ i))) (R.eqv.refl (foot i))
      rw [isolate, isolate] at hp
      have ne : ¬R.r (germ i) (foot i) := by
        intro e
        have z := (fit i).mpr e
        simp [hk] at z
      have rev : ¬R.r (foot i) (germ i) := fun h' => ne (R.eqv.symm h')
      cases hx : present x i <;> cases hy : present y i <;> simp_all
  · have lim : m.val < 2 ^ n := Nat.lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ n))
    simp [Nat.testBit_lt_two_pow lim]

theorem descend {R : Con} (x y : Point)
    (bad : ∀ i, present x i = true → present y i = false → R.r (germ i) (foot i)) :
    R.r x (cap x y) := by
  rcases descentData x y with h | ⟨lt,cm,le,hx,hy,hg,hf⟩
  · rw [h]
    exact R.eqv.refl _
  · have e := R.join_congr (R.eqv.refl (prev x y)) (bad _ hx hy)
    rw [hg,hf] at e
    have e' := descend (R := R) (prev x y) y
      (fun i hxy => bad i (belowImplies le i hxy))
    exact R.eqv.trans e (cm ▸ e')
termination_by x.val
decreasing_by exact lt

theorem fromKey {R : Con} {m : Mask}
    (d : ∀ i, kept m i = false → R.r (germ i) (foot i))
    {x y : Point} (eq : key m x = key m y) : R.r x y := by
  have step : ∀ {u v}, key m u = key m v → R.r u (cap u v) := by
    intro u v he
    apply descend
    intro i hu hv
    apply d
    have hh := congrArg (fun (n : Nat) => n.testBit i.val) he
    change (code u &&& m.val).testBit i.val = (code v &&& m.val).testBit i.val at hh
    simp only [Nat.testBit_and] at hh
    change (present u i && kept m i) = (present v i && kept m i) at hh
    simpa only [hu,hv,Bool.true_and,Bool.false_and] using hh
  have c : cap x y = cap y x := by
    apply congrArg hull
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_and, Bool.and_comm]
  exact R.eqv.trans (step eq) (c.symm ▸ R.eqv.symm (step eq.symm))

theorem conRepresentation {m : Mask} {R : Con} (fit : Fits m R) (x y : Point) :
    R.r x y ↔ key m x = key m y :=
  ⟨preserveKey fit,fromKey (fun i => (fit i).mp)⟩

end Zeta.Segovia29.Uniform

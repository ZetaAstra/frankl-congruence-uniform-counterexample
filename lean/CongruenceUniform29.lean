import ConAll
import ConEdges

/-! Congruence uniformity, using the standard greatest-proper-predecessor
characterization of nonzero join-irreducibility in a finite lattice. The
quantification over congruences below is over all compatible equivalence
relations on the original 29 points. -/
namespace Zeta.Segovia29.Uniform

set_option maxRecDepth 300000
set_option maxHeartbeats 200000000

def ConJI (R : Con) : Prop := ∃ L : Con,
  Le L R ∧ ¬ Le R L ∧ ∀ A : Con, Le A R → ¬ Le R A → Le A L
def Princ (R : Con) (x y : Point) : Prop :=
  R.r x y ∧ ∀ T : Con, T.r x y → Le R T
theorem representsJI (a : Id) : ConJI (model a) ↔ CodeJI a := by
  constructor
  · rintro ⟨L,hl,hn,hm⟩
    obtain ⟨l,rfl⟩ := allCongruences L
    refine ⟨l,(orderRepresentation _ _).mp hl, fun h => hn ((orderRepresentation _ _).mpr h),?_⟩
    intro j s t
    exact (orderRepresentation _ _).mp (hm (model j) ((orderRepresentation _ _).mpr s)
      (fun h => t ((orderRepresentation _ _).mp h)))
  · rintro ⟨l,hl,hn,hm⟩
    refine ⟨model l,(orderRepresentation _ _).mpr hl,
      fun h => hn ((orderRepresentation _ _).mp h),?_⟩
    intro R s t
    obtain ⟨j,rfl⟩ := allCongruences R
    exact (orderRepresentation _ _).mpr (hm j ((orderRepresentation _ _).mp s)
      (fun h => t ((orderRepresentation _ _).mpr h)))

theorem representsPrinc (a : Id) (x y : Point) : Princ (model a) x y ↔ CodePrinc a x y := by
  constructor
  · rintro ⟨col,small⟩
    exact ⟨col,fun b h => (orderRepresentation _ _).mp (small (model b) h)⟩
  · rintro ⟨col,small⟩
    refine ⟨col,?_⟩
    intro R h
    obtain ⟨j,rfl⟩ := allCongruences R
    exact (orderRepresentation _ _).mpr (small j h)

/-- The principal-congruence assignment on the specified irreducible edges
is a bijection to the join-irreducible congruences. -/
def EdgeBijection (edge : Point × Point → Bool) : Prop :=
  (∀ p, edge p = true → ∃ R, Princ R p.1 p.2 ∧ ConJI R) ∧
  (∀ R, ConJI R → ∃ p, edge p = true ∧ Princ R p.1 p.2 ∧
    ∀ q, edge q = true → Princ R q.1 q.2 → q = p)

theorem principalUnique {R T : Con} {x y : Point} (h : Princ R x y) (g : Princ T x y) : R = T :=
  conExt (fun a b => ⟨h.2 T g.1 a b, g.2 R h.1 a b⟩)

theorem bijectionOfTables (edge : Point × Point → Bool) (pairs : Gen → Point × Point)
    (cover : ∀ x y, edge (x,y) = true ↔ ∃ i, pairs i = (x,y))
    (principal : ∀ i a, CodePrinc a (pairs i).1 (pairs i).2 ↔ a = principalId i) :
    EdgeBijection edge := by
  constructor
  · rintro ⟨x,y⟩ e
    obtain ⟨i,eq⟩ := (cover x y).mp e
    have h := (representsPrinc (principalId i) _ _).mpr ((principal i _).mpr rfl)
    rw [eq] at h
    exact ⟨model (principalId i), h, (representsJI _).mpr ((jiTable _).mpr ⟨i,rfl⟩)⟩
  · intro R ji
    obtain ⟨a,rfl⟩ := allCongruences R
    obtain ⟨i,rfl⟩ := (jiTable a).mp ((representsJI a).mp ji)
    refine ⟨pairs i, (cover _ _).mpr ⟨i,rfl⟩,
      (representsPrinc _ _ _).mpr ((principal i _).mpr rfl),?_⟩
    rintro ⟨x,y⟩ e p
    obtain ⟨j,eq⟩ := (cover x y).mp e
    have p' := (representsPrinc _ _ _).mp p
    have ep : (pairs j).1 = x := congrArg Prod.fst eq
    have eq' : (pairs j).2 = y := congrArg Prod.snd eq
    rw [←ep,←eq'] at p'
    have same := principalId_inj i j ((principal j _).mp p')
    exact eq.symm.trans (congrArg pairs same.symm)

/-- Both canonical maps are bijections on the actual lattice of congruences. -/
theorem congruenceUniform : EdgeBijection jEdge ∧ EdgeBijection mEdge :=
  ⟨bijectionOfTables jEdge jPair edgeTables.1 principalTables.1,
   bijectionOfTables mEdge mPair edgeTables.2 principalTables.2⟩

#print axioms principalUnique
#print axioms congruenceUniform

end Zeta.Segovia29.Uniform

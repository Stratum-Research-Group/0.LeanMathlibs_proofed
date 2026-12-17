import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}

theorem isGaussTuple_of_le {L L' : IntermediateField k Ω} (h : L' ≤ L) {N : ℕ} {b : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b r) : IsGaussTuple (normValuation Ω) L'.val b r := by
  refine ⟨hG.1, fun P d => ?_⟩
  have := hG.2 (MvPolynomial.map (inclusion h : L' →+* L) P) d
  rwa [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at this

theorem fieldRange_adjoinTuple {E : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} (Q : E →ₐ[k] Ω) (Qb : adjoinTuple E b →ₐ[k] Ω)
    (h1 : ∀ (f : E) (f' : adjoinTuple E b), (f : Ω) = f' → Qb f' = Q f) (h2 : ∀ i (f' : adjoinTuple E b), (f' : Ω) = b i → Qb f' = b i) :
    Qb.fieldRange = adjoinTuple Q.fieldRange b := by
  have hb : ∀ i, b i ∈ adjoinTuple E b := fun i => (le_sup_right : adjoin k (Set.range b) ≤ _) (subset_adjoin _ _ ⟨i, rfl⟩)
  apply le_antisymm
  · have : adjoinTuple E b ≤ ((adjoinTuple Q.fieldRange b).comap Qb).map (adjoinTuple E b).val := by
      refine sup_le (fun x hx => ⟨⟨x, (le_sup_left : E ≤ _) hx⟩, ?_, rfl⟩) (adjoin_le_iff.2 ?_)
      · show Qb _ ∈ adjoinTuple Q.fieldRange b
        rw [h1 ⟨x, hx⟩ _ rfl]; exact (le_sup_left : Q.fieldRange ≤ _) ⟨_, rfl⟩
      · rintro _ ⟨i, rfl⟩
        refine ⟨⟨b i, hb i⟩, ?_, rfl⟩
        show Qb _ ∈ adjoinTuple Q.fieldRange b
        rw [h2 i _ rfl]; exact (le_sup_right : adjoin k (Set.range b) ≤ _) (subset_adjoin _ _ ⟨i, rfl⟩)
    rintro _ ⟨f, rfl⟩
    obtain ⟨y, hy, e⟩ := this f.2
    rw [← (Subtype.ext e : y = f)]; exact hy
  · refine sup_le ?_ (adjoin_le_iff.2 ?_)
    · rintro _ ⟨f, rfl⟩; exact ⟨⟨f, (le_sup_left : E ≤ _) f.2⟩, h1 f _ rfl⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨⟨b i, hb i⟩, h2 i _ rfl⟩

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem ChartTower.mem_of_mem_ground (X : ChartTower p K a FF ℓA) : ∀ c ∈ κg, c ∈ K := X.vff.1.mem_of_mem_ground
theorem ChartTower.isSmall (X : ChartTower p K a FF ℓA) : IsSmall K := X.vff.1.2
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
theorem ChartTower.secondChart_isCenterOfFiniteType (X : ChartTower p K a FF ℓA) : X.C₂.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy X.G₁ (X.h₂ true).le
theorem ChartTower.thirdChart_isCenterOfFiniteType (X : ChartTower p K a FF ℓA) : X.C₃.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy X.secondChart_isCenterOfFiniteType (X.h₃ true).le
theorem ChartTower.fourthChart_isCenterOfFiniteType (X : ChartTower p K a FF ℓA) : X.C₄.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy X.thirdChart_isCenterOfFiniteType X.h₄.le
theorem ChartTower.isFFiniteSubfield (X : ChartTower p K a FF ℓA) : IsFFiniteSubfield κg := X.vff.1.isFFiniteSubfield
theorem ChartTower.isFull_adjoinTuple (X : ChartTower p K a FF ℓA) {M : ℕ} {b : Fin M → Ω} {r : Fin M → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) K.val b r) : IsFull (normValuation Ω) (adjoinTuple K b) := (isFull_iff_isFull_adjoinTuple X.vff.1.1 hr hG).1 X.full

variable {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem GaussExtension.movedGround_extendedPoint (Z : GaussExtension Y) : movedGround κg Z.Qb = Y.pushedGround :=
  movedGround_congr (fun c hc => (le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc))
    (fun c hc => (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc))) fun f f' _ e => Z.Qb_Q f f' e
omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem GaussExtension.extendedPoint_fieldRange (Z : GaussExtension Y) : Z.Qb.fieldRange = adjoinTuple Y.Q.fieldRange Z.b := fieldRange_adjoinTuple Y.Q Z.Qb Z.Qb_Q Z.Qb_b
omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem PushedValuationWithFamilies.nnnorm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖₊ = Y.ru := by
  have := Y.gauss.1 (Fin.castAdd _ 0); simpa using this
theorem GaussExtension.isFull_extendedPoint_fieldRange (Z : GaussExtension Y) : IsFull (normValuation Ω) Z.Qb.fieldRange := by
  rw [Z.extendedPoint_fieldRange]
  exact (isFull_iff_isFull_adjoinTuple Y.vff.1.1 (fun i => (Z.r_mem i).1) (isGaussTuple_of_le le_sup_right Z.gauss)).1 Y.full
theorem GaussExtension.isValuedFunctionFieldOverGround_extendedPoint (Z : GaussExtension Y) : IsValuedFunctionFieldOverGround Y.pushedGround Z.Qb.fieldRange := by
  rw [Z.extendedPoint_fieldRange]; exact Y.vff.adjoinTuple norm_algebraMap_eq_one_of_ne_zero _
theorem GaussExtension.isAffineModel_adjoinTuple (Z : GaussExtension Y) {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A) :
    IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (A ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) := by
  classical
  have hf : (insert Y.u (Set.range Z.b)).Finite := (Set.finite_range _).insert _
  have := hA.sup_adjoin (fun c hc => NNReal.eq (norm_algebraMap_eq_one_of_ne_zero c hc)) hf.toFinset (fun z hz => by
    rcases hf.mem_toFinset.1 hz with rfl | ⟨i, rfl⟩
    · exact (Y.nnnorm_gaussVariable.trans_lt Y.ru_lt).le
    · exact ((Z.gauss.1 i).trans_lt (Z.r_mem i).2).le)
  rw [hf.coe_toFinset] at this
  convert this using 1
  rw [adjoinTuple, adjoinTuple, sup_assoc, ← adjoin_union, Set.insert_eq]; simp
theorem GaussExtension.chart_isCenterOfFiniteType (Z : GaussExtension Y) : Z.R₁.IsCenterOfFiniteType Y.pushedGround := by
  rw [← Z.movedGround_extendedPoint]
  exact isCenterOfFiniteType_of_hasMonomialDenominators (isAffineModel_map Z.Qb (Z.isAffineModel_adjoinTuple Z.hA₁.1) fun f hf => by
    exact_mod_cast Z.R₁.valuation_le_one (Z.den.1 ⟨f, hf, rfl⟩)) Z.den

end Desingularization.LogResolution.PushedBall

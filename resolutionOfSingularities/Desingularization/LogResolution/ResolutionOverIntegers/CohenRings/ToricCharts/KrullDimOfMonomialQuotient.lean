import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DifferentialsUnderLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SharpMonoidGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularWeightFiltration
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

noncomputable def monomialHom (R : Subalgebra Λ K) {rb : ℕ} (Qb : AddSubmonoid (Fin rb → ℤ)) (eb : Fin rb → Kˣ)
    (h : ∀ a ∈ Qb, unitMonomial eb a ∈ R) : Multiplicative Qb →* R where
  toFun a := ⟨unitMonomial eb (Multiplicative.toAdd a : Qb), h _ (Multiplicative.toAdd a).2⟩
  map_one' := by apply Subtype.ext; simp [unitMonomial]
  map_mul' a b := by
    apply Subtype.ext
    simp only [toAdd_mul, AddSubmonoid.coe_add, Subalgebra.coe_mul]
    exact unitMonomial_add eb _ _

theorem spanFinrank_eq_of_closure_eq_top {rb : ℕ} (Qb : AddSubmonoid (Fin rb → ℤ)) (hgen : AddSubgroup.closure (Qb : Set (Fin rb → ℤ)) = ⊤) :
    MonoidAlgebraDimension.spanFinrank Qb = rb := by
  have hspan : Submodule.span ℤ (Qb : Set (Fin rb → ℤ)) = ⊤ := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.span_int_eq_addSubgroupClosure, hgen]; rfl
  unfold MonoidAlgebraDimension.spanFinrank
  rw [hspan, finrank_top, Module.finrank_fin_fun]

theorem krullDim_le_quotient_nonUnitMonomialIdeal_add (hbb : KrullDimAssociatedGradedEq.{u}) (R : Subalgebra Λ K) [IsLocalRing R] [IsNoetherianRing R] {rb : ℕ}
    (Qb : AddSubmonoid (Fin rb → ℤ)) (hQb : IsToric Qb) (hs : IsSharp Qb) (eb : Fin rb → Kˣ)
    (hmem : ∀ a ∈ Qb, unitMonomial eb a ∈ R) (hnon : ∀ a ∈ Qb, a ≠ 0 → unitMonomial eb a ∈ nonUnitsIn R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ nonUnitMonomialIdeal R eb Qb) + (rb : WithBot ℕ∞) := by
  obtain ⟨lam, hlam⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.exists_grading_eq_zero_imp_of_isSharp Qb hQb.1 hs
  have hχ : ∀ q : Qb, q ≠ 0 → monomialHom R Qb eb hmem (Multiplicative.ofAdd q) ∈ maximalIdeal R := by
    intro q hq
    apply LogRegularWeightFiltration.mem_maximalIdeal_of_mem_nonUnitsIn
    exact hnon q q.2 (fun h => hq (Subtype.ext h))
  have h := ringKrullDim_le_quotient_add_spanFinrank (monomialHom R Qb eb hmem) lam hbb hQb.1 hlam hχ
  have hF : (weightFiltration (monomialHom R Qb eb hmem) lam).F 1 = nonUnitMonomialIdeal R eb Qb := by
    change weightIdeal _ _ 1 = _
    rw [weightIdeal_one_eq_nonzeroMonomialIdeal _ _ hlam, nonzeroMonomialIdeal, nonUnitMonomialIdeal]
    congr 1; ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, q.2, fun h => hq (Subtype.ext h), rfl⟩
    · rintro ⟨a, ha, ha0, hx⟩
      exact ⟨⟨a, ha⟩, fun h => ha0 (congrArg Subtype.val h), Subtype.ext hx⟩
  rw [hF, spanFinrank_eq_of_closure_eq_top Qb hQb.2.2] at h
  exact h

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

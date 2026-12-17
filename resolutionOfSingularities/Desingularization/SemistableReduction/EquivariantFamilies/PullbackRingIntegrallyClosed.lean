import Desingularization.SemistableReduction.EquivariantFamilies.PullbackRingMembership
import Desingularization.SemistableReduction.ChartsOfValuations.GaussTupleAtlasIntegrallyClosed
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ChartExtensionData
variable (D : ChartExtensionData k Ω)

theorem embedding_mem_localRing_of_mem_productChartRing (x : D.L₁) (hx : D.σ x ∈ productChartRing D.C D.d0) : D.σ x ∈ D.C.R := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_evalAt_div_evalAt hx
  have hz : IsAlgebraic D.F (D.σ x) := isAlgebraic_algebraMap (⟨D.σ x, D.hσF x⟩ : D.F)
  have h0 : evalAt D.C.R D.d0 ph ≠ 0 := ne_zero_of_norm_eq_one hh
  have hm : evalAt D.C.R D.d0 pg = D.σ x * evalAt D.C.R D.d0 ph := by
    rw [he, div_mul_cancel₀ _ h0]
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_evalAt_eq_one (fun i => (D.norm_targetGaussParameters i).le) D.norm_le_one_of_mem_localRing ph hh
  have hc := coeff_eq_mul_of_evalAt_eq_mul (fun f hf => D.mem_targetField_of_mem_localRing hf) D.hGd0 hz hm α
  have hα0 : ((ph.coeff α : D.C.R) : Ω) ≠ 0 := ne_zero_of_norm_eq_one hα
  have key : D.σ x = ((pg.coeff α : D.C.R) : Ω) / ((ph.coeff α : D.C.R) : Ω) := by
    rw [hc, mul_div_cancel_right₀ _ hα0]
  rw [key]
  exact div_mem_localRing_of_norm_eq_one D.C (pg.coeff α).2 (ph.coeff α).2 hα

theorem embedding_mem_localRing_of_coe_eq (x : D.L₁) (f : D.pullbackRing) (h : (f : Ω) = x) : D.σ x ∈ D.C.R := by
  have hmem := D.restrictExtendedMap_mem_productChartRing f
  rw [D.restrictExtendedMap_eq_embedding x f h] at hmem
  exact D.embedding_mem_localRing_of_mem_productChartRing x hmem

def pullbackMapToProductRing : D.pullbackRing →ₐ[k] productChartRing D.C D.d0 := D.restrictExtendedMap.codRestrict (productChartRing D.C D.d0) D.restrictExtendedMap_mem_productChartRing

theorem pullbackMapToProductRing_bijective : Function.Bijective D.pullbackMapToProductRing := by
  constructor
  · intro f g h
    have h1 : D.extendedMap ⟨f, D.pullbackRing_le_adjoinTuple f.2⟩ = D.extendedMap ⟨g, D.pullbackRing_le_adjoinTuple g.2⟩ := congrArg Subtype.val h
    have h2 := congrArg Subtype.val (D.extendedMap_injective h1)
    exact Subtype.ext h2
  · intro y
    obtain ⟨x, hx⟩ := D.exists_extendedMap_eq_of_mem_productChartRing y.2
    refine ⟨⟨x, D.mem_pullbackRing_iff.2 ⟨x.2, by rw [hx]; exact y.2⟩⟩, Subtype.ext ?_⟩
    show D.extendedMap ⟨x, _⟩ = y
    exact hx

theorem isIntegrallyClosed_pullbackRing (hN : ∀ f ∈ D.F, IsIntegral D.C.R f → f ∈ D.C.R) : IsIntegrallyClosed D.pullbackRing := by
  have := Desingularization.SemistableReduction.Charts.AdjoinChartSubalgebras.isIntegrallyClosed_localRing_sup_adjoin_range D.C hN D.hGd0
  have : IsIntegrallyClosed (productChartRing D.C D.d0) := Desingularization.SemistableReduction.Charts.AdjoinChartSubalgebras.isIntegrallyClosed_localizationAtCenterSubalgebra _
  exact IsIntegrallyClosed.of_equiv
    (RingEquiv.ofBijective (D.pullbackMapToProductRing : D.pullbackRing →+* productChartRing D.C D.d0) D.pullbackMapToProductRing_bijective).symm

theorem exists_algHom_close_extending_point (S : Subalgebra k Ω) (hCS : D.C.R ≤ S) (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1)
    (d' : Fin D.M → Ω) (hd' : ∀ i, ‖d' i - D.d0 i‖ < 1) :
    ∃ χ : D.pullbackRing →ₐ[k] Ω, (∀ f, ‖χ f - D.restrictExtendedMap f‖ < 1) ∧
      (∀ (x : D.L₁) (f : D.pullbackRing) (z : S), (f : Ω) = x → (z : Ω) = D.σ x → χ f = π z) ∧
      ∀ i (f : D.pullbackRing), (f : Ω) = D.d i → χ f = d' i := by
  let φ : D.C.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hCS)
  have hφ : ∀ f : D.C.R, ‖φ f - f‖ < 1 := fun f => hπ _
  obtain ⟨P, hP, hPc⟩ := exists_extend_to_centerSubalgebra (fun f hf => D.mem_targetField_of_mem_localRing hf) D.norm_le_one_of_mem_localRing D.hGd0 hd' φ hφ
  refine ⟨P.comp D.pullbackMapToProductRing, fun f => hPc (D.pullbackMapToProductRing f), fun x f z hf hz => ?_, fun i f hf => ?_⟩
  · have hm := D.embedding_mem_localRing_of_coe_eq x f hf
    have e1 : ((D.pullbackMapToProductRing f : productChartRing D.C D.d0) : Ω) = D.σ x := D.restrictExtendedMap_eq_embedding x f hf
    have e2 : ((D.pullbackMapToProductRing f : productChartRing D.C D.d0) : Ω) =
        evalAt D.C.R D.d0 (MvPolynomial.C (⟨D.σ x, hm⟩ : D.C.R)) / evalAt D.C.R D.d0 1 := by
      rw [evalAt_C, map_one, div_one]; exact e1
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e2, evalMapped_C, map_one, div_one]
    show π _ = π z
    congr 1
    exact Subtype.ext hz.symm
  · have e1 : ((D.pullbackMapToProductRing f : productChartRing D.C D.d0) : Ω) =
        evalAt D.C.R D.d0 (MvPolynomial.X i) / evalAt D.C.R D.d0 1 := by
      rw [evalAt_X, map_one, div_one]; exact D.restrictExtendedMap_eq_targetGaussParameters i f hf
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e1, evalMapped_X, map_one, div_one]

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions

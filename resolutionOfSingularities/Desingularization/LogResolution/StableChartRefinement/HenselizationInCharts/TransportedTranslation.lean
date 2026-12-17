import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.MappedCenter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem existsUnique_eq_sum_coords_pow_mul_pow (A : PowerSeriesFlow L) (f : Q.fieldRange) : ∃! c : (Fin A.D → Fin (ringExpChar Ω)) → Q.fieldRange,
    f = ∑ I, (∏ i, equivFieldRange Q (A.tt i) ^ (I i : ℕ)) * c I ^ ringExpChar Ω := by
  obtain ⟨c, hc, hu⟩ := A.pb ((equivFieldRange Q).symm f)
  refine ⟨fun I => equivFieldRange Q (c I), ?_, fun c' hc' => ?_⟩
  · have := congrArg (equivFieldRange Q) hc
    simpa using this
  · have := hu (fun I => (equivFieldRange Q).symm (c' I)) (by
      have := congrArg (equivFieldRange Q).symm hc'
      simpa using this)
    funext I
    rw [← this]; simp

theorem pSpansWithin_mappedCenter (A : PowerSeriesFlow L) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) ((mappedFlowSubalgebra Q A : Subalgebra k Ω) : Set Ω)
    (fun i => ((equivFieldRange Q (A.tt i) : Q.fieldRange) : Ω)) := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨c, hc, h⟩ := A.span s hs
  refine ⟨fun I => Q (c I), fun I => ⟨c I, hc I, rfl⟩, ?_⟩
  have := congrArg Q h
  simp only [map_sum, map_mul, map_prod, map_pow] at this
  exact this

variable [Fact (ringExpChar Ω).Prime]

noncomputable def transportedTranslation (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (hlaw : ‖Q A.lawc‖ ≤ 1) :
    PowerSeriesFlow Q.fieldRange where
  τ := transportedTaylor Q A.τ
  τ0 := constantCoeff_transportedTaylor Q A.τ A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A)
  Sg_aff := by
    obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
    exact ⟨_, _, isAffineModel_map Q A hQ hB hS, coe_centerSubalgebra_mappedCenter_eq_centerLocalization Q A hQ hB hS⟩
  Sg_co := fun f e hf => expansionCoeff_mem_centerSubalgebra _ (constantCoeff_transportedTaylor Q A.τ A.τ0) (mappedFlowSubalgebra Q A) (mappedCenter_subset_fieldRange Q A)
    (fun y hy e => expansionCoeff_mem_centerSubalgebra_mappedCenter Q A y hy e) f hf e
  D := A.D
  tt := fun i => equivFieldRange Q (A.tt i)
  tt_mem := fun i => ExpansionCoefficients.le_centerSubalgebra _ ⟨A.tt i, A.tt_mem i, rfl⟩
  pb := existsUnique_eq_sum_coords_pow_mul_pow Q A
  span := exists_eq_sum_pow_of_pSpansWithin (centerSubalgebra_subset (mappedCenter_subset_fieldRange Q A)) _ (pSpansWithin_centerSubalgebra (pSpansWithin_mappedCenter Q A))
  poly := fun i => by
    obtain ⟨d, hd⟩ := A.poly i
    refine ⟨d, fun e he => ?_⟩
    rw [expansionCoeff_transportedTaylor]
    have : PowerSeries.coeff e (A.τ (A.tt i)) = 0 := Subtype.val_injective (hd e he)
    rw [this, map_zero]
  lawc := equivFieldRange Q A.lawc
  law_le := hlaw
  map_lawConst_eq_C := by rw [transportedTaylor_equivFieldRange, A.map_lawConst_eq_C, PowerSeries.map_C]; rfl
  law := expansionCoeff_coeff_transportedTaylor_eq_sum Q A

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

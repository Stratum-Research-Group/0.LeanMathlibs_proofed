import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraSncAt
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial
universe u

theorem isAlgebraic_of_forall_eq_div {F E : Type u} [Field F] [Field E] [Algebra F E] (B : Subalgebra F E)
    (h : ∀ z : E, ∃ r ∈ B, ∃ s ∈ B, z = r / s) : Algebra.IsAlgebraic B E := by
  constructor; intro z
  obtain ⟨r, hr, s, hs, rfl⟩ := h z
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]; exact isAlgebraic_zero
  · refine ⟨C ⟨s, hs⟩ * X - C ⟨r, hr⟩, ?_, ?_⟩
    · intro h0; apply hs0
      have h1 := congrArg (fun q => q.coeff 1) h0
      simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, one_ne_zero, if_false, sub_zero,
        coeff_zero] at h1
      exact congrArg Subtype.val h1
    · simp only [map_sub, map_mul, aeval_C, aeval_X]
      show s * (r / s) - r = 0
      field_simp; ring

theorem trdeg_eq_one_of_adjoin_transcendental_eq_top {F E : Type u} [Field F] [Field E] [Algebra F E] {T : E} (ht : Transcendental F T)
    (h : IntermediateField.adjoin F {T} = ⊤) : Algebra.trdeg F E = 1 := by
  have hind : AlgebraicIndependent F (fun _ : PUnit.{u+1} => T) := algebraicIndependent_unique_type_iff.2 ht
  have hTranscendenceBasis : IsTranscendenceBasis F (fun _ : PUnit.{u+1} => T) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, Set.range_const]
    refine isAlgebraic_of_forall_eq_div _ fun z => ?_
    have hz : z ∈ IntermediateField.adjoin F {T} := h ▸ trivial
    rwa [IntermediateField.mem_adjoin_iff_div] at hz
  rw [← hTranscendenceBasis.cardinalMk_eq_trdeg, Cardinal.mk_punit]

variable {Λ : Type u} [CommRing Λ] {S : EmbeddedPointData Λ}

noncomputable def algebraBaseLevel (XT : RadiusTorsorTower S) (i : ℕ) : Algebra (XT.KT 0) (XT.KT i) :=
  ((XT.toLevelField i).toRingHom.comp XT.base.symm.toRingEquiv.toRingHom).toAlgebra

theorem algebraMap_algebraBaseLevel_apply (XT : RadiusTorsorTower S) (i : ℕ) (z : XT.KT 0) :
    @algebraMap (XT.KT 0) (XT.KT i) _ _ (algebraBaseLevel XT i) z = XT.toLevelField i (XT.base.symm z) := rfl

theorem toLevelField_succ (XT : RadiusTorsorTower S) (i : ℕ) (k : S.K) : XT.toLevelField (i + 1) k = algebraMap (XT.KT i) (XT.KT (i + 1)) (XT.toLevelField i k) := rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport

import Desingularization.SemistableReduction.PolydiscInvariance.DeformationsFromCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k]

theorem scaledDeformationPreservesCoeffs_of_coeffPreservationProperties (hS : CoeffSpanProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hB : SubalgebraSpectrumProperties k) : ScaledDeformationPreservesCoeffs k := by
  intro K K' _ _ _ _ σ _ s i v τ τ' R p h g E R' Z hV hR hτ hp hp0 hh hh0 hk hsp hcoef hvs hEf hvE hE hR'pt hR'
    hR'Z hZn hZN hg hU
  classical
  set A := Algebra.adjoin k (i '' (R : Set K) ∪ E) with hA
  have hNR' : Desingularization.LogRegularModels.normalization A ≤ R' := by
    obtain ⟨P, -, rfl⟩ := hR'
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAN : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))
  have hAZ : A ≤ Z := hAN.trans (hNR'.trans hR'Z)
  have hRZ : ∀ f ∈ R, i f ∈ Z := fun f hf => hAZ (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hEZ : ∀ e ∈ E, e ∈ Z := fun e he => hAZ (Algebra.subset_adjoin (Or.inr he))
  have hτ' : IsDeformation τ' := ScaledDeformationPreservesCoeffs.isDeformation_of_coeff_eq hDeformationExtensionProperties hV hτ hcoef hvs
  have hvZ : ∀ b, MapsToUnitMultiple (Z : Set K') τ' (v b) := fun b => ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_mono bot_le (hvs b)
  have hv0 : ∀ b, v b ≠ 0 := fun b => hV.1.ne_zero b
  have hmono : ∀ a ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) R, MapsToUnitMultiple (Z : Set K') τ' (i a) := fun a ha =>
    ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_map_of_coeff_eq hcoef hRZ hg (ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_of_mem_monomials hK hτ hR hp hp0 hk hsp ha)
  have hAT : A ≤ DirectionConclusionOfNotInvariantBall.MonomialLocalization.seriesCoeffsIn Z τ' := by
    rw [hA, Algebra.adjoin_le_iff]
    rintro x (⟨f, hf, rfl⟩ | hx)
    · refine DirectionConclusionOfNotInvariantBall.MonomialLocalization.mem_seriesCoeffsIn.2 fun d => ?_
      rw [hcoef]
      refine Z.mul_mem (Z.pow_mem hg _) (hRZ _ ?_)
      have := hk f hf d
      simp only [rescaleSeries, ScaledDeformationPreservesCoeffs.coeff_rescale_const] at this
      exact this
    · refine DirectionConclusionOfNotInvariantBall.MonomialLocalization.mem_seriesCoeffsIn.2 ?_
      obtain ⟨a, ha, b, hb, n, rfl⟩ := hE x hx
      apply ScaledDeformationPreservesCoeffs.hasCoeffsIn_of_mapsToUnitMultiple (hEZ _ hx)
      rw [div_eq_mul_inv]
      exact ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_mul (ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_mul (hmono a ha) (ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_inv hS ((map_ne_zero i).2 hb.2.1) (hmono b hb)))
        (ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_prod _ _ fun t _ => ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_zpow hS (hv0 t) (hvZ t) (n t))
  have hfr : SpansFractionField A := DirectionConclusionOfNotInvariantBall.PureTranscendentalExtension.spansFractionField_of_isPureTranscendentalExtension i v hV R (hB.pt hR).2.2.1 A
    (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun b => Algebra.subset_adjoin (Or.inr (hvE ⟨b, rfl⟩)))
  have hNormLeSeriesCoeffs : Desingularization.LogRegularModels.normalization A ≤ DirectionConclusionOfNotInvariantBall.MonomialLocalization.seriesCoeffsIn Z τ' := by
    rw [Desingularization.LogRegularModels.normalization, Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨d, hd, hd0, hdx⟩ := ScaledDeformationPreservesCoeffs.exists_mul_pow_mem_of_isIntegral hfr hx
    refine DirectionConclusionOfNotInvariantBall.MonomialLocalization.mem_seriesCoeffsIn.2 (hK.cic (D := τ' d) (F := τ' x) hZn hZN ((map_ne_zero τ').2 hd0) fun n => ?_)
    rw [← map_pow, ← map_mul]
    exact hAT (hdx n)
  have hR'T : R' ≤ DirectionConclusionOfNotInvariantBall.MonomialLocalization.seriesCoeffsIn Z τ' := DirectionConclusionOfNotInvariantBall.MonomialLocalization.le_of_mem_spec_of_inv_mem hB hR' hR'Z hNormLeSeriesCoeffs
    (fun f hf hu => DirectionConclusionOfNotInvariantBall.MonomialLocalization.inv_mem_seriesCoeffsIn hS hτ' hf hu)
  exact ⟨fun f hf => hR'T hf, ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_mul (ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_map_of_coeff_eq hcoef hRZ hg hsp) (ScaledDeformationPreservesCoeffs.mapsToUnitMultiple_prod _ _ fun t _ => hvZ t)⟩

end Desingularization.SemistableReduction.CubeTranslations

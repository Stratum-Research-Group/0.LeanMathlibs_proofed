import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.ImageArcCoeffBounds
import Desingularization.LogResolution.ContractionFlows.NormalFormSeriesEvaluation
import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
import Desingularization.LogResolution.ContractionFlows.BaseSeriesCoordinateChange
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem arcCriterion_of_lineParamBounded {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPr : LineParamBoundedOfNotOverconvergent k) (hFI : FlatLevelEtaleInjective k p) (hHF : HomogeneousOfFlatQuotientCoordinates k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hPB : ExistsNormalFormPBasis k p) (hToDiscCoordinates : ExistsBaseSeriesCoordChange k p) : ArcCriterion k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv fr hs Y hsF heF hkap W Z T hT N CC hCC hL hpow
  intro φ hφ hKb hη
  classical
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : IsAlgClosed Z.E.Q := Z.E.big.ac
  have hAC : ∀ y ∈ closedSubring T, y ^ p ^ N ∈ CC := fun y hy => hpow y hy
  set ψ := frobeniusRoot p N hAC φ with hψdef
  have hq : p ^ N ≠ 0 := pow_ne_zero N (Fact.out : p.Prime).ne_zero
  have hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y := by
    intro y
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_frobeniusRoot, (hφ _).2]
    show (iterateFrobeniusEquiv Z.E.Q p N).symm ((y : Z.E.Q) ^ p ^ N) = y
    rw [← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
  have hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Z.E.Q)‖ := by
    intro y m
    have h1 := ((hφ ⟨_, hAC y y.2⟩).1.1 m).2
    rw [← pow_coeff_frobeniusRoot, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 (by simpa [norm_pow] using h1)
  obtain ⟨cK, hcK, hKb'⟩ := hKb
  obtain ⟨cL, hcL, hη'⟩ := hη
  obtain ⟨c₁, hc₁, hc₁0, hroot⟩ := exists_lt_one_le_mul_of_pow_le_mul p (max_lt hcK hcL) N
  have hψK : ∀ y : closedSubring T, (y : Z.E.Q) ∈ T.K' → ∀ m, 0 < m →
      ‖PowerSeries.coeff m (ψ y)‖ ≤ c₁ * ‖(y : Z.E.Q)‖ := by
    intro y hy m hm
    refine hroot _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [← norm_pow, pow_coeff_frobeniusRoot, ← norm_pow]
    exact (hKb' ⟨_, hAC y y.2⟩ ⟨y, hy, rfl⟩ m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hψL : ∀ h m, 0 < m → ‖PowerSeries.coeff m (ψ (embeddingToClosedSubring T h))‖ ≤ c₁ * ‖(Z.E.i.comp η) h‖ := by
    intro h m hm
    refine hroot _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [← norm_pow, pow_coeff_frobeniusRoot, ← norm_pow]
    exact (hη' ⟨_, hAC _ (embeddingToClosedSubring T h).2⟩ ⟨h ^ p ^ N, by simp [map_pow]⟩ m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨tt, htt, -, hdec⟩ := hPB K P v G η n t s e' j hj hv fr hs Y hsF heF hkap
  obtain ⟨χ, hχ, hst⟩ := hToDiscCoordinates K P v G η n t s e' j hj hv fr hs Y hsF heF hkap W Z
  obtain ⟨τ, hτ, hrep⟩ := exists_subst_seriesEmbedding_eq T ψ hψ0 hψle hVC (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis fr)
  have hτ0 : ∀ m, PowerSeries.constantCoeff (τ m) = 0 := fun m => (hτ m).2
  set c₂ : ℝ := 2 * c₁ / (1 + c₁) with hc₂def
  have hc₂ : c₂ < 1 := by rw [hc₂def, div_lt_one (by linarith)]; linarith
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hτbd := norm_coeff_le_two_mul_div_one_add_of_repr T ψ hc₁ hc₁0 hψL hτ hrep
  have hb₀1 : ‖(Z.b₀ : Z.E.Q)‖ ≤ 1 := by
    have h : ‖((Z.us (.inr 0) : Z.Kb) : Z.E.Q)‖ ≤ 1 :=
      (Z.opb_s.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 (.inr 0)
    rwa [Z.us_eq.2 0] at h
  have hfbI : CoeffNormLeOne (Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution.displacement hT ψ) := fun I => by
    rw [coeff_unit_eq_powerSeries_coeff, Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution.displacement, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((hψle _ _).trans hb₀1) ?_)
    rw [PowerSeries.coeff_C]; split_ifs
    · exact hb₀1
    · rw [norm_zero]; exact zero_le_one
  have hl1 : ∀ s, CoeffNormLeOne (arcCoords hT ψ τ s) := by
    rintro (m | a)
    · exact (hτ m).1
    · exact hfbI
  have hRA := apply_eq_substTaylorHom_of_mem_closedSubring hT hψ0 hτ0 hrep tt htt hdec hψle hl1
  have he : ∀ m, ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) =
      subst (imageArc hT ψ τ) (χ m) := fun m =>
    apply_coeffFieldToClosedSubring_sub_C_eq_subst_imageArc hT hψ0 hτ0 hst m (apply_coeffFieldToClosedSubring_eq_substTaylorHom hT hψ0 hτ0 hrep tt htt hdec (Y.T.u m))
  have hebd : ∀ m d, ‖PowerSeries.coeff d (ψ (coeffFieldToClosedSubring hT (Y.T.u m)) -
      PowerSeries.C (Z.κ (Y.T.u m)))‖ ≤ c₁ := by
    intro m d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hψ0, PowerSeries.constantCoeff_C]
      simp [coeffFieldToClosedSubring, hc₁0]
    · rw [map_sub, PowerSeries.coeff_C, if_neg hd.ne', sub_zero]
      refine (hψK _ (coeffFieldEmbedding_mem_coeffField hT _) d hd).trans ?_
      have hu : ‖(Z.κ (Y.T.u m))‖ ≤ 1 := by
        rw [Z.κ_iso]; exact (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m
      simpa [coeffFieldToClosedSubring] using mul_le_of_le_one_right hc₁0 hu
  obtain ⟨r', hr'1, h2⟩ := exists_lt_one_norm_le_of_evalTsum_normalFormSeries_eq hPr hFI hHF hBaseMapHomogeneous v η n t s j hj hv fr hs Y W Z.E (max_lt hc₁ hc₂)
  have hclaim := norm_coeff_displacement_le hT hψ0 hτ0 hχ he hc₁0 hc₁ hc₂0 hc₂ hebd hτbd hfbI h2
  have hl : ∀ s d, ‖PowerSeries.coeff d (arcCoords hT ψ τ s)‖ < 1 := by
    rintro (m | a) d
    · exact (hτbd m d).trans_lt hc₂
    · exact (hclaim d).trans_lt hr'1
  intro y hy1 m hm
  have hyA : (y : Z.E.Q) ∈ closedSubring T := hCC y.2
  have e1 := coeff_mul_pow_frobeniusRoot p N hAC φ (y : Z.E.Q) hyA y.2 m
  rw [Subtype.coe_eta] at e1
  rw [← e1, ← hψdef, hRA, substTaylorHom_apply]
  exact norm_coeff_subst_lt_one (constantCoeffsZero_arcCoords hT hψ0 hτ0) hl (fun I => (Z.norm_coeff_taylor_le _ I).trans hy1)
    (Nat.mul_pos hm (pow_pos (Fact.out : p.Prime).pos N))

end Desingularization.LogResolution.ArtinSchreierFlows

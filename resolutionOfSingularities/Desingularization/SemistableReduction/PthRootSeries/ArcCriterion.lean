import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.ArcCoeffBounds
import Desingularization.SemistableReduction.PthRootSeries.AutomorphismEvalAt
import Desingularization.SemistableReduction.PthRootSeries.InitialCoordsPBasis
import Desingularization.SemistableReduction.PthRootSeries.DiscCoordinates
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem arcCriterion_of_infinite_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPr : NormBoundedAwayOfNotOverconvergent k) (hFI : FlatBaseMapEtaleInjective k p) (hHF : FlatQuotientCoordsHomogeneous k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p)
    (hVC : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hPB : InitialCoordsPBasis k p) (hToDiscCoordinates : ToDiscCoordinates k p) : ArcCriterion k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv fr hs Y W Z T hT N CC hCC hL hpow
  intro φ hφ hKb hη
  classical
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : IsAlgClosed Z.E.Q := Z.E.big.ac
  have hAC : ∀ y ∈ closureSubring T, y ^ p ^ N ∈ CC := fun y hy => hpow y hy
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
    rw [← coeff_frobeniusRoot_pow, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 (by simpa [norm_pow] using h1)
  obtain ⟨cK, hcK, hKb'⟩ := hKb
  obtain ⟨cL, hcL, hη'⟩ := hη
  obtain ⟨c₁, hc₁, hc₁0, hroot⟩ := exists_lt_one_le_mul_of_pow_char_pow_le p (max_lt hcK hcL) N
  have hψK : ∀ y : closureSubring T, (y : Z.E.Q) ∈ T.K' → ∀ m, 0 < m →
      ‖PowerSeries.coeff m (ψ y)‖ ≤ c₁ * ‖(y : Z.E.Q)‖ := by
    intro y hy m hm
    refine hroot _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [← norm_pow, coeff_frobeniusRoot_pow, ← norm_pow]
    exact (hKb' ⟨_, hAC y y.2⟩ ⟨y, hy, rfl⟩ m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hψL : ∀ h m, 0 < m → ‖PowerSeries.coeff m (ψ (embeddingToClosure T h))‖ ≤ c₁ * ‖(Z.E.i.comp η) h‖ := by
    intro h m hm
    refine hroot _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [← norm_pow, coeff_frobeniusRoot_pow, ← norm_pow]
    exact (hη' ⟨_, hAC _ (embeddingToClosure T h).2⟩ ⟨h ^ p ^ N, by simp [map_pow]⟩ m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨tt, htt, -, hdec⟩ := hPB K P v η n t s j hj hv fr hs Y
  obtain ⟨χ, hχ, hst⟩ := hToDiscCoordinates K P v η n t s j hj hv fr hs Y W Z
  obtain ⟨τ, hτ, hrep⟩ := exists_eq_subst_tangent T ψ hψ0 hψle hVC fr.sep
  have hτ0 : ∀ m, PowerSeries.constantCoeff (τ m) = 0 := fun m => (hτ m).2
  set c₂ : ℝ := 2 * c₁ / (1 + c₁) with hc₂def
  have hc₂ : c₂ < 1 := by rw [hc₂def, div_lt_one (by linarith)]; linarith
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hτbd := norm_coeff_le_two_mul_div_one_add T ψ hc₁ hc₁0 hψL hτ hrep
  have hb₀1 : ‖(Z.b₀ : Z.E.Q)‖ ≤ 1 := by
    have h : ‖((Z.us (.inr 0) : Z.Kb) : Z.E.Q)‖ ≤ 1 :=
      (Z.opb_s.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 (.inr 0)
    rwa [Z.us_eq.2 0] at h
  have hfbI : CoeffsNormLeOne (displacement hT ψ) := fun I => by
    rw [coeff_finsuppUnit, displacement, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((hψle _ _).trans hb₀1) ?_)
    rw [PowerSeries.coeff_C]; split_ifs
    · exact hb₀1
    · rw [norm_zero]; exact zero_le_one
  have hl1 : ∀ s, CoeffsNormLeOne (sumArc hT ψ τ s) := by
    rintro (m | a)
    · exact (hτ m).1
    · exact hfbI
  have hRA := apply_eq_taylorSubstHom hT hψ0 hτ0 hrep tt htt hdec hψle hl1
  have he : ∀ m, ψ (coeffFieldToClosure hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) =
      subst (phiArc hT ψ τ) (χ m) := fun m =>
    sub_coeffEmbedding_eq_subst_phiArc hT hψ0 hτ0 hst m (apply_coeffFieldToClosure_eq_taylorSubstHom hT hψ0 hτ0 hrep tt htt hdec (Y.T.u m))
  have hebd : ∀ m d, ‖PowerSeries.coeff d (ψ (coeffFieldToClosure hT (Y.T.u m)) -
      PowerSeries.C (Z.κ (Y.T.u m)))‖ ≤ c₁ := by
    intro m d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hψ0, PowerSeries.constantCoeff_C]
      simp [coeffFieldToClosure, hc₁0]
    · rw [map_sub, PowerSeries.coeff_C, if_neg hd.ne', sub_zero]
      refine (hψK _ (coeffEmbedding_mem_coeffField hT _) d hd).trans ?_
      have hu : ‖(Z.κ (Y.T.u m))‖ ≤ 1 := by
        rw [Z.κ_iso]; exact (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m
      simpa [coeffFieldToClosure] using mul_le_of_le_one_right hc₁0 hu
  obtain ⟨r', hr'1, h2⟩ := exists_lt_one_norm_le_of_evalAt_eq_sub hPr hFI hHF hBaseMapHomogeneous v η n t s j hj hv fr hs Y W Z.E (max_lt hc₁ hc₂)
  have hclaim := norm_coeff_displacement_le hT hψ0 hτ0 hχ he hc₁0 hc₁ hc₂0 hc₂ hebd hτbd hfbI h2
  have hl : ∀ s d, ‖PowerSeries.coeff d (sumArc hT ψ τ s)‖ < 1 := by
    rintro (m | a) d
    · exact (hτbd m d).trans_lt hc₂
    · exact (hclaim d).trans_lt hr'1
  intro y hy1 m hm
  have hyA : (y : Z.E.Q) ∈ closureSubring T := hCC y.2
  have e1 := coeff_mul_char_pow_frobeniusRoot p N hAC φ (y : Z.E.Q) hyA y.2 m
  rw [Subtype.coe_eta] at e1
  rw [← e1, ← hψdef, hRA, taylorSubstHom_apply]
  exact norm_coeff_subst_lt_one (constantCoeffsZero_sumArc hT hψ0 hτ0) hl (fun I => (Z.norm_coeff_taylor_le _ I).trans hy1)
    (Nat.mul_pos hm (pow_pos (Fact.out : p.Prime).pos N))

end Desingularization.SemistableReduction.ArtinSchreierDiscs

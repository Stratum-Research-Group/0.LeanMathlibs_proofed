import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.RestrictedZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ValueUniqueness

theorem hasValue_unique (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f : K} {c c' : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c') : c = c' := by
  obtain ⟨_, e1⟩ := h
  obtain ⟨_, e2⟩ := h'
  apply IsFractionRing.injective O (FractionRing O)
  rw [← e1, ← e2]

theorem untiltIdealNorm_nonneg {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} (W : PointSpace Λ KV) (J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (P : UntiltPoint Vp Λ KV t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply Real.sSup_nonneg
  rintro x ⟨R, _, _, f, _, rfl⟩
  unfold UntiltPoint.seminorm
  split_ifs <;> simp

theorem lt_of_pow_eq (u x : ℝ) (r : ℕ) (hu : 0 ≤ u) (hx : u ^ r = x) (hx0 : 0 < x) (hx1 : x < 1) (hr : 2 ≤ r) :
    x < u := by
  have hu0 : 0 < u := by
    rcases hu.lt_or_eq with h | h
    · exact h
    · subst h
      rw [zero_pow (by omega)] at hx
      linarith
  have hu1 : u < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := r) h
    linarith
  rw [← hx]
  exact pow_lt_self_of_lt_one₀ hu0 hu1 (by omega)

end ValueUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValueUniqueness Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionBallValuation in
theorem memBallOfLiesOverSamePoint (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hNV : ChartNormEqUntiltNormPow Vp Λ kb) : MemBallOfLiesOverSamePoint Vp Λ kb := by
  intro red mt tΛ KV _ _ j F V Tv r₀ om I hAC hCy hr ζ P P' hP hP'
  obtain ⟨i, hcen⟩ := I.cen ζ
  obtain ⟨j1, τ₀, ξ, ξe, ρ, hL, hout, hue, hA, hX, hR, hρ⟩ := (I.RD i ζ P hcen).mp hP
  obtain ⟨j2, τ₀', ξ', ξe', ρ', hL', hout', hue', hA', hX', hR', hρ'⟩ := (I.RD i ζ P' hcen).mp hP'
  have hξ : ξ' = ξ := by
    funext l
    by_cases hl : l ∈ I.J i
    · have h1 := hX ((I.lab i).symm (Sum.inl ⟨l, hl⟩))
      have h2 := hX' ((I.lab i).symm (Sum.inl ⟨l, hl⟩))
      simp only [Equiv.apply_symm_apply, Sum.elim_inl] at h1 h2
      exact hasValue_unique Vp h2 h1
    · rw [hout l hl, hout' l hl]
  have hξe : ξe' = ξe := by
    funext e
    have h1 := hX ((I.lab i).symm (Sum.inr e))
    have h2 := hX' ((I.lab i).symm (Sum.inr e))
    simp only [Equiv.apply_symm_apply, Sum.elim_inr] at h1 h2
    exact hasValue_unique Vp h2 h1
  subst hξ hξe
  have hcong : CongMod (admissibleMonomial (I.zc i).C ξ') ρ ρ' := by
    intro e
    refine ⟨0, ?_, zero_mem _⟩
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.sπ i e)
    obtain ⟨c, hc⟩ := hcen a
    rw [hρ e a c ha hc, hρ' e a c ha hc, sub_self, map_zero]
  have hvar : Vp.v (admissibleMonomial (I.zc i).C ξ') = Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) := v_admissibleMonomial_eq Vp hA
  have hlt1 : Vp.v (admissibleMonomial (I.zc i).C ξ') < 1 := by
    rw [hvar]
    exact hL.2.1.2.2
  obtain ⟨hSC, hdV⟩ := nearOfReductionCongMod Vp (I.zc i).S (I.zc i).C (I.J i) (I.r' i) j1 j2 τ₀ τ₀' ξ' ξe'
    (admissibleMonomial (I.zc i).C ξ') ρ ρ' hAC (I.hJ i) hL.2.1 hL'.2.1 hA hA'
    (fun l _ hl => by rw [hout l hl, map_one]) hR hR' dvd_rfl hlt1 hcong
  have hN := hNV red _ F V Tv r₀ om I hCy (by omega) i P j1 τ₀ hL
  have hx0 : (0 : ℝ) < (Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) : ℝ) := by
    have hne := hL.2.1.2.1
    have : Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) ≠ 0 := fun h => hne (Vp.eq_zero _ h)
    exact_mod_cast pos_iff_ne_zero.mpr this
  have hx1 : (Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) : ℝ) < 1 := by exact_mod_cast hL.2.1.2.2
  have hlt := lt_of_pow_eq _ _ r₀ (untiltIdealNorm_nonneg V Tv P.1) hN.symm hx0 hx1 hr
  refine ⟨OpenMoveValueTransport.restrictedZariskiChart I i, j1, j2, τ₀, τ₀', OpenMoveValueTransport.isChartLift_restrictedZariskiChart I i hL, OpenMoveValueTransport.isChartLift_restrictedZariskiChart I i hL', hSC, ?_⟩
  show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp (I.zc i).C j1 j2 < Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1)
  rw [Real.lt_toNNReal_iff_coe_lt]
  calc ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp (I.zc i).C j1 j2 : NNReal) : ℝ) ≤ (Vp.v (admissibleMonomial (I.zc i).C ξ') : ℝ) := by
        exact_mod_cast hdV
    _ = (Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) : ℝ) := by rw [hvar]
    _ < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 := hlt

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

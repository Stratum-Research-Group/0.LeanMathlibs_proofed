import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.AdmissibleRadiusNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.RestrictedZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace OpenMoveValueTransport

variable {Vp : PerfectCompleteValuation p O}

theorem residueMap_congr {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {y y' : K}
    (hy : y ∈ ζ.R) (hy' : y' ∈ ζ.R) (e : y = y') : ζ.η ⟨y, hy⟩ = ζ.η ⟨y', hy'⟩ := by
  subst e; rfl

theorem exists_hasValue_source_of_isOpenMove {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {A : Subalgebra kb K} {q : LocalPresentation kb K}
    {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') : ∀ x : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x c := by
  obtain ⟨hA, -, -, a, ψ, -, -, hc⟩ := h
  intro x
  obtain ⟨c, hc1, -⟩ := hc x x.2
  have e : coeff (0 : Fin q.N →₀ ℕ) (q.τ x) = x := by
    rw [coeff_zero_eq_constantCoeff_apply, q.id0]
  have hm : coeff (0 : Fin q.N →₀ ℕ) (q.τ x) ∈ ζ.R := by rw [e]; exact hA x.2
  refine ⟨coeff 0 c, hA x.2, ?_⟩
  rw [← hc1 0 hm]
  exact residueMap_congr ζ _ _ e.symm

theorem exists_hasValue_target_of_isOpenMove {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {A : Subalgebra kb K} {q : LocalPresentation kb K}
    {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') : ∀ x : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' x c := by
  obtain ⟨-, hA', -, a, ψ, -, -, hc⟩ := h
  intro x
  obtain ⟨c, -, hc2⟩ := hc x x.2
  exact ⟨ψ c, hA' x.2, hc2 _⟩

theorem hasValue_of_isOpenMove_of_expansion_eq_C {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {A : Subalgebra kb K} {q : LocalPresentation kb K}
    {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') {f : K} (hf : f ∈ A) (hfix : q.τ f = C f) {c₀ : O}
    (h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c₀) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' f c₀ := by
  obtain ⟨hA, hA', -, a, ψ, -, hψ, hc⟩ := h
  obtain ⟨c, hc1, hc2⟩ := hc f hf
  have hcoef : ∀ d, coeff d c = if d = 0 then c₀ else 0 := by
    intro d
    apply IsFractionRing.injective O (FractionRing O)
    have hd : coeff d (q.τ f) ∈ ζ.R := by
      rw [hfix, coeff_C]
      split_ifs
      · exact hA hf
      · exact ζ.R.zero_mem
    rw [← hc1 d hd]
    by_cases h0d : d = 0
    · subst h0d
      rw [if_pos rfl]
      obtain ⟨hm, hm'⟩ := h0
      rw [← hm']
      apply residueMap_congr
      rw [hfix, coeff_C, if_pos rfl]
    · rw [if_neg h0d, map_zero]
      have e : coeff d (q.τ f) = 0 := by rw [hfix, coeff_C, if_neg h0d]
      rw [residueMap_congr ζ hd ζ.R.zero_mem e]
      have h00 : (⟨0, ζ.R.zero_mem⟩ : ζ.R) = 0 := rfl
      rw [h00, map_zero]
  have hcC : c = C c₀ := by
    ext d
    rw [hcoef, coeff_C]
  refine ⟨hA' hf, ?_⟩
  rw [hc2 (hA' hf), hcC, hψ.2.1]

end OpenMoveValueTransport

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveValueTransport in
theorem ballStepsOfOpenMoveSource (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hNV : ChartNormEqUntiltNormPow Vp Λ kb) (hNY : RadiusNormPowEqVarpiOfAdmissible Vp Λ kb) (hCA : ReductionCongModOfOpenMoveSource Vp Λ kb) :
    BallStepsOfOpenMoveSource Vp Λ kb := by
  intro red mt tΛ KV _ _ j F V Tv r₀ om I hAC hCy hr ζ ζ' P P' i q hq hmv hl hl'
  have hint := exists_hasValue_source_of_isOpenMove hmv
  have hint' := exists_hasValue_target_of_isOpenMove hmv
  obtain ⟨j₁, τ₁, ξ, ξe, ρ, hL, hoff, hξe, hAd, hX, hR, hρ⟩ := (I.RD i ζ P hint).mp hl
  obtain ⟨j₂, τ₂, ξ', ξe', ρ', hL', hoff', hξe', hAd', hX', hR', hρ'⟩ := (I.RD i ζ' P' hint').mp hl'
  have hXfix : ∀ a, q.τ (I.D.X a) = C (I.D.X a) := by
    intro a
    obtain ⟨e, hXa, -, -⟩ := hq.2.2
    have := hXa a
    rwa [(I.D.X_eq i).1] at this
  have hXζ' : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a)) :=
    fun a => hasValue_of_isOpenMove_of_expansion_eq_C hmv (I.Xmem i a) (hXfix a) (hX a)
  have hsame : ∀ a, Sum.elim (fun l => ξ' l.1) ξe' (I.lab i a) = Sum.elim (fun l => ξ l.1) ξe (I.lab i a) :=
    fun a => ValueProduct.hasValue_unique Vp ζ'.1 (hX' a) (hXζ' a)
  have hξ : ξ' = ξ := by
    funext l
    by_cases hlJ : l ∈ I.J i
    · have := hsame ((I.lab i).symm (Sum.inl ⟨l, hlJ⟩))
      simpa using this
    · rw [hoff l hlJ, hoff' l hlJ]
  have hξe2 : ξe' = ξe := by
    funext e
    have := hsame ((I.lab i).symm (Sum.inr e))
    simpa using this
  subst hξ hξe2
  have hLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp (I.zc i).C j₁ τ₁ := hL.2.1
  have hvarpi : Vp.v (admissibleMonomial (I.zc i).C ξ') = Vp.v (∏ l, τ₁ l ^ (I.zc i).C.α l) := ReductionBallValuation.v_admissibleMonomial_eq Vp hAd
  have hvπ0 : Vp.v (admissibleMonomial (I.zc i).C ξ') ≠ 0 := by
    rw [hvarpi]; intro h; exact hLift.2.1 (Vp.eq_zero _ h)
  have hvne : admissibleMonomial (I.zc i).C ξ' ≠ 0 := by
    intro h; rw [h, map_zero] at hvπ0; exact hvπ0 rfl
  have hvπ1 : Vp.v (admissibleMonomial (I.zc i).C ξ') < 1 := by rw [hvarpi]; exact hLift.2.2
  obtain ⟨t, ht⟩ := hint ⟨I.D.T, I.D.T_mem i⟩
  obtain ⟨r, hr1, hcg⟩ := hCA red _ F V Tv r₀ om I i q ζ ζ' ξ' ξe' t ρ ρ' hq hmv hint hX ht hρ hρ' hvne
  have hY := hNY red _ F V Tv r₀ om I i ζ ξ' ξe' t P j₁ τ₁ hL hAd hX hoff hξe ht
  have hV := hNV red _ F V Tv r₀ om I hCy (by omega) i P j₁ τ₁ hL
  have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
    apply Real.sSup_nonneg
    rintro x ⟨R, -, -, f, -, rfl⟩
    unfold UntiltPoint.seminorm
    split_ifs <;> simp
  have hwu : ((Vp.v t : NNReal) : ℝ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 := by
    have hp : ((Vp.v t : NNReal) : ℝ) ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 ^ r₀ := by
      rw [← NNReal.coe_pow, hY, hvarpi, hV]
    exact (pow_left_inj₀ (Vp.v t).coe_nonneg hu0 (by omega)).mp hp
  have hw1 : Vp.v t < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := r₀) h
    rw [hY] at this
    exact absurd hvπ1 (not_lt.mpr this)
  have hw0 : 0 < Vp.v t := by
    refine pos_iff_ne_zero.mpr (fun h => hvπ0 ?_)
    rw [← hY, h, zero_pow (by omega)]
  have hπw : Vp.v (admissibleMonomial (I.zc i).C ξ') < Vp.v t := by
    rw [← hY]; exact pow_lt_self_of_lt_one₀ hw0 hw1 (by omega)
  have hrw : r * Vp.v t < Vp.v t := mul_lt_of_lt_one_left hw0 hr1
  obtain ⟨ϖ'', hϖ⟩ := Vp.exists_val (max (Vp.v (admissibleMonomial (I.zc i).C ξ')) (r * Vp.v t))
    (lt_max_of_lt_left (pos_iff_ne_zero.mpr hvπ0)) (max_le (Vp.le_one _) (hrw.le.trans hw1.le))
  have hmw : Vp.v ϖ'' < Vp.v t := by rw [hϖ]; exact max_lt hπw hrw
  have hd1 : ϖ'' ∣ admissibleMonomial (I.zc i).C ξ' := Vp.dvd_of_le _ _ (by rw [hϖ]; exact le_max_left _ _)
  have hd2 : ∀ d : O, Vp.v d ≤ r → ϖ'' ∣ t * d := by
    intro d hd
    apply Vp.dvd_of_le
    rw [hϖ, map_mul]
    calc Vp.v t * Vp.v d ≤ Vp.v t * r := by gcongr
      _ = r * Vp.v t := mul_comm _ _
      _ ≤ _ := le_max_right _ _
  obtain ⟨hsc, hdv⟩ := nearOfReductionCongMod Vp (I.zc i).S (I.zc i).C (I.J i) (I.r' i) j₁ j₂ τ₁ τ₂ ξ' ξe' ϖ'' ρ ρ' hAC
    (I.hJ i) hLift hL'.2.1 hAd hAd' (fun l _ hlJ => by rw [hoff l hlJ, map_one]) hR hR' hd1
    (hmw.trans hw1) (hcg ϖ'' hd1 hd2)
  apply Relation.ReflTransGen.single
  left
  refine ⟨restrictedZariskiChart I i, j₁, j₂, τ₁, τ₂, isChartLift_restrictedZariskiChart I i hL, isChartLift_restrictedZariskiChart I i hL', hsc, ?_⟩
  rw [if_pos rfl, ← hwu, Real.toNNReal_coe]
  exact lt_of_le_of_lt hdv hmw

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

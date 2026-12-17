import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveQuotientValue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TorsorAlgebraUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveOfRadiusValue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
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

namespace ResidueValueOnBall

theorem untiltIdealNorm_nonneg {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} (W : PointSpace Λ KV) (J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (P : UntiltPoint Vp Λ KV t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply Real.sSup_nonneg
  rintro x ⟨R, _, _, f, _, rfl⟩
  unfold UntiltPoint.seminorm
  split_ifs <;> simp

theorem residueMap_coeff_eq_of_hasValue_of_eq {Vp : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {σ : Type} {H G : MvPowerSeries σ K} {F : MvPowerSeries σ O} (hG : H = G)
    (h : ∀ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d G) (coeff d F)) :
    ∀ d (hd : coeff d H ∈ ζ.R), ζ.η ⟨coeff d H, hd⟩ = algebraMap O (FractionRing O) (coeff d F) := by
  subst hG
  exact residueMap_coeff_eq_of_hasValue h

end ResidueValueOnBall

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ResidueValueOnBall Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionBallValuation in
theorem existsLiftMoveOfMemBall_of_existsReduction (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hNV : ChartNormEqUntiltNormPow Vp Λ kb) (hNY : RadiusNormPowEqVarpiOfAdmissible Vp Λ kb) (hRE : ExistsReduction Vp) : ExistsLiftMoveOfMemBall Vp Λ kb := by
  intro red mt tΛ KV _ _ j F V Tv r₀ om I hAC hCy hBR hr P P' hPP'
  obtain ⟨ζ, hζP⟩ := I.exOver P
  obtain ⟨i, hcen⟩ := I.cen ζ
  obtain ⟨j1, τ₀, ξ, ξe, ρ, hL, hout, hue, hA, hX, hR, hρ⟩ := (I.RD i ζ P hcen).mp hζP
  obtain ⟨t, ht⟩ := hcen ⟨I.D.T, I.D.T_mem i⟩
  have hNt : Vp.v t ^ r₀ = Vp.v (admissibleMonomial (I.zc i).C ξ) :=
    hNY red _ F V Tv r₀ om I i ζ ξ ξe t P j1 τ₀ hL hA hX hout hue ht
  have hvar : Vp.v (admissibleMonomial (I.zc i).C ξ) = Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) := v_admissibleMonomial_eq Vp hA
  have hN := hNV red _ F V Tv r₀ om I hCy (by omega) i P j1 τ₀ hL
  have hv0 : 0 < Vp.v (admissibleMonomial (I.zc i).C ξ) := by
    rw [hvar]; exact pos_iff_ne_zero.mpr (fun h => hL.2.1.2.1 (Vp.eq_zero _ h))
  have hv1 : Vp.v (admissibleMonomial (I.zc i).C ξ) < 1 := by rw [hvar]; exact hL.2.1.2.2
  have ht0 : 0 < Vp.v t := by
    rcases (zero_le : 0 ≤ Vp.v t).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow (by omega)] at hNt; exact absurd hNt hv0.ne
  have ht1 : Vp.v t < 1 := by
    by_contra hc
    have := one_le_pow₀ (n := r₀) (not_lt.mp hc)
    rw [hNt] at this
    exact absurd hv1 (not_lt.mpr this)
  have hvt : Vp.v (admissibleMonomial (I.zc i).C ξ) < Vp.v t := by
    rw [← hNt]; exact pow_lt_self_of_lt_one₀ ht0 ht1 (by omega)
  have hu : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1) = Vp.v t := by
    have h1 : ((Vp.v t : NNReal) : ℝ) ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 ^ r₀ := by
      rw [← hN, ← hvar, ← hNt]; push_cast; ring
    have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 := untiltIdealNorm_nonneg V Tv P.1
    rw [← (pow_left_inj₀ (NNReal.coe_nonneg _) hu0 (by omega)).mp h1, Real.toNNReal_coe]
  obtain ⟨j2, τ₂, hL2, hSC, hd⟩ := hBR KV KV p O Vp hAC hCy (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) V (isSeparatedSpace I) (AlgHom.id Λ KV)
    (restrictedZariskiChart I i) P.1 P'.1 j1 τ₀ (Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1)) true hL (by rw [hu]; exact ht1.le)
    (fun h => absurd h (by decide)) hPP'
  rw [if_pos rfl, hu] at hd
  obtain ⟨ϖ'', hϖ⟩ := Vp.exists_val (max (Vp.v (admissibleMonomial (I.zc i).C ξ)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp (I.zc i).C j1 j2))
    (lt_max_of_lt_left hv0) ((max_lt hvt hd).trans ht1).le
  have hmt : Vp.v ϖ'' < Vp.v t := by rw [hϖ]; exact max_lt hvt hd
  have hϖ1 : Vp.v ϖ'' < 1 := hmt.trans ht1
  have hπle : Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) ≤ Vp.v ϖ'' := by rw [← hvar, hϖ]; exact le_max_left _ _
  obtain ⟨hA2, hE⟩ := (nearIffReductionEq Vp (I.zc i).n (I.zc i).S hAC (I.zc i).C j1 j2 τ₀ τ₂ ξ ϖ'' hL.2.1 hL2.2.1 hA hπle
    hϖ1).mp ⟨hSC, by rw [hϖ]; exact le_max_right _ _⟩
  obtain ⟨ρ2, hR2⟩ := hRE (I.zc i).S (I.zc i).C (I.J i) (I.r' i) j2 τ₂ ξ ξe (I.hJ i) hL2.2.1 hA2 hue
  have hcg : CongMod ϖ'' ρ ρ2 :=
    congMod_of_reductionEq (Vp := Vp) (I.zc i).C (I.J i) (I.r' i) j1 j2 τ₀ ξ ξe ϖ'' ρ ρ2 (I.hJ i) hL.2.1 hR hR2 hE
  obtain ⟨w, hw⟩ := Vp.dvd_of_le ϖ'' t hmt.le
  have hw1 : Vp.v w < 1 := by
    by_contra hc
    have : Vp.v t ≤ Vp.v ϖ'' := by
      rw [hw, map_mul]; exact le_mul_of_one_le_right zero_le (not_lt.mp hc)
    exact absurd hmt (not_lt.mpr this)
  choose yf hyf1 hyf2 using fun l => hcg (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l)
  have hcf : ∀ l, ∃ c : O, yf l = t * c ∧ Vp.v c < 1 := by
    intro l
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hyf2 l)
    refine ⟨w * z, by rw [← hz, hw]; ring, ?_⟩
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (Vp.le_one z)) hw1
  choose cf hcf1 hcf2 using hcf
  obtain ⟨q, hq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.existsMixedPresentation kb I.A.K (I.D.CA i) I.D.T (I.D.sep i).1 (by rw [(I.D.X_eq i).1]; exact I.D.T_X)
  obtain ⟨hqT, -, e, hqX, hqθ, -⟩ := id hq
  let a : Fin q.N → O := fun k => Sum.elim (fun m => -cf ((I.σA i).symm m)) (fun _ => (0 : O)) (e.symm k)
  have ha : ∀ k, Vp.v (a k) < 1 := by
    have : ∀ s : Fin (I.D.CA i).m ⊕ Fin (I.D.CA i).e,
        Vp.v (Sum.elim (fun m => -cf ((I.σA i).symm m)) (fun _ => (0 : O)) s) < 1 := by
      rintro (m | b)
      · simp only [Sum.elim_inl, Valuation.map_neg]; exact hcf2 _
      · simp only [Sum.elim_inr, map_zero]; exact zero_lt_one
    exact fun k => this _
  have hak : ∀ l, a (e (Sum.inl (I.σA i l))) = -cf l := by
    intro l; simp [a]
  obtain ⟨ψ, hψ⟩ := GaussNormEqSupOpenMoves.exists_isPowerSeriesEval Vp a ha
  have hcen' : ∀ x ∈ I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 x c := fun x hx => hcen ⟨x, hx⟩
  have hTt : ∀ t', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 I.D.T t' → t' ≠ 0 ∧ Vp.v t' < 1 := by
    intro t' h'
    rw [eq_of_hasValue h' ht]
    exact ⟨fun h0 => by rw [h0, map_zero] at ht0; exact lt_irrefl _ ht0, ht1⟩
  obtain ⟨ζ', hmove, hval⟩ := existsOpenMove Vp kb I.A I.D i q ζ a ψ hcen' (I.coefA i q hq) hqT hTt ha hψ
  have hc' : ∀ x : I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 x c := exists_hasValue_of_isOpenMove hmove
  have hfix : ∀ f ∈ I.D.A i, q.τ f = C f → ∀ c, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 f c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 f c := by
    intro f hf hfC c hc
    have := hval f hf (C c) (residueMap_coeff_eq_of_hasValue_of_eq hfC (hasValue_coeff_C hc))
    rwa [hψ.2.1] at this
  have hT' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 I.D.T t := hfix _ (I.D.T_mem i) (by rw [← hqT]; exact q.apply_radius) t ht
  have hX' : ∀ a', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 (I.D.X a') (Sum.elim (fun l => ξ l.1) ξe (I.lab i a')) := by
    intro a'
    refine hfix _ (I.Xmem i a') ?_ _ (hX a')
    have h := hqX a'
    rwa [(I.D.X_eq i).1] at h
  have hθζ : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 ((I.D.CA i).θ (I.σA i l))
      (valueRingHom ζ.1 (I.D.A i) hcen ⟨(I.D.CA i).θ (I.σA i l), I.θAmem i _⟩) := fun l =>
    hasValue_valueRingHom ζ.1 (I.D.A i) hcen ⟨(I.D.CA i).θ (I.σA i l), I.θAmem i _⟩
  have hθ' : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 ((I.D.CA i).θ (I.σA i l))
      (valueRingHom ζ.1 (I.D.A i) hcen ⟨(I.D.CA i).θ (I.σA i l), I.θAmem i _⟩ - yf l) := by
    intro l
    have := hval _ (I.θAmem i _) _ (residueMap_coeff_eq_of_hasValue_of_eq (hqθ (I.σA i l)) (hasValue_coeff_C_add_C_mul_X (hθζ l) ht (e (Sum.inl (I.σA i l)))))
    rw [map_add, map_mul, hψ.2.1, hψ.2.1, hψ.1, hak] at this
    convert this using 2
    rw [hcf1]
    ring
  have hdivT : admissibleMonomial (I.zc i).C ξ ∣ valueRingHom ζ'.1 (I.D.A i) hc' (uniformizerOnChart I.D i) := by
    unfold uniformizerOnChart
    rw [map_pow, valueRingHom_eq ζ'.1 (I.D.A i) hc' ⟨I.D.T, I.D.T_mem i⟩ hT', I.r₀_eq]
    exact Vp.dvd_of_le _ _ (by rw [map_pow, hNt])
  obtain ⟨φ, hφ⟩ := exists_quotientHom_hasValue_compatible (I.D.A i) ζ'.1 hc' (uniformizerOnChart I.D i) (admissibleMonomial (I.zc i).C ξ) hdivT (I.sπ i)
  have hvne : admissibleMonomial (I.zc i).C ξ ≠ 0 := fun h => by rw [h, map_zero] at hv0; exact lt_irrefl _ hv0
  have hXa : ∀ a', ρ2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (I.zc i).C (I.J i) (I.lab i) a') = φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (I.zc i).C (I.J i) (I.lab i) a') := by
    intro a'
    refine (reduction_torsorCoord_eq _ _ (I.lab i) j2 ξ ξe _ ρ2 hR2 a').trans ?_
    exact (hφ _ ⟨I.D.X a', I.Xmem i a'⟩ _ (I.sX i a').symm (hX' a')).symm
  have hθa : ∀ l, ρ2 (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) = φ (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) := by
    intro l
    rw [hφ _ ⟨_, I.θAmem i _⟩ _ (I.sθ i l).symm (hθ' l)]
    have h2 := hρ _ ⟨_, I.θAmem i _⟩ _ (I.sθ i l).symm (hθζ l)
    rw [map_sub, ← h2, hyf1 l]
    ring
  have hsup : (Finset.univ.sup fun k => Vp.v (a k)) < 1 := (Finset.sup_lt_iff (by norm_num)).2 fun k _ => ha k
  have hres : ∀ e0, ∃ y : O, Ideal.Quotient.mk _ y = ρ2 e0 - φ e0 ∧
      Vp.v y ≤ max (Finset.univ.sup fun k => Vp.v (a k)) (Vp.v ϖ'') := by
    intro e0
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I.sπ i e0)
    obtain ⟨c, hc⟩ := hcen x
    obtain ⟨c', hc'x⟩ := hc' x
    obtain ⟨y1, hy1, hy1m⟩ := hcg e0
    have hrs := valuation_sub_le_sup_of_isOpenMove (I.D.A i) q ζ.1 ζ'.1 hcen a ψ hψ (I.coefA i q hq) hval x c c' hc hc'x
    refine ⟨c - c' - y1, ?_, ?_⟩
    · rw [map_sub, map_sub, hy1, ← hρ e0 x c hx hc, ← hφ e0 x c' hx hc'x]
      ring
    · exact (Valuation.map_sub _ _ _).trans (max_le_max (by rw [Valuation.map_sub_swap]; exact hrs)
        (v_le_of_dvd Vp (Ideal.mem_span_singleton.mp hy1m)))
  have hEq : ρ2 = φ := ringHom_eq_of_formallyUnramified_torsorAlgebra Vp kb (I.zc i).S (I.zc i).C (I.J i) (I.lab i) (admissibleMonomial (I.zc i).C ξ) ρ2 φ
    (I.unr i) hvne hXa hθa (exists_mem_span_of_forall_v_le_lt_one Vp _ _ (max_lt hsup hϖ1) hres)
  refine ⟨ζ, ζ', hζP, ?_, ⟨i, q, Or.inl hq, hmove⟩⟩
  exact (I.RD i ζ' P' hc').mpr ⟨j2, τ₂, ξ, ξe, ρ2, hL2, hout, hue, hA2, hX', hR2,
    fun e0 x c hx hcx => by rw [hEq]; exact hφ e0 x c hx hcx⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

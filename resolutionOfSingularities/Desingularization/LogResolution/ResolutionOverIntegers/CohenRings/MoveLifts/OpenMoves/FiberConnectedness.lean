import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationProductBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.LiesOverSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem FiberTorusMoves.isAdmissible_and_reductionEq_of_isChartLift (Vp : PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    {mt : ℕ} {t : Fin mt → k} {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (P : UntiltPoint Vp k K t)
    (j j' : c.S →+* WittVector p O) (τ₀ τ₀' ξ : Fin c.n → O) (hAC : MonicPolynomialsHaveRoots Vp) (hCy : UntiltFieldIsValued Vp)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ₀) (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j' τ₀')
    (hA : IsAdmissible Vp c.C τ₀ ξ) : IsAdmissible Vp c.C τ₀' ξ ∧ ReductionEq c.C j j' (admissibleMonomial c.C ξ) := by
  have hsp' : Ideal.span {P.ξ} = Ideal.span {j' (c.C.definingEquation p)} := ReductionUniqueness.span_untiltGenerator_eq_span_definingEquation hL'
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j' := ReductionUniqueness.isNear_of_isChartLift hCy hL hL'
  have hdV : ∀ r, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' ≤ r := fun r => by
    refine le_trans (Finset.sup_le fun i _ => ?_) (zero_le : (0 : NNReal) ≤ r)
    have h0 : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (c.C.definingEquation p)) (j' (c.C.coord i) - j (c.C.coord i)) ≤ Vp.v 0 := by
      apply UntiltNormSpanBounds.untiltNorm_le_of_mem_span
      have hm : j' (c.C.coord i) - j (c.C.coord i) ∈ Ideal.span {j' (c.C.definingEquation p)} := by
        rw [← hsp']; exact ReductionUniqueness.sub_mem_span_untiltGenerator hCy hL hL' _ _ (c.hx i).symm
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hm
    rw [map_zero, nonpos_iff_eq_zero] at h0
    rw [h0, zero_div]
  have hπ : Vp.v (∏ i, τ₀ i ^ c.C.α i) = Vp.v (admissibleMonomial c.C ξ) := (ReductionBallValuation.v_admissibleMonomial_eq Vp hA).symm
  have hϖ1 : Vp.v (admissibleMonomial c.C ξ) < 1 := hπ ▸ hL.2.1.2.2
  exact (nearIffReductionEq Vp c.n c.S hAC c.C j j' τ₀ τ₀' ξ (admissibleMonomial c.C ξ) hL.2.1 hL'.2.1 hA hπ.le hϖ1).mp ⟨hsc, hdV _⟩

theorem fiberConnectedByOpenMoves_of_chartNormEq (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hNV : ChartNormEqUntiltNormPow Vp Λ kb) (hNY : RadiusNormPowEqVarpiOfAdmissible Vp Λ kb) (hRU : ReductionUniqueOfSubsetCoords Vp) (hM2 : ExistsOpenMoveOfRadiusValue Vp) :
    FiberConnectedByOpenAndTorusMoves Vp Λ kb := by
  intro red mt tΛ KV _ _ j F V Tv r₀ om I hAC hCy hr ζ ζ' P i hP hP' hS
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨hR, hR', hS⟩ := hS
  have hO : ∀ x : I.D.A i, ∃ c : O, ζ.1.η ⟨x, hR x x.2⟩ = algebraMap O (FractionRing O) c := fun x => by
    have h1 := (hS x x.2).1
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm at h1
    rw [dif_pos (hR x x.2)] at h1
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ (by exact_mod_cast h1)
    exact ⟨c, hc.symm⟩
  have hO' : ∀ x : I.D.A i, ∃ c : O, ζ'.1.η ⟨x, hR' x x.2⟩ = algebraMap O (FractionRing O) c := fun x => by
    have h1 := (hS x x.2).2.1
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm at h1
    rw [dif_pos (hR' x x.2)] at h1
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ (by exact_mod_cast h1)
    exact ⟨c, hc.symm⟩
  let e := integralResidueMap Vp (I.D.A i) ζ.1 (fun x hx => hR x hx) hO
  let e' := integralResidueMap Vp (I.D.A i) ζ'.1 (fun x hx => hR' x hx) hO'
  have hval : ∀ x : I.D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 x (e x) := fun x =>
    ⟨hR x x.2, (algebraMap_integralResidueMap Vp (I.D.A i) ζ.1 (fun x hx => hR x hx) hO x).symm⟩
  have hval' : ∀ x : I.D.A i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 x (e' x) := fun x =>
    ⟨hR' x x.2, (algebraMap_integralResidueMap Vp (I.D.A i) ζ'.1 (fun x hx => hR' x hx) hO' x).symm⟩
  have hres0 : ∀ x, Vp.v (e' x - e x) < 1 := fun x => by
    have h1 := (hS x x.2).2.2
    rw [← algebraMap_integralResidueMap Vp (I.D.A i) ζ.1 (fun x hx => hR x hx) hO x,
      ← algebraMap_integralResidueMap Vp (I.D.A i) ζ'.1 (fun x hx => hR' x hx) hO' x, ← map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap] at h1
    rw [← Valuation.map_neg, neg_sub]
    exact_mod_cast h1
  obtain ⟨j1, τ₀, ξ, ξe, ρ, hL, hout, hue, hA, hX, hRE, hρ⟩ := (I.RD i ζ P (fun a => ⟨e a, hval a⟩)).mp hP
  obtain ⟨j2, τ₀', ξ', ξe', ρ', hL', hout', hue', hA', hX', hRE', hρ'⟩ :=
    (I.RD i ζ' P (fun a => ⟨e' a, hval' a⟩)).mp hP'
  have hXv : ∀ a, e ⟨I.D.X a, I.Xmem i a⟩ = Sum.elim (fun l => ξ l.1) ξe (I.lab i a) := fun a =>
    ValueUniqueness.hasValue_unique Vp (hval _) (hX a)
  have hXv' : ∀ a, e' ⟨I.D.X a, I.Xmem i a⟩ = Sum.elim (fun l => ξ' l.1) ξe' (I.lab i a) := fun a =>
    ValueUniqueness.hasValue_unique Vp (hval' _) (hX' a)
  let t := e ⟨I.D.T, I.D.T_mem i⟩
  have hNt : Vp.v t ^ r₀ = Vp.v (admissibleMonomial (I.zc i).C ξ) :=
    hNY red _ F V Tv r₀ om I i ζ ξ ξe t P j1 τ₀ hL hA hX hout hue (hval ⟨I.D.T, I.D.T_mem i⟩)
  have hvar : Vp.v (admissibleMonomial (I.zc i).C ξ) = Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) := ReductionBallValuation.v_admissibleMonomial_eq Vp hA
  have hvar1 : Vp.v (admissibleMonomial (I.zc i).C ξ) < 1 := by rw [hvar]; exact hL.2.1.2.2
  have hvar0 : Vp.v (admissibleMonomial (I.zc i).C ξ) ≠ 0 := by
    rw [hvar]; exact fun h0 => hL.2.1.2.1 (Vp.eq_zero _ h0)
  have hϖt : Vp.v (admissibleMonomial (I.zc i).C ξ) < Vp.v t := by
    have h := ValueUniqueness.lt_of_pow_eq (Vp.v t : ℝ) (Vp.v (admissibleMonomial (I.zc i).C ξ) : ℝ) r₀ (by positivity)
      (by exact_mod_cast hNt) (by exact_mod_cast pos_iff_ne_zero.mpr hvar0) (by exact_mod_cast hvar1) hr
    exact_mod_cast h
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖt; exact absurd hϖt (not_lt.mpr zero_le)
  have ht1 : Vp.v t < 1 := by
    by_contra hge
    have h1 : Vp.v t = 1 := le_antisymm (Vp.le_one t) (not_lt.mp hge)
    rw [h1, one_pow] at hNt
    exact absurd hvar1 (not_lt.mpr hNt.le)
  obtain ⟨hAdm, hRq⟩ : IsAdmissible Vp (I.zc i).C τ₀' ξ ∧ ReductionEq (I.zc i).C j1 j2 (admissibleMonomial (I.zc i).C ξ) :=
    FiberTorusMoves.isAdmissible_and_reductionEq_of_isChartLift Vp (I.zc i) P.1 j1 j2 τ₀ τ₀' ξ hAC hCy hL hL' hA
  have hvar' : Vp.v (admissibleMonomial (I.zc i).C ξ') = Vp.v (admissibleMonomial (I.zc i).C ξ) := by
    rw [ReductionBallValuation.v_admissibleMonomial_eq Vp hA', ReductionBallValuation.v_admissibleMonomial_eq Vp hAdm]
  have hϖ'1 : Vp.v (admissibleMonomial (I.zc i).C ξ') < 1 := hvar' ▸ hvar1
  have hθρ : ∀ l, ρ (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) =
      Ideal.Quotient.mk _ (e ⟨_, I.θAmem i (I.σA i l)⟩) := fun l => hρ _ _ _ (I.sθ i l).symm (hval _)
  have hθρ' : ∀ l, ρ' (torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l) =
      Ideal.Quotient.mk _ (e' ⟨_, I.θAmem i (I.σA i l)⟩) := fun l => hρ' _ _ _ (I.sθ i l).symm (hval' _)
  have hJd : ∀ l (hl : l ∈ I.J i), ∃ x x' L L' m : O, x ≠ 0 ∧ Vp.v L = 1 ∧ L * x = ξ l ∧ L' * x' = ξ' l ∧
      x' - x = m * (admissibleMonomial (I.zc i).C ξ * x) ∧
      Vp.v (e ⟨_, I.θAmem i (I.σA i l)⟩ - L) ≤ Vp.v (admissibleMonomial (I.zc i).C ξ) ∧
      Vp.v (e' ⟨_, I.θAmem i (I.σA i l)⟩ - L') ≤ Vp.v (admissibleMonomial (I.zc i).C ξ') := by
    intro l hl
    have hxs : l ∈ (I.zc i).C.xs := I.hJ i hl
    obtain ⟨L, hL1, hL2⟩ := hRE.2.1 ⟨l, hl⟩
    obtain ⟨L', hL1', hL2'⟩ := hRE'.2.1 ⟨l, hl⟩
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hRq.2 l hxs)
    have hθE : torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l = torsorVar p (I.zc i).C (I.J i) (I.r' i) (Sum.inl ⟨l, hl⟩) := by
      unfold torsorRadiusCoord; rw [dif_pos hl]
    obtain ⟨w, hw, hjw⟩ := hL.2.1.1 l hxs
    have hxe : WittVector.constantCoeff (j1 ((I.zc i).C.coord l)) = τ₀ l * WittVector.constantCoeff w := by
      have hjw' : j1 ((I.zc i).C.coord l) = WittVector.teichmuller p (τ₀ l) * w := hjw
      rw [hjw', map_mul]
      congr 1
    have hτ : τ₀ l ≠ 0 := by
      intro h0
      have h2 : (∏ l, τ₀ l ^ (I.zc i).C.α l) = 0 := Finset.prod_eq_zero (Finset.mem_univ l)
        (by rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp ((I.zc i).C.α_pos l hxs))])
      exact hL.2.1.2.1 h2
    have hvw : Vp.v (WittVector.constantCoeff w) = 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_eq_one_of_isUnit (hw.map _)
    have hvx : Vp.v (WittVector.constantCoeff (j1 ((I.zc i).C.coord l))) = Vp.v (τ₀ l) := by
      rw [hxe, map_mul, hvw, mul_one]
    have hx0 : WittVector.constantCoeff (j1 ((I.zc i).C.coord l)) ≠ 0 := by
      rw [hxe]; exact mul_ne_zero hτ (hw.map _).ne_zero
    refine ⟨_, _, L, L', m, hx0, ?_, hL1, hL1', ?_, ?_, ?_⟩
    · have h1 := congrArg Vp.v hL1
      rw [map_mul, hvx, hA l hxs] at h1
      have hv0 : Vp.v (τ₀ l) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_ne_zero hτ
      calc Vp.v L = Vp.v L * Vp.v (τ₀ l) / Vp.v (τ₀ l) := by rw [mul_div_cancel_right₀ _ hv0]
        _ = 1 := by rw [h1, div_self hv0]
    · rw [← hm]
    · apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_of_mk_eq_mk
      rw [← hθρ l, hθE, hL2]
    · apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_of_mk_eq_mk
      rw [← hθρ' l, hθE, hL2']
  have hu : ∀ a, ∃ u, Sum.elim (fun l => ξ' l.1) ξe' (I.lab i a) =
      Sum.elim (fun l => ξ l.1) ξe (I.lab i a) * u ∧ Vp.v (u - 1) < 1 := by
    intro a
    have hr0 := hres0 ⟨I.D.X a, I.Xmem i a⟩
    rw [hXv, hXv'] at hr0
    rcases hlab : I.lab i a with ⟨l, hl⟩ | ε
    · rw [hlab] at hr0
      simp only [Sum.elim_inl] at hr0 ⊢
      obtain ⟨x, x', L, L', m, hx0, hvL, hLx, hLx', hxx, hc, hc'⟩ := hJd l hl
      have hcc := hres0 ⟨_, I.θAmem i (I.σA i l)⟩
      obtain ⟨hne, hlt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.mul_ne_zero_and_v_sub_lt_v_mul hx0 hvL hxx hc hc' hcc hvar1 hϖ'1
      rw [← hLx, ← hLx']
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.exists_eq_mul_v_sub_one_lt_one hne hlt
    · rw [hlab] at hr0
      simp only [Sum.elim_inr] at hr0 ⊢
      have hne : ξe ε ≠ 0 := fun h0 => by have := hue ε; rw [h0, map_zero] at this; exact zero_ne_one this
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.exists_eq_mul_v_sub_one_lt_one hne (by rw [hue ε]; exact hr0)
  choose u hu using hu
  obtain ⟨ζg, g, hmove, hvg, hresg, hvT, hgX, hgθ⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.exists_isOpenMove_torusPres_mul_coords hM2 I i ζ e hval u (fun a => (hu a).2) ht0 ht1
  have hXg : ∀ a (h : (I.D.CA i).X a ∈ I.D.A i), g ⟨_, h⟩ = e' ⟨_, h⟩ := by
    intro a h
    have e1 : (⟨(I.D.CA i).X a, h⟩ : I.D.A i) = ⟨I.D.X a, I.Xmem i a⟩ :=
      Subtype.ext (congrFun (I.D.X_eq i).1 a)
    rw [e1, hgX a, hXv a, hXv' a]
    exact (hu a).1.symm
  have hθg : ∀ m (h : (I.D.CA i).θ m ∈ I.D.A i),
      Vp.v (e' ⟨_, h⟩ - g ⟨_, h⟩) < Vp.v (g ⟨I.D.T, I.D.T_mem i⟩) := by
    intro m h
    have e1 : (⟨(I.D.CA i).θ m, h⟩ : I.D.A i) = ⟨_, I.θAmem i (I.σA i ((I.σA i).symm m))⟩ :=
      Subtype.ext (by rw [Equiv.apply_symm_apply])
    rw [e1, hgθ, hvT]
    set l := (I.σA i).symm m
    by_cases hl : l ∈ I.J i
    · rw [dif_pos hl]
      obtain ⟨x, x', L, L', m', hx0, hvL, hLx, hLx', hxx, hc, hc'⟩ := hJd l hl
      have hua := (hu ((I.lab i).symm (Sum.inl ⟨l, hl⟩))).1
      simp only [Equiv.apply_symm_apply, Sum.elim_inl] at hua
      rw [← hLx, ← hLx'] at hua
      refine lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_mul_le_max hx0 hxx hua hc hc') ?_
      rw [hvar', max_self]; exact hϖt
    · rw [dif_neg hl, mul_one]
      have hθE : torsorRadiusCoord p (I.zc i).C (I.J i) (I.r' i) l = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p (I.zc i).C (I.J i) (I.r' i) ((I.zc i).C.coord l) := by
        unfold torsorRadiusCoord; rw [dif_neg hl]
      have h1 : Vp.v (e ⟨_, I.θAmem i (I.σA i l)⟩ - WittVector.constantCoeff (j1 ((I.zc i).C.coord l))) ≤
          Vp.v (admissibleMonomial (I.zc i).C ξ) := by
        apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_of_mk_eq_mk; rw [← hθρ l, hθE, hRE.1]
      have h2 : Vp.v (e' ⟨_, I.θAmem i (I.σA i l)⟩ - WittVector.constantCoeff (j2 ((I.zc i).C.coord l))) ≤
          Vp.v (admissibleMonomial (I.zc i).C ξ') := by
        apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_of_mk_eq_mk; rw [← hθρ' l, hθE, hRE'.1]
      have h3 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_le_of_mem_span_singleton (Vp := Vp) (hRq.1 ((I.zc i).C.coord l))
      rw [hvar'] at h2
      refine lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_max_v_sub _ (WittVector.constantCoeff (j2 ((I.zc i).C.coord l))) _) (max_lt
        (lt_of_le_of_lt h2 hϖt) (lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_max_v_sub _ (WittVector.constantCoeff (j1 ((I.zc i).C.coord l))) _)
          (max_lt (lt_of_le_of_lt h3 hϖt) ?_)))
      rw [← Valuation.map_neg, neg_sub]; exact lt_of_le_of_lt h1 hϖt
  have hucl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.UniformlyClose Vp e' e := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.uniformlyClose_of_fg (I.D.A i) (I.D.chart i).1.1 e' e _ hvar1 (fun c => ?_) hres0
    obtain ⟨s, hs0⟩ := Ideal.Quotient.mk_surjective (residueFieldToQuotient p I.ek (I.kap i) c)
    have hs : residueFieldToTorsorAlgebraOfChart p I.ek (I.kap i) (I.J i) (I.r' i) c = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p (I.zc i).C (I.J i) (I.r' i) s := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, hs0]; rfl
    have h1 := hρ _ (algebraMap kb _ c) _ (I.sκ i c).symm (hval _)
    have h2 := hρ' _ (algebraMap kb _ c) _ (I.sκ i c).symm (hval' _)
    rw [hs, hRE.1] at h1
    rw [hs, hRE'.1] at h2
    have h3 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_le_of_mem_span_singleton (Vp := Vp) (hRq.1 s)
    have h4 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_of_mk_eq_mk (Vp := Vp) h2.symm
    rw [hvar'] at h4
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_max_v_sub _ (WittVector.constantCoeff (j2 s)) _).trans (max_le h4
      ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_max_v_sub _ (WittVector.constantCoeff (j1 s)) _).trans (max_le h3 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.v_sub_le_of_mk_eq_mk h1))))
  have hresg' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.UniformlyClose Vp e' g := hucl.trans hresg.symm
  obtain ⟨q, hq, hmA⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves.exists_isMixedTaylorPresentation_isOpenMove I.A I.D i ζg.1 ζ'.1 g e' hvg hval' (I.coefA i) hXg hθg hresg'
  exact Relation.ReflTransGen.head (Or.inr ⟨i, hmove⟩)
    (Relation.ReflTransGen.single (Or.inl ⟨i, q, Or.inl hq, hmA⟩))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

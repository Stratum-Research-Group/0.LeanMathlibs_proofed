import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ZeroSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.UniformlyClose
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveReductionCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationRingUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusTwistInvariance
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem residueMap_coeff_eq_of_hasValue {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {N : ℕ}
    (G : MvPowerSeries (Fin N) K) (F : MvPowerSeries (Fin N) O) (h : ∀ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d G) (coeff d F)) :
    ∀ d (hd : coeff d G ∈ ζ.R), ζ.η ⟨coeff d G, hd⟩ = algebraMap O (FractionRing O) (coeff d F) := by
  intro d hd
  obtain ⟨_, e⟩ := h d
  exact e

theorem hasValue_coeff_C_add_C_mul_X {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {N : ℕ} (k : Fin N)
    {x y : K} {cx cy : O} (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x cx) (hy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ y cy) (d : Fin N →₀ ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d (C x + C y * X k : MvPowerSeries (Fin N) K))
      (coeff d (C cx + C cy * X k : MvPowerSeries (Fin N) O)) := by
  simp only [map_add, coeff_C, coeff_C_mul, coeff_X]
  split_ifs
  · simp only [mul_one]; exact hasValue_add hx hy
  · simp only [mul_zero, add_zero]; exact hx
  · simp only [mul_one, zero_add]; exact hy
  · simp only [mul_zero, add_zero]; exact hasValue_zero ζ

theorem hasValue_coeff_C {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {N : ℕ}
    {x : K} {cx : O} (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x cx) (d : Fin N →₀ ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d (C x : MvPowerSeries (Fin N) K)) (coeff d (C cx : MvPowerSeries (Fin N) O)) := by
  simp only [coeff_C]
  split_ifs
  · exact hx
  · exact hasValue_zero ζ

theorem exists_isOpenMove_add_unitCoord {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι)
    (q : LocalPresentation kb A.K) (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CB i) D.T q) (hcoef : ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f))
    (ζ : TubeTiltPoint Vp A) (hInt : ∀ x ∈ D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 x c)
    (hT : ∀ t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 D.T t → t ≠ 0 ∧ Vp.v t < 1) (a' : Fin (D.CB i).e → O) (ha' : ∀ b, Vp.v (a' b) < 1) :
    ∃ ζ' : TubeTiltPoint Vp A, IsOpenMove Vp (D.A i) q ζ.1 ζ'.1 ∧ (∀ x ∈ D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 x c) ∧
      (∀ a c, (D.CB i).X a ∈ D.A i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 ((D.CB i).X a) c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 ((D.CB i).X a) c) ∧
      (∀ m c, (D.CB i).θ m ∈ D.A i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 ((D.CB i).θ m) c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 ((D.CB i).θ m) c) ∧
      (∀ b c, (D.CB i).ω b ∈ D.A i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 ((D.CB i).ω b) c →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 ((D.CB i).ω b) (c + a' b)) ∧
      (∀ t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 D.T t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ'.1 D.T t) := by
  classical
  obtain ⟨hqT, -, e, hqX, hqθ, hqω⟩ := hq
  let a : Fin q.N → O := fun k => Sum.elim (fun _ => 0) a' (e.symm k)
  have ha : ∀ k, Vp.v (a k) < 1 := by
    intro k
    show Vp.v (Sum.elim (fun _ => 0) a' (e.symm k)) < 1
    rcases e.symm k with m | b
    · simp
    · exact ha' b
  have haω : ∀ b, a (e (Sum.inr b)) = a' b := by
    intro b; simp [a]
  have haθ : ∀ m, a (e (Sum.inl m)) = 0 := by
    intro m; simp [a]
  obtain ⟨ψ, hψ⟩ := GaussNormEqSupOpenMoves.exists_isPowerSeriesEval Vp a ha
  obtain ⟨ζ', hmove, hval⟩ := existsOpenMove Vp kb A D i q ζ a ψ hInt hcoef hqT hT ha hψ
  have hψC : ∀ c, ψ (C c) = c := hψ.2.1
  have hψX : ∀ k, ψ (X k) = a k := hψ.1
  refine ⟨ζ', hmove, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hcf : ∀ d, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 (coeff d (q.τ x)) c := fun d => hInt _ (hcoef x hx d)
    choose F hF using hcf
    exact ⟨ψ (fun d => F d), hval x hx (fun d => F d) (residueMap_coeff_eq_of_hasValue ζ.1 _ _ hF)⟩
  · intro a0 c hm hc
    have := hval _ hm (C c) (residueMap_coeff_eq_of_hasValue ζ.1 _ _ (by rw [hqX]; exact hasValue_coeff_C ζ.1 hc))
    rwa [hψC] at this
  · intro m c hm hc
    obtain ⟨t, ht⟩ := hInt _ (D.T_mem i)
    have := hval _ hm (C c + C t * X (e (Sum.inl m)))
      (residueMap_coeff_eq_of_hasValue ζ.1 _ _ (by rw [hqθ]; exact hasValue_coeff_C_add_C_mul_X ζ.1 _ hc ht))
    rwa [map_add, map_mul, hψC, hψC, hψX, haθ, mul_zero, add_zero] at this
  · intro b c hm hc
    have := hval _ hm (C c + C 1 * X (e (Sum.inr b)))
      (residueMap_coeff_eq_of_hasValue ζ.1 _ _ (by
        intro d
        have h1 := hasValue_coeff_C_add_C_mul_X ζ.1 (e (Sum.inr b)) hc (hasValue_one ζ.1) d
        rw [hqω]
        simpa only [map_one, one_mul] using h1))
    rwa [map_add, map_mul, hψC, hψC, hψX, haω, one_mul] at this
  · intro t ht
    have := hval _ (D.T_mem i) (C t) (residueMap_coeff_eq_of_hasValue ζ.1 _ _ (by
      rw [show q.τ D.T = C D.T from hqT ▸ q.apply_radius]; exact hasValue_coeff_C ζ.1 ht))
    rwa [hψC] at this

theorem exists_lt_one_v_sub_le_of_isOpenMove {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (A : Subalgebra kb K) (q : LocalPresentation kb K)
    (hcoef : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (hmv : IsOpenMove Vp A q ζ ζ')
    (hInt : ∀ x ∈ A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x c) :
    ∃ r : NNReal, r < 1 ∧ ∀ x ∈ A, ∀ c c' : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' x c' → Vp.v (c' - c) ≤ r := by
  obtain ⟨r1, hr1, hr1T⟩ := openMove_of_perfectCompleteValuation Vp kb K A q ζ ζ' 1 A.one_mem hmv hInt
  refine ⟨r1, hr1, fun x hx c c' hc hc' => ?_⟩
  have m1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod A 1 (q.τ x) x := OpenMoveCongruence.coeffsCongrMod_of_coeff_sub_eq_mul _ _ _ _ fun d =>
    ⟨coeff d (q.τ x - C x), by
      rw [map_sub]
      refine sub_mem (hcoef x hx d) ?_
      rw [coeff_C]
      split_ifs
      · exact hx
      · exact zero_mem _, (one_mul _).symm⟩
  obtain ⟨d, hd1, hd2⟩ := hr1T x hx m1 c c' 1 hc hc' (OpenMoveCongruence.hasValue_one Vp ζ)
  rw [hd1, one_mul]; exact hd2

theorem isOpenMove_reverse_of_unitCoord_shift {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι)
    (q : LocalPresentation kb A.K) (hq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CB i) D.T q) (hcoef : ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f))
    (ζQ ζ0 : TubeTiltPoint Vp A) (hIntQ : ∀ x ∈ D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 x c)
    (hInt0 : ∀ x ∈ D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 x c) (hT0 : ∀ t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 D.T t → t ≠ 0 ∧ Vp.v t < 1)
    (hmv0 : IsOpenMove Vp (D.A i) q ζQ.1 ζ0.1) (a' : Fin (D.CB i).e → O) (ha' : ∀ b, Vp.v (a' b) < 1)
    (hX0 : ∀ a c, (D.CB i).X a ∈ D.A i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 ((D.CB i).X a) c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 ((D.CB i).X a) c)
    (hθ0 : ∀ m c, (D.CB i).θ m ∈ D.A i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 ((D.CB i).θ m) c → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 ((D.CB i).θ m) c)
    (hω0 : ∀ b c, (D.CB i).ω b ∈ D.A i → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 ((D.CB i).ω b) c →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 ((D.CB i).ω b) (c + a' b)) :
    IsOpenMove Vp (D.A i) q ζ0.1 ζQ.1 := by
  obtain ⟨ζ2, hmv2, hInt2, hX2, hθ2, hω2, -⟩ := exists_isOpenMove_add_unitCoord A D i q hq hcoef ζ0 hInt0 hT0 (fun b => -a' b)
    (fun b => by rw [Valuation.map_neg]; exact ha' b)
  have hInt2' : ∀ a : D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ2.1 a c := fun a => hInt2 a a.2
  have hIntQ' : ∀ a : D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 a c := fun a => hIntQ a a.2
  obtain ⟨r1, hr1, hc1⟩ := exists_lt_one_v_sub_le_of_isOpenMove (D.A i) q hcoef ζQ.1 ζ0.1 hmv0 hIntQ
  obtain ⟨rb, hr2, hc2⟩ := exists_lt_one_v_sub_le_of_isOpenMove (D.A i) q hcoef ζ0.1 ζ2.1 hmv2 hInt0
  haveI := FiberTorusMoves.charP_of_ringHom Vp (D.A i) (valueRingHom ζQ.1 (D.A i) hIntQ')
  have hφ := ringHom_eq_of_formallyUnramified_valuationRing Vp kb A.K (D.A i) (D.CB i) (valueRingHom ζ2.1 (D.A i) hInt2') (valueRingHom ζQ.1 (D.A i) hIntQ')
    (D.etale i).2 ?_ ?_
  · obtain ⟨hA0, hA2, hcf, a, ψ, ha, hψ, hf⟩ := hmv2
    refine ⟨hA0, fun x hx => ?_, hcf, a, ψ, ha, hψ, fun f hfA => ?_⟩
    · obtain ⟨c, h, -⟩ := hIntQ x hx; exact h
    obtain ⟨c, hc1', hc2'⟩ := hf f hfA
    refine ⟨c, hc1', fun hf' => ?_⟩
    have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ2.1 f (ψ c) := ⟨hA2 hfA, hc2' (hA2 hfA)⟩
    have h3 := congrArg (fun φ => φ ⟨f, hfA⟩) hφ
    beta_reduce at h3
    rw [valueRingHom_eq_of_hasValue ζ2.1 _ hInt2' ⟨f, hfA⟩ h2] at h3
    have h4 := hasValue_valueRingHom ζQ.1 _ hIntQ' ⟨f, hfA⟩
    rw [← h3] at h4
    obtain ⟨_, e⟩ := h4
    exact e
  · intro a h
    obtain ⟨cQ, hcQ⟩ := hIntQ' ⟨_, h⟩
    rw [valueRingHom_eq_of_hasValue _ _ _ _ hcQ]
    apply valueRingHom_eq_of_hasValue
    rcases a with a | m | b
    · exact hX2 a cQ h (hX0 a cQ h hcQ)
    · exact hθ2 m cQ h (hθ0 m cQ h hcQ)
    · have := hω2 b (cQ + a' b) h (hω0 b cQ h hcQ)
      rwa [add_neg_cancel_right] at this
  · refine FiberTorusMoves.UniformlyClose.exists_sub_mem_span ⟨max rb r1, max_lt hr2 hr1, fun x => ?_⟩
    obtain ⟨c0, hc0⟩ := hInt0 x x.2
    have e1 := hc2 x x.2 c0 _ hc0 (hasValue_valueRingHom ζ2.1 _ hInt2' x)
    have e2 := hc1 x x.2 _ c0 (hasValue_valueRingHom ζQ.1 _ hIntQ' x) hc0
    have : valueRingHom ζ2.1 (D.A i) hInt2' x - valueRingHom ζQ.1 (D.A i) hIntQ' x =
        (valueRingHom ζ2.1 (D.A i) hInt2' x - c0) + (c0 - valueRingHom ζQ.1 (D.A i) hIntQ' x) := by ring
    rw [this]
    exact (Vp.v.map_add _ _).trans (max_le_max e1 e2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial

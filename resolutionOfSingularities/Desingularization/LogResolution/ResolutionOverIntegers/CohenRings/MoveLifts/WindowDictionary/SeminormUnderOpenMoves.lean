import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormBoundsOnSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoveSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace StableNormLeAlongMove

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_one (R : Subalgebra k K) {σ : Type} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_mul (R : Subalgebra k K) {σ : Type} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun x _ => R.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_pow (R : Subalgebra k K) {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (n : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one R
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul R ih hF

theorem hasCoeffsIn_finsuppProd (R : Subalgebra k K) {σ τ : Type} (c : σ → MvPowerSeries τ K) (hc : ∀ i, HasCoeffsIn (R : Set K) (c i))
    (e : σ →₀ ℕ) : HasCoeffsIn (R : Set K) (e.prod fun s n => c s ^ n) := by
  classical
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun F => HasCoeffsIn (R : Set K) F) (fun _ _ ha hb => hasCoeffsIn_mul R ha hb)
    (hasCoeffsIn_one R) (fun s _ => hasCoeffsIn_pow R (hc s) _)

theorem coeff_subst_mem_support_and_toFun_le {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) {σ τ : Type} [Finite σ]
    (c : σ → MvPowerSeries τ K) (hcR : ∀ i, HasCoeffsIn (R : Set K) (c i)) (hc0 : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ e, coeff e F ∈ R ∧ w.v (coeff e F) ≤ B) (d : τ →₀ ℕ) :
    coeff d (subst c F) ∈ R ∧ w.v (coeff d (subst c F)) ≤ B := by
  classical
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs F d)]
  have key := sum_mem_support_and_toFun_le w (coeff_subst_finite hs F d).toFinset
    (fun e => coeff e F • coeff d (e.prod fun s n => c s ^ n)) hB (fun e _ => by
      have h1 := hF e
      have h2 : coeff d (e.prod fun s n => c s ^ n) ∈ R := hasCoeffsIn_finsuppProd R c hcR e d
      rw [smul_eq_mul]
      refine ⟨hw.1 (R.mul_mem h1.1 h2), ?_⟩
      rw [w.mul _ (hw.1 h1.1) _ (hw.1 h2)]
      have := (hw.2 _ h2).1
      nlinarith [w.nonneg (coeff e F), w.nonneg (coeff d (e.prod fun s n => c s ^ n))])
  refine ⟨?_, key.2⟩
  exact R.sum_mem fun e _ => by
    rw [smul_eq_mul]; exact R.mul_mem (hF e).1 (hasCoeffsIn_finsuppProd R c hcR e d)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem seminorm_le_of_isOpenMove_of_coeff_le {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hm : IsOpenMove V A q ζ ζ')
    {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hw : LiesOverSeminormPoint ζ w) {g : K} (hg : g ∈ A) {B : ℝ}
    (hB : ∀ d, w.v (coeff d (q.τ g)) ≤ B) : ζ'.seminorm g ≤ B := by
  obtain ⟨hA, hA', hco, a, ψ, ha, hψ, hc⟩ := hm
  obtain ⟨c, hc1, hc2⟩ := hc g hg
  unfold TiltPoint.seminorm
  rw [dif_pos (hA' hg), hc2, ExistsChartFormOfTiltPoint.norm_algebraMap]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.v_le_of_v_coeff_le_real V ψ hψ.2.1 c B fun d => ?_
  have hd := hA (hco g hg d)
  have h := hB d
  rw [hw.2] at h
  unfold TiltPoint.seminorm at h
  rw [dif_pos hd, hc1 d hd, ExistsChartFormOfTiltPoint.norm_algebraMap] at h
  exact h

theorem seminorm_le_one_of_isOpenMove {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hm : IsOpenMove V A q ζ ζ') {f : K}
    (hf : f ∈ A) : ζ.seminorm f ≤ 1 ∧ ζ'.seminorm f ≤ 1 := by
  obtain ⟨hA, hA', hco, a, ψ, ha, hψ, hc⟩ := hm
  obtain ⟨c, hc1, hc2⟩ := hc f hf
  constructor
  · have hd : coeff 0 (q.τ f) ∈ ζ.R := hA (hco f hf 0)
    have e0 : coeff 0 (q.τ f) = f := by rw [coeff_zero_eq_constantCoeff_apply]; exact q.id0 f
    unfold TiltPoint.seminorm
    rw [dif_pos (hA hf)]
    have := hc1 0 hd
    have e1 : ζ.η ⟨f, hA hf⟩ = algebraMap O (FractionRing O) (coeff 0 c) := by
      rw [← this]; congr 1; exact Subtype.ext e0.symm
    rw [e1, ExistsChartFormOfTiltPoint.norm_algebraMap]
    exact_mod_cast V.le_one _
  · unfold TiltPoint.seminorm
    rw [dif_pos (hA' hf), hc2, ExistsChartFormOfTiltPoint.norm_algebraMap]
    exact_mod_cast V.le_one _

end

end StableNormLeAlongMove

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

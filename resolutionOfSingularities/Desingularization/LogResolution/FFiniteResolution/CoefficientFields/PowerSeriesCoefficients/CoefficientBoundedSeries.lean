import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeSeriesFactorization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ValuationCharts.ChartDefs
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
open scoped NNReal
open Polynomial

universe u


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.GoodCharts

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def IsCoeffBounded (F : PowerSeries Ω) : Prop := ∀ i, w (PowerSeries.coeff i F) ≤ 1

def HasValueAt (U : Ω) (F : PowerSeries Ω) (x : Ω) : Prop := ValuationHasSum w (fun i => PowerSeries.coeff i F * U ^ i) x

theorem isCoeffBounded_add {F G : PowerSeries Ω} (hF : IsCoeffBounded w F) (hG : IsCoeffBounded w G) : IsCoeffBounded w (F + G) := fun i => by
  rw [map_add]; exact (Valuation.map_add w _ _).trans (max_le (hF i) (hG i))

theorem isCoeffBounded_mul {F G : PowerSeries Ω} (hF : IsCoeffBounded w F) (hG : IsCoeffBounded w G) : IsCoeffBounded w (F * G) := fun i => by
  rw [PowerSeries.coeff_mul]
  refine Valuation.map_sum_le w (fun q _ => ?_)
  rw [map_mul]
  exact mul_le_one' (hF q.1) (hG q.2)

theorem isCoeffBounded_C {c : Ω} (hc : w c ≤ 1) : IsCoeffBounded w (PowerSeries.C c) := fun i => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact hc
  · simp

theorem isCoeffBounded_one : IsCoeffBounded w (1 : PowerSeries Ω) := by
  have := isCoeffBounded_C w (c := (1 : Ω)) (by simp); simpa using this

theorem isCoeffBounded_pow {F : PowerSeries Ω} (hF : IsCoeffBounded w F) (k : ℕ) : IsCoeffBounded w (F ^ k) := by
  induction k with
  | zero => simpa using isCoeffBounded_one w
  | succ k ih => rw [pow_succ]; exact isCoeffBounded_mul w ih hF

theorem isCoeffBounded_sum (s : Finset ℕ) (T : ℕ → PowerSeries Ω) (hT : ∀ i ∈ s, IsCoeffBounded w (T i)) : IsCoeffBounded w (∑ i ∈ s, T i) :=
  Finset.sum_induction _ (IsCoeffBounded w) (fun a b ha hb => isCoeffBounded_add w ha hb)
    (fun i => by simp) hT

theorem isCoeffBounded_of_coeffsIn (R : Subring Ω) (hR : ∀ x : R, w (x : Ω) ≤ 1) {F : PowerSeries Ω}
    (hF : ExchangeSeries.CoeffsIn (adicCompletion w R) F) : IsCoeffBounded w F := fun i =>
  AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hR (hF i)

variable {w}

theorem hasValueAt_add {U : Ω} {F G : PowerSeries Ω} {x y : Ω} (hF : HasValueAt w U F x) (hG : HasValueAt w U G y) : HasValueAt w U (F + G) (x + y) := by
  have := ValuationSummation.valuationHasSum_add w hF hG
  unfold HasValueAt
  refine AdicExpansion.valuationHasSum_congr w (fun i => ?_) this
  rw [map_add, add_mul]

theorem hasValueAt_neg {U : Ω} {F : PowerSeries Ω} {x : Ω} (hF : HasValueAt w U F x) : HasValueAt w U (-F) (-x) := by
  have := AdicExpansion.valuationHasSum_mul_left w (-1) hF
  unfold HasValueAt
  refine AdicExpansion.valuationHasSum_congr w (fun i => ?_) (by simpa using this)
  rw [map_neg]; ring

theorem hasValueAt_sub {U : Ω} {F G : PowerSeries Ω} {x y : Ω} (hF : HasValueAt w U F x) (hG : HasValueAt w U G y) : HasValueAt w U (F - G) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hasValueAt_add hF (hasValueAt_neg hG)

theorem hasValueAt_C (U c : Ω) : HasValueAt w U (PowerSeries.C c) c := by
  intro ε hε
  refine ⟨1, fun M hM => ?_⟩
  have : ∑ j ∈ Finset.range M, PowerSeries.coeff j (PowerSeries.C c) * U ^ j = c := by
    rw [← Finset.sum_range_add_sum_Ico _ hM]
    rw [Finset.sum_eq_zero (s := Finset.Ico 1 M) (fun j hj => by
      rw [PowerSeries.coeff_C, if_neg (by simp at hj; omega), zero_mul])]
    simp
  rw [this, sub_self, map_zero]; exact hε

theorem hasValueAt_mul {U : Ω} (hU : w U < 1) {F G : PowerSeries Ω} {x y : Ω} (hFb : IsCoeffBounded w F) (hGb : IsCoeffBounded w G)
    (hF : HasValueAt w U F x) (hG : HasValueAt w U G y) : HasValueAt w U (F * G) (x * y) := by
  have hb : ∀ (H : PowerSeries Ω), IsCoeffBounded w H → ∀ k, w (PowerSeries.coeff k H * U ^ k) ≤ (w U) ^ k := fun H hH k => by
    rw [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_right (hH k) zero_le).trans (by rw [one_mul])
  have := ValuationSummation.valuationHasSum_cauchyProduct_mul w hU (hb F hFb) (hb G hGb) hF hG
  unfold HasValueAt
  refine AdicExpansion.valuationHasSum_congr w (fun j => ?_) this
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have : U ^ j = U ^ i * U ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
  rw [this]; ring

theorem hasValueAt_pow {U : Ω} (hU : w U < 1) {F : PowerSeries Ω} {x : Ω} (hFb : IsCoeffBounded w F) (hF : HasValueAt w U F x) (k : ℕ) :
    HasValueAt w U (F ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using hasValueAt_C (w := w) U 1
  | succ k ih => rw [pow_succ, pow_succ]; exact hasValueAt_mul hU (isCoeffBounded_pow w hFb k) hFb ih hF

theorem hasValueAt_sum {U : Ω} (s : Finset ℕ) (T : ℕ → PowerSeries Ω) (x : ℕ → Ω) (hT : ∀ i ∈ s, HasValueAt w U (T i) (x i)) :
    HasValueAt w U (∑ i ∈ s, T i) (∑ i ∈ s, x i) := by
  have := WeierstrassPreparation.valuationHasSum_finsetSum w s (fun i n => PowerSeries.coeff n (T i) * U ^ n) x hT
  unfold HasValueAt
  refine AdicExpansion.valuationHasSum_congr w (fun n => ?_) this
  rw [map_sum, Finset.sum_mul]

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.GoodCharts

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

instance instCharPPowerSeries : CharP (PowerSeries Ω) p :=
  charP_of_injective_algebraMap (algebraMap Ω (PowerSeries Ω)).injective p

theorem iterateFrobenius_powerSeries_apply (j : ℕ) (F : PowerSeries Ω) : iterateFrobenius (PowerSeries Ω) p j F = F ^ p ^ j :=
  iterateFrobenius_def p j F

theorem eval_map_pow_eq_eval_iterateFrobenius_comp {H : Subring Ω} (φ : H →+* PowerSeries Ω) (PH : Polynomial H) (x : PowerSeries Ω) (j : ℕ) :
    ((PH.map φ).eval x) ^ p ^ j = ((PH.map ((iterateFrobenius (PowerSeries Ω) p j).comp φ)).eval (x ^ p ^ j)) := by
  rw [← iterateFrobenius_powerSeries_apply (p := p), ← iterateFrobenius_powerSeries_apply (p := p), Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.GoodCharts

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem eval_map_iterateFrobenius_pow (P : Polynomial Ω) (j : ℕ) (x : Ω) :
    (P.map (iterateFrobenius Ω p j)).eval (x ^ p ^ j) = (P.eval x) ^ p ^ j := by
  rw [← iterateFrobenius_def p j x, ← iterateFrobenius_def p j (P.eval x), Polynomial.eval_map,
    Polynomial.eval₂_at_apply]

theorem isLastDominantIndex_zero_eval_map {H : Subring Ω} (φ : H →+* PowerSeries Ω) (hφb : ∀ x : H, IsCoeffBounded w (φ x))
    {r s : ℝ≥0} (hr : 0 < r) (hr1 : r < 1) (j : ℕ) (T1 : Ω) (hT1 : w T1 ≤ 1) (a' : H) (Gt : PowerSeries Ω)
    (hG : PowerSeries.C (T1 ^ p ^ j) = φ a' + Gt) (hGt : IsLastDominantIndex w r Gt 1 s)
    (PH PHq : Polynomial H) (hq : ∀ m, (PHq.coeff m : Ω) = (PH.coeff m : Ω) ^ p ^ j) (hP : PH ≠ 0)
    (β : Ω) (hβ : β ^ p ^ j = (a' : Ω))
    (hfar : ∀ ρ : Ω, (PH.map H.subtype).eval ρ = 0 → s < w (ρ ^ p ^ j - a'))
    (hmono : ∀ i, (PHq.comp (X + C a')).coeff i = 0 ∨
      IsLastDominantIndex w r (φ ((PHq.comp (X + C a')).coeff i)) 0 (w (((PHq.comp (X + C a')).coeff i : H) : Ω))) :
    IsLastDominantIndex w r ((PH.map φ).eval (PowerSeries.C T1)) 0 (w ((PH.map H.subtype).eval β)) := by
  classical
  set q := p ^ j with hqdef
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos j
  have hs := LastDominantIndex.pos_of_isLastDominantIndex hGt
  set A := (PH.map φ).eval (PowerSeries.C T1) with hA
  set Q := PHq.comp (X + C a') with hQ
  have hAb : IsCoeffBounded w A := by
    rw [hA, Polynomial.eval_eq_sum_range]
    refine isCoeffBounded_sum w _ _ (fun i _ => isCoeffBounded_mul w ?_ (isCoeffBounded_pow w (isCoeffBounded_C w hT1) i))
    rw [Polynomial.coeff_map]; exact hφb _
  have hfr : PH.map ((iterateFrobenius (PowerSeries Ω) p j).comp φ) = PHq.map φ := by
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_map, Polynomial.coeff_map, RingHom.comp_apply, iterateFrobenius_powerSeries_apply]
    rw [← map_pow]
    congr 1
    exact Subtype.ext (by rw [hq]; rfl)
  have hAq : A ^ q = ∑ i ∈ Finset.range ((Q.map φ).natDegree + 1), φ (Q.coeff i) * Gt ^ i := by
    rw [hA, hqdef, eval_map_pow_eq_eval_iterateFrobenius_comp, ← hqdef, hfr, ← map_pow, hG, add_comm, ← Polynomial.taylor_eval,
      Polynomial.taylor_apply, Polynomial.eval_eq_sum_range]
    have hc : (PHq.map φ).comp (X + C (φ a')) = Q.map φ := by
      rw [hQ, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [hc]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_map]
  set P := PHq.map H.subtype with hPdef
  have hPfr : P = (PH.map H.subtype).map (iterateFrobenius Ω p j) := by
    apply Polynomial.ext
    intro m
    rw [hPdef, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, iterateFrobenius_def]
    exact hq m
  have hPH0 : PH.map H.subtype ≠ 0 := (Polynomial.map_ne_zero_iff H.subtype_injective).2 hP
  have hP0 : P ≠ 0 := by
    rw [hPfr]; exact (Polynomial.map_ne_zero_iff (iterateFrobenius_inj Ω p j)).2 hPH0
  have hQc : ∀ i, ((Q.coeff i : H) : Ω) = (P.comp (X + C (a' : Ω))).coeff i := fun i => by
    show H.subtype (Q.coeff i) = _
    rw [← Polynomial.coeff_map, hQ, hPdef, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    rfl
  have hQ0 : ((Q.coeff 0 : H) : Ω) = ((PH.map H.subtype).eval β) ^ q := by
    rw [hQc, ← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
      hPfr, ← hβ, eval_map_iterateFrobenius_pow]
  have hfar' : ∀ ρ', P.eval ρ' = 0 → s < w (ρ' - a') := by
    intro ρ' hρ'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq ρ' hq0
    rw [← hρ, hPfr, eval_map_iterateFrobenius_pow] at hρ'
    have := hfar ρ (pow_eq_zero_iff hq0.ne' |>.1 hρ')
    rwa [hρ] at this
  obtain ⟨-, hdom⟩ := DominantIndex.valuation_coeff_comp_mul_pow_le_eval_of_roots_far w P hP0 (a' : Ω) hs hfar'
  have hPe : P.eval (a' : Ω) = ((Q.coeff 0 : H) : Ω) := by
    rw [hQc, ← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero, LinearMap.id_apply]
  have hTq : IsLastDominantIndex w r (A ^ q) 0 (w ((PH.map H.subtype).eval β) ^ q) := by
    rw [hAq, ← map_pow, ← hQ0]
    refine ExchangeSeries.isLastDominantIndex_zero_sum_mul_pow hr (fun i => φ (Q.coeff i)) (fun i => w ((Q.coeff i : H) : Ω)) Gt hGt _
      (Nat.succ_pos _) ?_ (fun i _ => ?_) (fun i hi => ?_)
    · rcases hmono 0 with h | h
      · exfalso
        have h0 : ((Q.coeff 0 : H) : Ω) = 0 := by rw [h]; rfl
        rw [hQ0] at h0
        have := hfar β (pow_eq_zero_iff hq0.ne' |>.1 h0)
        rw [hβ, sub_self, map_zero] at this
        exact absurd this (not_lt.2 zero_le)
      · exact h
    · rcases hmono i with h | h
      · left; show φ (Q.coeff i) = 0; rw [h, map_zero]
      · right; exact h
    · have := hdom i (by omega)
      rw [hPe, ← hQc i] at this
      exact this
  exact ExchangeSeries.isLastDominantIndex_zero_of_pow hr hr1 hAb hq0 hTq

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.GoodCharts

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def ExistsTaylorMapOnCompletion : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∃ τ : AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2) →+* PowerSeries Ω,
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) (τ g)) ∧
      (∀ (g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2))) (e : ℕ → rc.Sp.ambientSubring), (∀ i, (e i : Ω) = rc.DDw i g) → τ g = PowerSeries.mk (fun i => rc.sig (e i))) ∧
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), ValuationHasSum w (fun i => PowerSeries.coeff i (τ g) * nextCoord σ.toUniformizationState rc ^ i) g) ∧
      ∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) (g : Ω) → Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (τ g) 0 (w (g : Ω))

variable (p) in
def ExistsUnitFactorSeries : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ sU : Ω, ValuationHasSum w (fun i => uu i * ((σ.U - rc.c) / rc.b) ^ i) sU →
      ∃ (E : PowerSeries Ω) (γ : ℝ≥0), ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) E ∧ Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) E 0 γ ∧
        ValuationHasSum w (fun i => PowerSeries.coeff i E * nextCoord σ.toUniformizationState rc ^ i) (ψ0 * sU)

theorem coeffsIn_C {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} (R : Subring Ω) {c : Ω} (hc : c ∈ R) :
    ExchangeSeries.CoeffsIn (adicCompletion w R) (PowerSeries.C c) := fun i => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact AdicCompletionMembership.mem_adicCompletion_of_mem w R hc
  · exact AdicCompletionMembership.mem_adicCompletion_of_mem w R R.zero_mem

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

variable {p : ℕ} [Fact p.Prime]

theorem existsFactorizationWithTaylorShift_of_unitFactorSeries (hT : ExistsTaylorMapOnCompletion.{u} p) (hE : ExistsUnitFactorSeries.{u} p) : ExchangeSeries.ExistsFactorizationWithTaylorShift.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL β hβ e he
  classical
  set H := AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2) with hHdef
  obtain ⟨τ, hτc, hτe, hτT, hτM⟩ := hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hX : HassePreservingTwistNearId p w σ rc := hH.2.2.2
  have hr0 : 0 < w (nextCoord σ.toUniformizationState rc) := ExchangeSeries.valuation_nextCoord_pos σ.toUniformizationState rc hF
  have hU1 : w (nextCoord σ.toUniformizationState rc) < 1 := by
    rw [ExchangeSeries.valuation_nextCoord_eq_exchangeIncrement σ j a rc hC]; exact valuation_exchangeIncrement_lt_one σ j a rc hC
  have hb0 : rc.b ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hb0, -⟩ := hC
    exact hb0
  have ha' : (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j ∈ rc.Sp.ambientSubring := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hL'⟩ := hC
    exact hL'.1
  obtain ⟨hGc, hGt⟩ := ExchangeSeries.exchangeSeries_coeffsIn_and_isLastDominantIndex_one σ j a rc hC hX ch hCh hr0 e he
  have hT1mem : (σ.U - rc.c) / rc.b ∈ ch.ambientSubring := hCh.2.1
  have hchw : ∀ x : ch.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring ch x.2
  have hT1le : w ((σ.U - rc.c) / rc.b) ≤ 1 := valuation_le_one_of_mem_ambientSubring ch hT1mem
  have hbddτ : ∀ x, IsCoeffBounded w (τ x) := fun x => isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw (hτc x)
  set T1 := (σ.U - rc.c) / rc.b with hT1def
  set a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j with ha'def
  set U' := nextCoord σ.toUniformizationState rc with hU'def
  set G := PowerSeries.C (T1 ^ p ^ rc.j) - PowerSeries.mk (fun i => rc.sig (e i)) with hGdef
  let a'H : H := ⟨a', AdicCompletionMembership.mem_adicCompletion_of_mem w _ ha'⟩
  have hτa : τ a'H = PowerSeries.mk (fun i => rc.sig (e i)) := hτe a'H e he
  have hG : PowerSeries.C (T1 ^ p ^ rc.j) = τ a'H + G := by rw [hGdef, hτa]; ring
  have hGb : IsCoeffBounded w G := isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw hGc
  have hGev : HasValueAt w U' G (T1 ^ p ^ rc.j - a') := by
    rw [hGdef, ← hτa]; exact hasValueAt_sub (hasValueAt_C _ _) (hτT a'H)
  have hL2 := hL
  obtain ⟨-, -, -, -, -, hPc, hdeg, -, -, hval, hn⟩ := hL2
  obtain ⟨sU, hsU, hΨ⟩ := hval T1 hT1le
  have hcb : rc.c + rc.b * T1 = σ.U := by rw [hT1def]; field_simp; ring
  simp only [hcb] at hΨ
  have hψeq := ValuationSummation.valuationHasSum_unique w σ.hψ hΨ
  obtain ⟨E, γ, hEc, hEt, hEv⟩ := hE Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL sU hsU
  have hEb : IsCoeffBounded w E := isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw hEc
  have hPH : ∀ k, ((Pk k).coeffs : Set Ω) ⊆ H := fun k x hx => by
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hPc k m
  have hPHq : ∀ k, (((Pk k).map (iterateFrobenius Ω p rc.j)).coeffs : Set Ω) ⊆ H := fun k x hx => by
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    rw [Polynomial.coeff_map, iterateFrobenius_def]
    exact H.pow_mem (hPc k m) _
  let PH : ℕ → Polynomial H := fun k => (Pk k).toSubring H (hPH k)
  let PHq : ℕ → Polynomial H := fun k => ((Pk k).map (iterateFrobenius Ω p rc.j)).toSubring H (hPHq k)
  have hPHc : ∀ k m, (((PH k).coeff m : H) : Ω) = (Pk k).coeff m := fun k m => Polynomial.coeff_toSubring _ _ _
  have hPHmap : ∀ k, (PH k).map H.subtype = Pk k := fun k => Polynomial.map_toSubring _ _ _
  have hPHdeg : ∀ k, ((PH k).map τ).natDegree < p ^ rc.j := fun k =>
    lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [Polynomial.natDegree_toSubring]; exact hdeg k)
  let A : ℕ → PowerSeries Ω := fun k => ((PH k).map τ).eval (PowerSeries.C T1)
  have hAsum : ∀ k, A k = ∑ m ∈ Finset.range (p ^ rc.j), τ ((PH k).coeff m) * PowerSeries.C T1 ^ m := fun k => by
    show ((PH k).map τ).eval (PowerSeries.C T1) = _
    rw [Polynomial.eval_eq_sum_range' (hPHdeg k)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Polynomial.coeff_map]
  have hAc : ∀ k, ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) (A k) := fun k => by
    rw [hAsum]
    refine ExchangeSeries.coeffsIn_sum ch.ambientSubring _ _ (fun m _ => ExchangeSeries.coeffsIn_mul ch.ambientSubring (hτc _) ?_)
    rw [← map_pow]; exact coeffsIn_C ch.ambientSubring (ch.ambientSubring.pow_mem hT1mem m)
  have hAb : ∀ k, IsCoeffBounded w (A k) := fun k => isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw (hAc k)
  have hAev : ∀ k, HasValueAt w U' (A k) ((Pk k).eval T1) := fun k => by
    rw [hAsum, Polynomial.eval_eq_sum_range' (n := p ^ rc.j) (by
      rw [← hPHmap k, Polynomial.natDegree_map_eq_of_injective H.subtype_injective, Polynomial.natDegree_toSubring]
      exact hdeg k)]
    refine hasValueAt_sum _ _ _ (fun m _ => ?_)
    rw [← hPHc k m]
    exact hasValueAt_mul hU1 (hbddτ _) (isCoeffBounded_pow w (isCoeffBounded_C w hT1le) m) (hτT _) (hasValueAt_pow hU1 (isCoeffBounded_C w hT1le) (hasValueAt_C _ _) m)
  refine ⟨E, A, γ, hEc, hAc, hEt, fun k hk => ?_, ?_⟩
  · by_cases hPk : Pk k = 0
    · have hA0 : A k = 0 := by
        rw [hAsum]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        have : (PH k).coeff m = 0 := Subtype.ext (by rw [hPHc, hPk, Polynomial.coeff_zero]; rfl)
        rw [this, map_zero, zero_mul]
      rw [hA0, hPk, Polynomial.eval_zero, map_zero]
      refine ⟨fun i => by simp, fun h => absurd h (lt_irrefl 0)⟩
    · have hfar : ∀ ρ : Ω, ((PH k).map H.subtype).eval ρ = 0 → w (T1 ^ p ^ rc.j - a') < w (ρ ^ p ^ rc.j - a') :=
        fun ρ hρ => by
          rw [hPHmap] at hρ
          exact rootsFarFromCenter Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL k ρ hPk hρ
      have hPH0 : PH k ≠ 0 := fun h0 => hPk (by rw [← hPHmap k, h0, Polynomial.map_zero])
      have hq : ∀ m, ((PHq k).coeff m : Ω) = ((PH k).coeff m : Ω) ^ p ^ rc.j := fun m => by
        rw [Polynomial.coeff_toSubring, hPHc, Polynomial.coeff_map, iterateFrobenius_def]
      have hmono : ∀ i, ((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i = 0 ∨
          Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U') (τ (((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i)) 0
            (w ((((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i : H) : Ω)) := fun i => by
        have hcoe : ((((PHq k).comp (Polynomial.X + Polynomial.C a'H)).coeff i : H) : Ω) =
            (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j))).eval a' := by
          show H.subtype _ = _
          rw [← Polynomial.coeff_map, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
            Polynomial.map_toSubring, ← Polynomial.taylor_coeff, Polynomial.taylor_apply]
          rfl
        rcases hn k i with h | h
        · left; exact Subtype.ext (by rw [hcoe, h]; rfl)
        · right; exact hτM _ (by rw [hcoe]; exact h)
      have htop := isLastDominantIndex_zero_eval_map w τ hbddτ hr0 hU1 rc.j T1 hT1le a'H G hG hGt (PH k) (PHq k) hq hPH0 β hβ hfar hmono
      rw [hPHmap] at htop
      exact ⟨htop.2.1, fun _ => htop⟩
  · have hsum : HasValueAt w U' (∑ k ∈ Finset.range (K + 1), A k * G ^ k)
        (∑ k ∈ Finset.range (K + 1), (Pk k).eval T1 * (T1 ^ p ^ rc.j - a') ^ k) :=
      hasValueAt_sum _ _ _ (fun k _ => hasValueAt_mul hU1 (hAb k) (isCoeffBounded_pow w hGb k) (hAev k) (hasValueAt_pow hU1 hGb hGev k))
    have hsb : IsCoeffBounded w (∑ k ∈ Finset.range (K + 1), A k * G ^ k) :=
      isCoeffBounded_sum w _ _ (fun k _ => isCoeffBounded_mul w (hAb k) (isCoeffBounded_pow w hGb k))
    have := hasValueAt_mul hU1 hEb hsb hEv hsum
    rw [hψeq]
    exact this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

variable {p : ℕ} [Fact p.Prime]

theorem existsExchangeSeriesFactorization_of_unitFactorSeries (hT : ExistsTaylorMapOnCompletion.{u} p) (hE : ExistsUnitFactorSeries.{u} p) : ExchangeSeries.ExistsExchangeSeriesFactorization.{u} p :=
  ExchangeSeries.existsExchangeSeriesFactorization_of_taylorShift (existsFactorizationWithTaylorShift_of_unitFactorSeries hT hE)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationHasSum_rowSums_of_columnSums (b : ℕ → ℕ → Ω) (hb : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m i, (N ≤ m ∨ N ≤ i) → w (b m i) < ε)
    (R : ℕ → Ω) (hR : ∀ m, ValuationHasSum w (fun i => b m i) (R m)) (Cc : ℕ → Ω) (hC : ∀ i, ValuationHasSum w (fun m => b m i) (Cc i))
    {s : Ω} (hs : ValuationHasSum w Cc s) : ValuationHasSum w R s := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := hb (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hs ε hε
  refine ⟨max N N2, fun M hM => ?_⟩
  have hIndexLe : N ≤ M := le_of_max_le_left hM
  have hdc : ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range M, b m i = ∑ m ∈ Finset.range M, ∑ i ∈ Finset.range M, b m i :=
    Finset.sum_comm
  have e : s - ∑ m ∈ Finset.range M, R m = (s - ∑ i ∈ Finset.range M, Cc i) +
      (∑ i ∈ Finset.range M, (Cc i - ∑ m ∈ Finset.range M, b m i) -
        ∑ m ∈ Finset.range M, (R m - ∑ i ∈ Finset.range M, b m i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdc]; ring
  rw [e]
  have h1 : ∀ i ∈ Finset.range M, w (Cc i - ∑ m ∈ Finset.range M, b m i) ≤ ε / 2 := fun i _ =>
    AdicExpansion.valuation_sub_partialSum_le w (hC i) M (fun m hm => (hN m i (Or.inl (hIndexLe.trans hm))).le)
  have h2 : ∀ m ∈ Finset.range M, w (R m - ∑ i ∈ Finset.range M, b m i) ≤ ε / 2 := fun m _ =>
    AdicExpansion.valuation_sub_partialSum_le w (hR m) M (fun i hi => (hN m i (Or.inr (hIndexLe.trans hi))).le)
  refine (w.map_add _ _).trans_lt (max_lt (hN2 M (le_of_max_le_right hM)) ?_)
  exact lt_of_le_of_lt ((w.map_sub _ _).trans (max_le (w.map_sum_le h1) (w.map_sum_le h2))) (half_lt_self hε)

end

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def ExistsContinuousTaylorMapOnCompletion : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∃ τ : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)) →+* PowerSeries Ω,
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) (τ g)) ∧
      (∀ (g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2))) (e : ℕ → rc.Sp.ambientSubring), (∀ i, (e i : Ω) = rc.DDw i g) →
        τ g = PowerSeries.mk (fun i => rc.sig (e i))) ∧
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), ValuationHasSum w (fun i => PowerSeries.coeff i (τ g) * nextCoord σ.toUniformizationState rc ^ i) g) ∧
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) (g : Ω) →
        Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (τ g) 0 (w (g : Ω))) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), w (g : Ω) < η →
        ∀ i, w (PowerSeries.coeff i (τ g)) * w (nextCoord σ.toUniformizationState rc) ^ i < ε

variable (p) in
def MonomialFactorMemCompletion : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
      ψ0 ∈ adicCompletion w rc.Sp.ambientSubring

theorem existsTaylorMapOnCompletion_of_continuous (h : ExistsContinuousTaylorMapOnCompletion.{u} p) : ExistsTaylorMapOnCompletion.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  obtain ⟨τ, h1, h2, h3, h4, -⟩ := h Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  exact ⟨τ, h1, h2, h3, h4⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

variable {p : ℕ} [Fact p.Prime]

theorem existsUnitFactorSeries_of_continuousTaylorMap (hT : ExistsContinuousTaylorMapOnCompletion.{u} p) (hP : MonomialFactorMemCompletion.{u} p) : ExistsUnitFactorSeries.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL sU hsU
  classical
  set H := AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2) with hHdef
  obtain ⟨τ, hτc, -, hτT, hτM, hcont⟩ := hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  have hψ0H := hP Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hr0 : 0 < w (nextCoord σ.toUniformizationState rc) := ExchangeSeries.valuation_nextCoord_pos σ.toUniformizationState rc hF
  have hU1 : w (nextCoord σ.toUniformizationState rc) < 1 := by
    rw [ExchangeSeries.valuation_nextCoord_eq_exchangeIncrement σ j a rc hC]; exact valuation_exchangeIncrement_lt_one σ j a rc hC
  have hchw : ∀ x : ch.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring ch x.2
  have hT1mem : (σ.U - rc.c) / rc.b ∈ ch.ambientSubring := hCh.2.1
  have hT1le : w ((σ.U - rc.c) / rc.b) ≤ 1 := valuation_le_one_of_mem_ambientSubring ch hT1mem
  have hbddτ : ∀ x, IsCoeffBounded w (τ x) := fun x => isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw (hτc x)
  set T1 := (σ.U - rc.c) / rc.b with hT1def
  set U' := nextCoord σ.toUniformizationState rc with hU'def
  have hL2 := hL
  obtain ⟨hψ0m, hu, hu0, hu1, hut, -⟩ := hL2
  let uH : ℕ → H := fun i => ⟨uu i, hu i⟩
  let ψ0H : H := ⟨ψ0, hψ0H⟩
  have hcu : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ m,
      w (PowerSeries.coeff m (τ (uH i))) * w (nextCoord σ.toUniformizationState rc) ^ m < ε := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := hcont ε hε
    obtain ⟨N, hN⟩ := AdicExpansion.exists_lt_of_tendsto_zero hut hη
    exact ⟨N, fun i hi m => hη' (uH i) (hN i hi) m⟩
  have hTp : ∀ i, w T1 ^ i ≤ 1 := fun i => pow_le_one₀ zero_le hT1le
  have hex : ∀ m, ∃ x, ValuationHasSum w (fun i => PowerSeries.coeff m (τ (uH i)) * T1 ^ i) x := fun m =>
    WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hΩ (fun ε hε => by
      obtain ⟨N, hN⟩ := hcu (ε * w (nextCoord σ.toUniformizationState rc) ^ m) (mul_pos hε (pow_pos hr0 m))
      refine ⟨N, fun i hi => ?_⟩
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hTp i))
        (lt_of_mul_lt_mul_right (hN i hi m) zero_le))
  choose Ut hUt using hex
  obtain ⟨hloc, hnoe, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc)
    (isFFinite_groundImage σ.toUniformizationState rc) hF.1 hF.2.1 ch
    (chartCoordsArePBasis p Ω w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc) (isFFinite_groundImage σ.toUniformizationState rc) hF.1 ch)
  have hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : ch.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : ch.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj0 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop x).2.1 hx)
  have hUtc : ∀ m, Ut m ∈ adicCompletion w ch.ambientSubring := fun m =>
    AdicExpansion.mem_adicCompletion_of_tendsto w ch.ambientSubring hinj (f := fun N => ∑ i ∈ Finset.range N, PowerSeries.coeff m (τ (uH i)) * T1 ^ i)
      (fun N => (AdicCompletionMembership.completionSubring w ch.ambientSubring hchw).sum_mem (fun i _ =>
        (AdicCompletionMembership.completionSubring w ch.ambientSubring hchw).mul_mem (hτc _ m)
          ((AdicCompletionMembership.completionSubring w ch.ambientSubring hchw).pow_mem (AdicCompletionMembership.mem_adicCompletion_of_mem w ch.ambientSubring hT1mem) i))) (hUt m)
  set Uh : PowerSeries Ω := PowerSeries.mk Ut with hUhdef
  have hUc : ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) Uh := fun m => by rw [hUhdef, PowerSeries.coeff_mk]; exact hUtc m
  have hUb : IsCoeffBounded w Uh := isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw hUc
  have hUev : HasValueAt w U' Uh sU := by
    have hF' := valuationHasSum_rowSums_of_columnSums w (fun m i => PowerSeries.coeff m (τ (uH i)) * T1 ^ i * U' ^ m) ?_ (fun m => U' ^ m * Ut m)
      (fun m => ?_) (fun i => uu i * T1 ^ i) (fun i => ?_) hsU
    · show ValuationHasSum w (fun m => PowerSeries.coeff m Uh * U' ^ m) sU
      exact AdicExpansion.valuationHasSum_congr w (fun m => by rw [hUhdef, PowerSeries.coeff_mk, mul_comm]) hF'
    · intro ε hε
      obtain ⟨N1, hN1⟩ := hcu ε hε
      obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε hU1
      refine ⟨max N1 N2, fun m i h => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      have hc1 : w (PowerSeries.coeff m (τ (uH i))) ≤ 1 := hbddτ _ m
      rcases h with h | h
      · calc w (PowerSeries.coeff m (τ (uH i))) * w T1 ^ i * w U' ^ m ≤ 1 * 1 * w U' ^ m := by
              gcongr
              exact hTp i
          _ < ε := by
              rw [one_mul, one_mul]
              exact lt_of_le_of_lt (pow_le_pow_right_of_le_one' hU1.le (le_of_max_le_right h)) hN2
      · calc w (PowerSeries.coeff m (τ (uH i))) * w T1 ^ i * w U' ^ m ≤
              w (PowerSeries.coeff m (τ (uH i))) * 1 * w U' ^ m := by
              gcongr
              exact hTp i
          _ < ε := by rw [mul_one]; exact hN1 i (le_trans (le_max_left _ _) h) m
    · have := AdicExpansion.valuationHasSum_mul_left w (U' ^ m) (hUt m)
      exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) this
    · have := AdicExpansion.valuationHasSum_mul_left w (T1 ^ i) (hτT (uH i))
      have e : T1 ^ i * ((uH i : H) : Ω) = uu i * T1 ^ i := by rw [mul_comm]
      rw [e] at this
      exact AdicExpansion.valuationHasSum_congr w (fun m => by ring) this
  have hd : ∀ i, w (PowerSeries.coeff 0 (τ (uH i)) - uu i) ≤ w U' := fun i => by
    have hB : ∀ m, 1 ≤ m → w (PowerSeries.coeff m (τ (uH i)) * U' ^ m) ≤ w U' := fun m hm => by
      rw [map_mul, map_pow]
      calc w (PowerSeries.coeff m (τ (uH i))) * w U' ^ m ≤ 1 * w U' ^ m :=
            mul_le_mul_of_nonneg_right (hbddτ _ m) zero_le
        _ ≤ w U' := by rw [one_mul]; exact pow_le_of_le_one zero_le hU1.le (by omega)
    have := AdicExpansion.valuation_sub_partialSum_le w (hτT (uH i)) 1 hB
    rw [Finset.sum_range_one, pow_zero, mul_one, Valuation.map_sub_swap] at this
    exact this
  obtain ⟨N, hN⟩ := AdicExpansion.exists_lt_of_tendsto_zero hut (show (0 : ℝ≥0) < 1 / 2 by norm_num)
  set B : ℝ≥0 := max (max (w U') (1 / 2)) ((Finset.range (N + 1)).sup (fun i => if 1 ≤ i then w (uu i) else 0))
    with hBdef
  have hB1 : B < 1 := by
    refine max_lt (max_lt hU1 (by norm_num)) ?_
    refine (Finset.sup_lt_iff (by norm_num)).2 (fun i _ => ?_)
    split_ifs with h
    · exact hu1 i h
    · norm_num
  have hui : ∀ i, 1 ≤ i → w (uu i) ≤ B := fun i hi => by
    by_cases hiN : i ≤ N
    · refine le_trans ?_ (le_max_right _ _)
      have := Finset.le_sup (f := fun i => if 1 ≤ i then w (uu i) else 0) (Finset.mem_range.2 (Nat.lt_succ_of_le hiN))
      simpa [if_pos hi] using this
    · exact le_trans (hN i (by omega)).le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdi : ∀ i, 1 ≤ i → w (PowerSeries.coeff 0 (τ (uH i)) * T1 ^ i) ≤ B := fun i hi => by
    rw [map_mul, map_pow]
    refine le_trans (mul_le_of_le_one_right zero_le (hTp i)) ?_
    have e : PowerSeries.coeff 0 (τ (uH i)) = (PowerSeries.coeff 0 (τ (uH i)) - uu i) + uu i := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hd i).trans (le_trans (le_max_left _ _) (le_max_left _ _))) (hui i hi))
  have hd0 : w (PowerSeries.coeff 0 (τ (uH 0))) = 1 := by
    rw [← hu0]
    exact Valuation.map_eq_of_sub_lt w (by rw [hu0]; exact lt_of_le_of_lt (hd 0) hU1)
  have hU0 : w (Ut 0) = 1 := by
    have ht := AdicExpansion.valuation_sub_partialSum_le w (hUt 0) 1 hdi
    rw [Finset.sum_range_one, pow_zero, mul_one] at ht
    rw [← hd0]
    exact Valuation.map_eq_of_sub_lt w (by rw [hd0]; exact lt_of_le_of_lt ht hB1)
  have hUtop : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U') Uh 0 1 := by
    have hc : ∀ i, PowerSeries.coeff i Uh = Ut i := fun i => by rw [hUhdef, PowerSeries.coeff_mk]
    refine ⟨by rw [hc, pow_zero, mul_one, hU0], fun i => ?_, fun i hi => ?_⟩
    · rw [hc]; exact mul_le_one' (by rw [← hc]; exact hUb i) (pow_le_one₀ zero_le hU1.le)
    · rw [hc]
      calc w (Ut i) * w U' ^ i ≤ 1 * w U' ^ i := mul_le_mul_of_nonneg_right (by rw [← hc]; exact hUb i) zero_le
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hU1 (by omega)
  have hψT : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U') (τ ψ0H) 0 (w ψ0) := hτM ψ0H hψ0m
  refine ⟨τ ψ0H * Uh, w ψ0 * 1, ExchangeSeries.coeffsIn_mul ch.ambientSubring (hτc _) hUc, ?_, ?_⟩
  · have := Desingularization.LogResolution.GoodCharts.LastDominantIndex.isLastDominantIndex_mul hr0 (Desingularization.LogResolution.GoodCharts.LastDominantIndex.pos_of_isLastDominantIndex hψT) one_pos hψT hUtop
    simpa using this
  · exact hasValueAt_mul hU1 (hbddτ _) hUb (hτT ψ0H) hUev

theorem existsExchangeSeriesFactorization_of_continuousTaylorMap (hT : ExistsContinuousTaylorMapOnCompletion.{u} p) (hP : MonomialFactorMemCompletion.{u} p) : ExchangeSeries.ExistsExchangeSeriesFactorization.{u} p :=
  existsExchangeSeriesFactorization_of_unitFactorSeries (existsTaylorMapOnCompletion_of_continuous hT) (existsUnitFactorSeries_of_continuousTaylorMap hT hP)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isLastDominantIndex_zero_prod {r : ℝ≥0} (hr : 0 < r) {ι : Type*} (s : Finset ι) (F : ι → PowerSeries Ω) (v : ι → ℝ≥0)
    (hv : ∀ i, 0 < v i) (hF : ∀ i, Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (F i) 0 (v i)) :
    Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (∏ i ∈ s, F i) 0 (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ExchangeSeries.isLastDominantIndex_one (w := w) (r := r))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have := Desingularization.LogResolution.GoodCharts.LastDominantIndex.isLastDominantIndex_mul hr (hv i) (Finset.prod_pos (fun j _ => hv j)) (hF i) ih
    simpa using this

theorem isLastDominantIndex_zero_pow {r : ℝ≥0} (hr : 0 < r) {F : PowerSeries Ω} {v : ℝ≥0} (hF : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r F 0 v) (k : ℕ) :
    Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (F ^ k) 0 (v ^ k) := by
  have := ExchangeSeries.isLastDominantIndex_pow hr hF k
  simpa using this

theorem isLastDominantIndex_zero_of_monomial {H : Subring Ω} (τ : H →+* PowerSeries Ω) (hτb : ∀ x : H, IsCoeffBounded w (τ x)) {r : ℝ≥0} (hr : 0 < r)
    (hr1 : r < 1) {m' : ℕ} (g e : H) (x : Fin m' → H) (a : Fin m' → ℤ)
    (hx0 : ∀ i, (x i : Ω) ≠ 0) (hge : (g : Ω) = e * ∏ i, (x i : Ω) ^ a i) (he : w (e : Ω) = 1)
    (hTe : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (τ e) 0 1) (hTx : ∀ i, Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (τ (x i)) 0 (w (x i : Ω))) :
    Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (τ g) 0 (w (g : Ω)) := by
  classical
  set Pp : H := ∏ i, x i ^ (a i).toNat with hPp
  set Pm : H := ∏ i, x i ^ (-a i).toNat with hPm
  have hxv : ∀ i, 0 < w (x i : Ω) := fun i => (Valuation.pos_iff w).2 (hx0 i)
  have hzp : ∀ i, (x i : Ω) ^ a i * (x i : Ω) ^ (-a i).toNat = (x i : Ω) ^ (a i).toNat := fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    omega
  have heq : g * Pm = e * Pp := by
    apply Subtype.ext
    rw [hPp, hPm]
    push_cast
    rw [hge, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl (fun i _ => hzp i))
  have hTm : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (τ Pm) 0 (∏ i, w (x i : Ω) ^ (-a i).toNat) := by
    rw [hPm, map_prod]
    exact isLastDominantIndex_zero_prod hr _ _ _ (fun i => pow_pos (hxv i) _) (fun i => by rw [map_pow]; exact isLastDominantIndex_zero_pow hr (hTx i) _)
  have hTp : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (τ e * τ Pp) 0 (1 * ∏ i, w (x i : Ω) ^ (a i).toNat) := by
    have h := Desingularization.LogResolution.GoodCharts.LastDominantIndex.isLastDominantIndex_mul hr one_pos (Finset.prod_pos (fun i _ => pow_pos (hxv i) _)) hTe
      (show Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (τ Pp) 0 (∏ i, w (x i : Ω) ^ (a i).toNat) by
        rw [hPp, map_prod]
        exact isLastDominantIndex_zero_prod hr _ _ _ (fun i => pow_pos (hxv i) _) (fun i => by rw [map_pow]; exact isLastDominantIndex_zero_pow hr (hTx i) _))
    simpa using h
  rw [← map_mul, ← heq, map_mul] at hTp
  have hg0 : τ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hTp
    have := Desingularization.LogResolution.GoodCharts.LastDominantIndex.pos_of_isLastDominantIndex hTp
    have h1 := hTp.1
    rw [map_zero, map_zero, zero_mul] at h1
    rw [← h1] at this
    exact lt_irrefl _ this
  obtain ⟨n, γ, hγ, hTg⟩ := Desingularization.LogResolution.GoodCharts.LastDominantIndex.exists_isLastDominantIndex_powerSeries hr hr1 hg0 (hτb g)
  have hVm := Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => pow_pos (hxv i) (-a i).toNat)
  have hprod := Desingularization.LogResolution.GoodCharts.LastDominantIndex.isLastDominantIndex_mul hr hγ hVm hTg hTm
  obtain ⟨hn, hv⟩ := Desingularization.LogResolution.GoodCharts.LastDominantIndex.isLastDominantIndex_unique hprod hTp
  rw [add_zero] at hn
  subst hn
  have hwg : w (g : Ω) * ∏ i, w (x i : Ω) ^ (-a i).toNat = 1 * ∏ i, w (x i : Ω) ^ (a i).toNat := by
    have := congrArg (fun y : H => w (y : Ω)) heq
    rw [hPp, hPm] at this
    push_cast at this
    simpa only [map_mul, map_prod, map_pow, he] using this
  rw [← hwg] at hv
  have := mul_right_cancel₀ (ne_of_gt hVm) hv
  rw [this] at hTg; exact hTg

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isLastDominantIndex_zero_of_coeff {r : ℝ≥0} (hr1 : r < 1) {F : PowerSeries Ω} {v : ℝ≥0} (hv : 0 < v)
    (h0 : w (PowerSeries.coeff 0 F) = v) (h1 : ∀ k, 1 ≤ k → w (PowerSeries.coeff k F) ≤ v) :
    Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r F 0 v := by
  have hlt : ∀ k, 0 < k → w (PowerSeries.coeff k F) * r ^ k < v := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h1 k hk) zero_le)
      (by simpa using mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hr1 hk.ne') hv)
  refine ⟨by rw [pow_zero, mul_one, h0], fun k => ?_, fun k hk => hlt k hk⟩
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [pow_zero, mul_one, h0]
  · exact (hlt k h).le

end

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def ExistsContinuousTaylorMapWithoutTopIndex : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∃ τ : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)) →+* PowerSeries Ω,
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) (τ g)) ∧
      (∀ (g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2))) (e : ℕ → rc.Sp.ambientSubring), (∀ i, (e i : Ω) = rc.DDw i g) →
        τ g = PowerSeries.mk (fun i => rc.sig (e i))) ∧
      (∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), ValuationHasSum w (fun i => PowerSeries.coeff i (τ g) * nextCoord σ.toUniformizationState rc ^ i) g) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : (AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2)), w (g : Ω) < η →
        ∀ i, w (PowerSeries.coeff i (τ g)) * w (nextCoord σ.toUniformizationState rc) ^ i < ε

theorem existsContinuousTaylorMap_of_withoutDominantIndex (h : ExistsContinuousTaylorMapWithoutTopIndex.{u} p) : ExistsContinuousTaylorMapOnCompletion.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  classical
  obtain ⟨τ, hτc, hτe, hτT, hcont⟩ := h Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  refine ⟨τ, hτc, hτe, hτT, fun g hg => ?_, hcont⟩
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hX : HassePreservingTwistNearId p w σ rc := hH.2.2.2
  have hr0 : 0 < w (nextCoord σ.toUniformizationState rc) := ExchangeSeries.valuation_nextCoord_pos σ.toUniformizationState rc hF
  have hU1 : w (nextCoord σ.toUniformizationState rc) < 1 := by
    rw [ExchangeSeries.valuation_nextCoord_eq_exchangeIncrement σ j a rc hC]; exact valuation_exchangeIncrement_lt_one σ j a rc hC
  have hchw : ∀ x : ch.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring ch x.2
  have hspw : ∀ x : rc.Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2
  have hbddτ : ∀ x, IsCoeffBounded w (τ x) := fun x => isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw (hτc x)
  have hHa : IsHasseDerivationAlong p w rc.Sp (rc.wc : Ω) rc.wlog rc.DDw := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, _⟩ := hC
    exact hHa
  obtain ⟨e, heH, he0, heinv, a', hge⟩ := hg
  have he1 : w e = 1 := by
    have h1 : w e * w e⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ he0, map_one]
    refine le_antisymm (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w _ hspw heH) ?_
    calc (1 : ℝ≥0) = w e * w e⁻¹ := h1.symm
      _ ≤ w e * 1 := mul_le_mul_of_nonneg_left (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w _ hspw heinv) zero_le
      _ = w e := mul_one _
  let eH : AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2) := ⟨e, heH⟩
  have hTe : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (τ eH) 0 1 := by
    refine isLastDominantIndex_zero_of_coeff hU1 one_pos ?_ (fun k _ => hbddτ eH k)
    have hB : ∀ m, 1 ≤ m → w (PowerSeries.coeff m (τ eH) * nextCoord σ.toUniformizationState rc ^ m) ≤ w (nextCoord σ.toUniformizationState rc) :=
      fun m hm => by
        rw [map_mul, map_pow]
        calc w (PowerSeries.coeff m (τ eH)) * w (nextCoord σ.toUniformizationState rc) ^ m ≤ 1 * w (nextCoord σ.toUniformizationState rc) ^ m :=
              mul_le_mul_of_nonneg_right (hbddτ eH m) zero_le
          _ ≤ w (nextCoord σ.toUniformizationState rc) := by rw [one_mul]; exact pow_le_of_le_one zero_le hU1.le (by omega)
    have ht := AdicExpansion.valuation_sub_partialSum_le w (hτT eH) 1 hB
    rw [Finset.sum_range_one, pow_zero, mul_one, Valuation.map_sub_swap] at ht
    rw [← he1]
    exact Valuation.map_eq_of_sub_lt w (by rw [he1]; exact lt_of_le_of_lt ht hU1)
  let xH : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → AdicCompletionMembership.completionSubring w rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2) :=
    fun i => ⟨rc.Sp.boundary p w i, AdicCompletionMembership.mem_adicCompletion_of_mem w _ (ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i)⟩
  have hx0 : ∀ i, ((xH i : _) : Ω) ≠ 0 := fun i h0 => rc.Sp.chart.2.1.1 i (Subtype.ext h0)
  have hTx : ∀ i, Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (τ (xH i)) 0 (w ((xH i : _) : Ω)) := by
    intro i
    let ek : ℕ → rc.Sp.ambientSubring := fun k => ⟨rc.DDw k (rc.Sp.boundary p w i), hX.1 k _ (ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i)⟩
    have hτx : τ (xH i) = PowerSeries.mk (fun k => rc.sig (ek k)) := hτe (xH i) ek (fun k => rfl)
    have he0' : ek 0 = ⟨rc.Sp.boundary p w i, ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i⟩ :=
      Subtype.ext (hHa.1 _ (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i)))
    have hv0 : w (rc.sig (ek 0)) = w (rc.Sp.boundary p w i) := by rw [he0']; exact valuation_substitution_boundary σ j a rc hC i
    have hvpos : 0 < w (rc.Sp.boundary p w i) := (Valuation.pos_iff w).2 (hx0 i)
    refine isLastDominantIndex_zero_of_coeff hU1 hvpos (by rw [hτx, PowerSeries.coeff_mk]; exact hv0) (fun k hk => ?_)
    rw [hτx, PowerSeries.coeff_mk]
    by_cases hw : rc.Sp.boundary p w i = (rc.wc : Ω)
    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have hk1 : k = 1 := by omega
        subst hk1
        have hl : rc.wlog = true := by
          rcases hHa.2.2.2.1 with ⟨hl, _⟩ | ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩
          · exact hl
          · exact absurd (hw.trans hk) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions.boundary_ne_param rc.Sp i k)
          · exact absurd (hw.trans hk) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions.boundary_ne_residueCoord rc.Sp i k)
        have e1 : ek 1 = ek 0 := Subtype.ext (by
          show rc.DDw 1 (rc.Sp.boundary p w i) = rc.DDw 0 (rc.Sp.boundary p w i)
          rw [hw, hHa.2.2.2.2.2.1, hl, if_pos rfl, hHa.1 _ (AdicCompletionMembership.mem_adicCompletion_of_mem w _ rc.wc.2)])
        rw [e1, hv0]
      · have e2 : ek k = 0 := Subtype.ext (by
          show rc.DDw k (rc.Sp.boundary p w i) = 0
          rw [hw]; exact hHa.2.2.2.2.2.2 k hk2)
        rw [e2, map_zero, map_zero]; exact zero_le
    · have e2 : ek k = 0 := Subtype.ext (by
        show rc.DDw k (rc.Sp.boundary p w i) = 0
        exact hHa.2.2.2.2.1 k hk _ hw (Or.inl ⟨i, rfl⟩))
      rw [e2, map_zero, map_zero]; exact zero_le
  exact isLastDominantIndex_zero_of_monomial τ hbddτ hr0 hU1 g eH xH a' hx0 hge he1 hTe hTx

theorem existsExchangeSeriesFactorization_of_withoutDominantIndex (hT : ExistsContinuousTaylorMapWithoutTopIndex.{u} p) (hP : MonomialFactorMemCompletion.{u} p) : ExchangeSeries.ExistsExchangeSeriesFactorization.{u} p :=
  existsExchangeSeriesFactorization_of_continuousTaylorMap (existsContinuousTaylorMap_of_withoutDominantIndex hT) hP

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

theorem hasseDerivation_apply_zero {S : CoordinateChart p w κ l} {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω}
    (hHa : IsHasseDerivationAlong p w S wc wlog DD) (k : ℕ) : DD k 0 = 0 := by
  have h0 : (0 : Ω) ∈ adicCompletion w S.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem w _ S.ambientSubring.zero_mem
  have h := (hHa.2.1 k 0 h0 0 h0).1
  rw [add_zero] at h
  linear_combination (-1 : Ω) * h

theorem hasseDerivation_apply_one_eq_zero_of_pos {S : CoordinateChart p w κ l} {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω}
    (hHa : IsHasseDerivationAlong p w S wc wlog DD) : ∀ k, 1 ≤ k → DD k 1 = 0 := by
  have h1 : (1 : Ω) ∈ adicCompletion w S.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem w _ S.ambientSubring.one_mem
  have h0 : DD 0 1 = 1 := hHa.1 1 h1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hL := (hHa.2.1 (m + 1) 1 h1 1 h1).2
    rw [one_mul, Finset.sum_range_succ, Finset.sum_range_succ'] at hL
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [ih (i + 1) (by simp at hi; omega) (by omega), zero_mul])] at hL
    simp only [Nat.sub_self, Nat.sub_zero, h0, zero_add] at hL
    linear_combination (-1 : Ω) * hL

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

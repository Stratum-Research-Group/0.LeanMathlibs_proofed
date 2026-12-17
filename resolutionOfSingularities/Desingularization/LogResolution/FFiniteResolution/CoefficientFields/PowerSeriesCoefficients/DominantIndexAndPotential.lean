import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
import Desingularization.LogResolution.AbhyankarInequality.NewtonPolygonDominantIndex
import Desingularization.LogResolution.RootApproximation.LastDominantIndex
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem infDist_le_valuation_sub (U : Ω) (l : Set Ω) {c : Ω} (hc : c ∈ l) : infDist w U l ≤ w (U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : l)

theorem inPotentialRegion_add_mul (l : Set Ω) (h0 : (0 : Ω) ∈ l) {U a c b zT : Ω} (j : ℕ) (hb : b ≠ 0) (hU : w U < 1)
    (hP : w (U ^ p ^ j - a) < infDist w U l ^ p ^ j)
    (hz : w (zT ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) ≤
      w (((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j)) :
    InPotentialRegion w l U (c + b * zT) := by
  have key : (U - (c + b * zT)) ^ p ^ j = b ^ p ^ j * ((((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) -
      (zT ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j)) := by
    rw [show U - (c + b * zT) = (U - c) - b * zT by ring, sub_pow_char_pow, mul_pow, div_pow]
    field_simp
    ring
  have hUa : b ^ p ^ j * (((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) = U ^ p ^ j - a := by
    rw [div_pow]
    field_simp
    rw [sub_pow_char_pow]
    ring
  have hlt : w (U - (c + b * zT)) ^ p ^ j < infDist w U l ^ p ^ j := by
    rw [← map_pow, key, map_mul]
    calc w (b ^ p ^ j) * w ((((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) -
          (zT ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j))
        ≤ w (b ^ p ^ j) * w (((U - c) / b) ^ p ^ j - (a - c ^ p ^ j) / b ^ p ^ j) := by
          gcongr
          exact (w.map_sub _ _).trans (max_le le_rfl hz)
      _ = w (U ^ p ^ j - a) := by rw [← map_mul, hUa]
      _ < _ := hP
  have hlt' : w (U - (c + b * zT)) < infDist w U l := by
    by_contra hge
    push Not at hge
    exact absurd hlt (not_lt.2 (pow_le_pow_left₀ (by simp) hge _))
  refine ⟨?_, fun c' hc' => lt_of_lt_of_le hlt' (infDist_le_valuation_sub U l hc')⟩
  have h1 : infDist w U l ≤ w U := by simpa using infDist_le_valuation_sub (w := w) U l h0
  have e : c + b * zT = U - (U - (c + b * zT)) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hU ((lt_of_lt_of_le hlt' h1).trans hU))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem potential_le_of_isStrassmannIndex {l : Set Ω} (h0 : (0 : Ω) ∈ l) {U : Ω} (hU : w U ≠ 0) (Ψ : ℕ → Ω) (N : ℕ)
    (hN : IsStrassmannIndex w Ψ (w U) N) : potential w l U Ψ ≤ (N : ℕ∞) := by
  have hr : 0 < w U := lt_of_le_of_ne zero_le (Ne.symm hU)
  unfold potential
  refine iSup_le fun Z => iSup_le fun m => iSup_le fun hZ => ?_
  refine Nat.cast_le.2 (sum_zeroOrder_le_of_isStrassmannIndex hr N Ψ hN Z m (fun z hz => ?_))
  have hwz := valuation_eq_of_inPotentialRegion h0 (hZ z hz).1
  have hz0 : z ≠ 0 := by
    intro h; rw [h, map_zero] at hwz; exact hU hwz.symm
  exact ⟨hwz, (isZeroOfOrderAtLeast_iff hz0 (m z)).1 (hZ z hz).2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex


open scoped NNReal IntermediateField
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable {p : ℕ} [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

variable (p) in
def IsWeierstrassFactorization (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ)
    (Pk : ℕ → Polynomial Ω) : Prop :=
    IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) ψ0 ∧
    (∀ i, uu i ∈ adicCompletion w rc.Sp.ambientSubring) ∧ w (uu 0) = 1 ∧ (∀ i, 1 ≤ i → w (uu i) < 1) ∧
    Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) ∧
    (∀ k i, (Pk k).coeff i ∈ adicCompletion w rc.Sp.ambientSubring) ∧ (∀ k, (Pk k).natDegree < p ^ rc.j) ∧
    (∀ k, K < k → Pk k = 0) ∧ (Pk K).Monic ∧
    (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun j => σ.Ψ j * (rc.c + rc.b * z) ^ j)
        (ψ0 * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval z *
          (z ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ^ k)) ∧
    ∀ k i, (Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j))).eval
        ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) = 0 ∨
      IsMonomialInCompletion w rc.Sp.ambientSubring (rc.Sp.boundary p w) ((Polynomial.hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j))).eval
        ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j))

def IsLargestDominantIndex (Pk : ℕ → Polynomial Ω) (K : ℕ) (β : Ω) (s : ℝ≥0) (k : ℕ) : Prop :=
  k ≤ K ∧ (∀ i ≤ K, w ((Pk i).eval β) * s ^ i ≤ w ((Pk k).eval β) * s ^ k) ∧
    ∀ i ≤ K, k < i → w ((Pk i).eval β) * s ^ i < w ((Pk k).eval β) * s ^ k

end

variable (p) in
def DominantIndexMulLePotential : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ (β : Ω) (k : ℕ), β ^ p ^ rc.j = (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j →
      IsLargestDominantIndex w Pk K β (w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) k →
      ((k : ℕ) : ℕ∞) * (p ^ j : ℕ) ≤ σ.potential

variable (p) in
def ReexpansionIndexEqDominantIndex : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ (β : Ω) (k : ℕ), β ^ p ^ rc.j = (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j →
      IsLargestDominantIndex w Pk K β (w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) k →
      ∃ Ψ' : ℕ → Ω, (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
        IsStrassmannIndex w Ψ' (w (nextCoord σ.toUniformizationState rc)) k

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_isLargestDominantIndex (Pk : ℕ → Polynomial Ω) (K : ℕ) (β : Ω) (s : ℝ≥0) : ∃ k, IsLargestDominantIndex w Pk K β s k := by
  classical
  set f : ℕ → ℝ≥0 := fun i => w ((Pk i).eval β) * s ^ i with hf
  have hne : (Finset.range (K + 1)).Nonempty := ⟨0, by simp⟩
  set M := (Finset.range (K + 1)).sup' hne f
  set T := (Finset.range (K + 1)).filter (fun i => f i = M)
  have hT : T.Nonempty := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hne f
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hfi.symm⟩⟩
  set k := T.max' hT
  have hkT : k ∈ T := T.max'_mem hT
  have hk := Finset.mem_filter.1 hkT
  have hle : ∀ i ≤ K, f i ≤ M := fun i hi =>
    Finset.le_sup' f (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk.1), fun i hi => ?_, fun i hi hki => ?_⟩
  · show f i ≤ f k
    rw [hk.2]; exact hle i hi
  · show f i < f k
    rw [hk.2]
    refine lt_of_le_of_ne (hle i hi) (fun h => ?_)
    have : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), h⟩
    exact absurd (T.le_max' i this) (not_le.2 hki)

end

theorem reexpansionPotentialMulPowLe_of_dominantIndexMulLePotential (hO : DominantIndexMulLePotential.{u} p) (hN : ReexpansionIndexEqDominantIndex.{u} p) : ReexpansionPotentialMulPowLe.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  obtain ⟨ψ0, uu, K, Pk, hL⟩ := hH.2.2.1.2.2.2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)
    (pow_pos (Fact.out : p.Prime).pos rc.j)
  obtain ⟨k, hk⟩ := exists_isLargestDominantIndex w Pk K β
    (w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j))
  have hold := hO Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL β k hβ hk
  obtain ⟨Ψ', hmem, hsum, hidx⟩ :=
    hN Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL β k hβ hk
  refine ⟨Ψ', hmem, hsum, ?_⟩
  have hU0 : w (nextCoord σ.toUniformizationState rc) ≠ 0 := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2.1
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr (isAlgebraic_zero)
  have hpot := potential_le_of_isStrassmannIndex (l := (imageAdjoinField σ.toUniformizationState rc : Set Ω)) (zero_mem _) hU0 Ψ' k hidx
  exact le_trans (by gcongr) hold

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable {p : ℕ} [Fact p.Prime]

noncomputable def expansionPolynomial {Ω : Type u} [Field Ω] (Pk : ℕ → Polynomial Ω) (K q : ℕ) (a' : Ω) : Polynomial Ω :=
  ∑ k ∈ Finset.range (K + 1), Pk k * (X ^ q - C a') ^ k

variable (p) in
def DominantIndexMulLeRootCount : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ (β : Ω) (k : ℕ), β ^ p ^ rc.j = (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j →
      IsLargestDominantIndex w Pk K β (w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) k →
      ∃ (Z : Finset Ω) (m : Ω → ℕ), (∀ z ∈ Z, w z ≤ 1 ∧
        w (z ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ≤
          w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ∧
        (X - C z) ^ m z ∣ expansionPolynomial Pk K (p ^ rc.j) ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) ∧
      k * p ^ j ≤ ∑ z ∈ Z, m z

variable (p) in
def ZeroOrderOfRootMultiplicity : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ (z : Ω) (m : ℕ), w z ≤ 1 →
      (X - C z) ^ m ∣ expansionPolynomial Pk K (p ^ rc.j) ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) →
      IsZeroOfOrderAtLeast w σ.Ψ (rc.c + rc.b * z) m

theorem dominantIndexMulLePotential_of_rootCount_of_zeroOrder (hC : DominantIndexMulLeRootCount.{u} p) (hT : ZeroOrderOfRootMultiplicity.{u} p) : DominantIndexMulLePotential.{u} p := by
  classical
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL β k hβ hk
  have hExchangeStepData : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  obtain ⟨_, hj, _, _, _, _, hP, _, _, hb0, _⟩ := hExchangeStepData
  obtain ⟨Z, m, hZ, hsum⟩ := hC Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL β k hβ hk
  set f : Ω → Ω := fun z => rc.c + rc.b * z with hf
  have hinj : Function.Injective f := fun x y h => by
    have : rc.b * x = rc.b * y := by simpa [hf] using h
    exact mul_left_cancel₀ hb0 this
  set m' : Ω → ℕ := fun y => m ((y - rc.c) / rc.b) with hm'
  have hm'f : ∀ z, m' (f z) = m z := fun z => by
    simp only [hm', hf]
    congr 1
    field_simp
    ring
  have hsum' : ∑ y ∈ Z.image f, m' y = ∑ z ∈ Z, m z := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    exact Finset.sum_congr rfl fun z _ => hm'f z
  have hreg : ∀ y ∈ Z.image f, InPotentialRegion w (σ.l : Set Ω) σ.U y ∧ IsZeroOfOrderAtLeast w σ.Ψ y (m' y) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hz1, hzs, hdvd⟩ := hZ z hz
    refine ⟨inPotentialRegion_add_mul (σ.l : Set Ω) (zero_mem σ.l) rc.j hb0 σ.hU hP hzs, ?_⟩
    rw [hm'f]
    exact hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL z (m z) hz1 hdvd
  have hle : ((∑ y ∈ Z.image f, m' y : ℕ) : ℕ∞) ≤ σ.potential := by
    unfold UniformizationState.potential potential
    exact le_iSup_of_le (Z.image f) (le_iSup_of_le m' (le_iSup_of_le hreg le_rfl))
  rw [hsum'] at hle
  refine le_trans ?_ hle
  rw [← Nat.cast_mul]
  exact Nat.cast_le.2 hsum

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex


open scoped NNReal
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_eq_of_valuationHasSum_of_dominant {a : ℕ → Ω} {s : Ω} (h : ValuationHasSum w a s) (i₀ : ℕ) (hdom : ∀ k, k ≠ i₀ → w (a k) < w (a i₀)) :
    w s = w (a i₀) := by
  classical
  have hpos : w (a i₀) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hdom (i₀ + 1) (by omega)))
  obtain ⟨N, hN⟩ := h (w (a i₀)) (pos_iff_ne_zero.2 hpos)
  set M := max N (i₀ + 1)
  have hM := hN M (le_max_left _ _)
  have hmem : i₀ ∈ Finset.range M := Finset.mem_range.2 (by omega)
  have hsplit : ∑ j ∈ Finset.range M, a j = a i₀ + ∑ j ∈ (Finset.range M).erase i₀, a j :=
    (Finset.add_sum_erase _ _ hmem).symm
  have hrest : w (∑ j ∈ (Finset.range M).erase i₀, a j) < w (a i₀) :=
    Valuation.map_sum_lt w hpos (fun k hk => hdom k (Finset.ne_of_mem_erase hk))
  have hSumValEq : w (∑ j ∈ Finset.range M, a j) = w (a i₀) := by
    rw [hsplit]; exact Valuation.map_add_eq_of_lt_left w hrest
  have e : s = ∑ j ∈ Finset.range M, a j + (s - ∑ j ∈ Finset.range M, a j) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left w (by rw [hSumValEq]; exact hM), hSumValEq]

theorem valuation_eval_le_sup_coeff (R : Polynomial Ω) {x : Ω} (hx : w x ≤ 1) :
    w (R.eval x) ≤ (Finset.range (R.natDegree + 1)).sup (fun i => w (R.coeff i)) := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le w (fun i hi => ?_)
  rw [map_mul, map_pow]
  calc w (R.coeff i) * w x ^ i ≤ w (R.coeff i) * 1 := by gcongr; exact pow_le_one₀ zero_le hx
    _ = w (R.coeff i) := mul_one _
    _ ≤ _ := Finset.le_sup (f := fun i => w (R.coeff i)) hi

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability

variable {p : ℕ} [Fact p.Prime]

theorem zeroOrderOfRootMultiplicity : ZeroOrderOfRootMultiplicity.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL z m hz1 hdvd
  classical
  obtain ⟨hExchangeStepData, hcen, -, -⟩ := hH.2.2.1.1
  obtain ⟨_, _, _, _, _, _, _, _, _, hb0, hwb, _⟩ := hExchangeStepData
  obtain ⟨_, huu, _, _, _, _, _, _, _, hid, _⟩ := hL
  have hU1 := σ.hU
  have hcb : w rc.c < 1 ∧ w rc.b < 1 := by
    by_cases hc0 : rc.c = 0
    · rw [hc0, map_zero, hwb, hc0, sub_zero]; exact ⟨by simp, hU1⟩
    · have hlt := hcen hc0
      have hcU : w rc.c ≤ w σ.U := by
        have e : rc.c = σ.U - (σ.U - rc.c) := by ring
        have h2 : w rc.c ≤ max (w σ.U) (w (σ.U - rc.c)) := by
          conv_lhs => rw [e]
          exact w.map_sub _ _
        rcases le_max_iff.1 h2 with h | h
        · exact h
        · exact absurd h (not_le.2 hlt)
      exact ⟨lt_of_le_of_lt hcU hU1, by rw [hwb]; exact lt_of_lt_of_le hlt (hcU.trans_lt hU1).le⟩
  set y := rc.c + rc.b * z with hy
  have hy1 : w y < 1 := by
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt hcb.1 ?_)
    rw [map_mul]
    calc w rc.b * w z ≤ w rc.b * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hcb.2
  have hΨ1 : ∀ j, w (σ.Ψ j) ≤ 1 := fun j => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability.valuation_le_one_of_mem_adicCompletion σ.ch (σ.hΨ j)
  obtain ⟨sU0, _, hF0⟩ := hid z hz1
  obtain ⟨e, he, -⟩ := exists_valuationHasSum_taylor_shift hΩ σ.Ψ y y _ hΨ1 hy1 hy1 hF0
  have he1 : ∀ k, w (e k) ≤ 1 := fun k => by
    have := valuation_sub_sum_range_le_of_valuationHasSum (he k) 0 (fun i _ => by
      rw [map_mul, map_mul, map_pow]
      calc w (i.choose k : Ω) * w (σ.Ψ i) * w y ^ (i - k) ≤ 1 * 1 * 1 := by
            gcongr
            · exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability.valuation_natCast_le_one _
            · exact hΨ1 i
            · exact pow_le_one₀ zero_le hy1.le
        _ = 1 := by simp)
    simpa using this
  have hezero : ∀ i < m, e i = 0 := by
    by_contra hne
    push Not at hne
    let i₀ := Nat.find hne
    have hspec : i₀ < m ∧ e i₀ ≠ 0 := Nat.find_spec hne
    have hmin : ∀ k < i₀, e k = 0 := fun k hk => by
      have := Nat.find_min hne hk
      push Not at this
      exact this (lt_trans hk hspec.1)
    obtain ⟨R, hR⟩ := hdvd
    set BR := (Finset.range (R.natDegree + 1)).sup (fun i => w (R.coeff i))
    have he0 : 0 < w (e i₀) := (Valuation.pos_iff w).2 hspec.2
    have hbpos : 0 < w rc.b := (Valuation.pos_iff w).2 hb0
    set A := w (e i₀) * w rc.b ^ i₀ with hA
    have hApos : 0 < A := mul_pos he0 (pow_pos hbpos _)
    set Kc := w ψ0 * BR with hKc
    have hU0 : σ.U ≠ 0 := fun h0 => σ.Utr (by rw [h0]; exact isAlgebraic_zero)
    have hε : 0 < min 1 (min (w (e i₀)) (A / (Kc + 1))) :=
      lt_min one_pos (lt_min he0 (div_pos hApos (by positivity)))
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hU1
    set s := σ.U ^ N with hs
    have hws : w s = w σ.U ^ N := map_pow _ _ _
    have hs1 : w s < 1 := by rw [hws]; exact lt_of_lt_of_le hN (min_le_left _ _)
    have hse : w s < w (e i₀) := by
      rw [hws]; exact lt_of_lt_of_le hN ((min_le_right _ _).trans (min_le_left _ _))
    have hsA : w s < A / (Kc + 1) := by
      rw [hws]; exact lt_of_lt_of_le hN ((min_le_right _ _).trans (min_le_right _ _))
    have hs0 : 0 < w s := (Valuation.pos_iff w).2 (pow_ne_zero _ hU0)
    set t := rc.b * s with ht
    have hwt : w t ≤ w s := by
      rw [ht, map_mul]
      calc w rc.b * w s ≤ 1 * w s := by gcongr; exact hcb.2.le
        _ = w s := one_mul _
    have ht1 : w t < 1 := lt_of_le_of_lt hwt hs1
    have hte : w t < w (e i₀) := lt_of_le_of_lt hwt hse
    have ht0 : 0 < w t := by rw [ht, map_mul]; exact mul_pos hbpos hs0
    have hzs : w (z + s) ≤ 1 := (w.map_add _ _).trans (max_le hz1 hs1.le)
    obtain ⟨sU, hsU, hFs⟩ := hid (z + s) hzs
    set val := ψ0 * sU * ∑ k ∈ Finset.range (K + 1), (Pk k).eval (z + s) *
          ((z + s) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ^ k with hval
    have hsU1 : w sU ≤ 1 := by
      have := valuation_sub_sum_range_le_of_valuationHasSum hsU 0 (fun i _ => by
        rw [map_mul, map_pow]
        calc w (uu i) * w (z + s) ^ i ≤ 1 * 1 := by
              gcongr
              · exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability.valuation_le_one_of_mem_adicCompletion rc.Sp (huu i)
              · exact pow_le_one₀ zero_le hzs
          _ = 1 := one_mul _)
      simpa using this
    have hPi : ∑ k ∈ Finset.range (K + 1), (Pk k).eval (z + s) *
          ((z + s) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ^ k =
        s ^ m * R.eval (z + s) := by
      have h1 := congrArg (Polynomial.eval (z + s)) hR
      simp only [expansionPolynomial, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
      rw [h1]
      ring
    have hup : w val ≤ Kc * w s ^ m := by
      rw [hval, hPi, map_mul, map_mul, map_mul, map_pow, hKc]
      calc w ψ0 * w sU * (w s ^ m * w (R.eval (z + s))) ≤ w ψ0 * 1 * (w s ^ m * BR) := by
            gcongr
            exact valuation_eval_le_sup_coeff R hzs
        _ = w ψ0 * BR * w s ^ m := by ring
    have hsum : ValuationHasSum w (fun k => e k * t ^ k) val := by
      have h2 := (valuationHasSum_taylor_shift_iff hΨ1 hy1 ht1 he 0 val).2 (by
        have e2 : t + y = rc.c + rc.b * (z + s) := by rw [ht, hy]; ring
        simpa [e2] using hFs)
      simpa using h2
    have hlow : w val = w (e i₀ * t ^ i₀) := by
      refine valuation_eq_of_valuationHasSum_of_dominant hsum i₀ (fun k hk => ?_)
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hmin k hlt, zero_mul, map_zero, map_mul, map_pow]
        exact mul_pos he0 (pow_pos ht0 _)
      · rw [map_mul, map_mul, map_pow, map_pow]
        calc w (e k) * w t ^ k ≤ 1 * w t ^ (i₀ + 1) :=
              mul_le_mul' (he1 k) (pow_le_pow_of_le_one zero_le ht1.le hgt)
          _ = w t ^ i₀ * w t := by rw [one_mul, pow_succ]
          _ < w t ^ i₀ * w (e i₀) := by gcongr
          _ = w (e i₀) * w t ^ i₀ := mul_comm _ _
    have hlow' : w val = A * w s ^ i₀ := by
      rw [hlow, map_mul, map_pow, ht, map_mul, mul_pow, hA]; ring
    have hm : i₀ + 1 ≤ m := hspec.1
    have hsm : w s ^ m ≤ w s ^ i₀ * w s := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one zero_le hs1.le hm
    have key : A * w s ^ i₀ ≤ (Kc * w s) * w s ^ i₀ := by
      rw [← hlow']
      calc w val ≤ Kc * w s ^ m := hup
        _ ≤ Kc * (w s ^ i₀ * w s) := by gcongr
        _ = Kc * w s * w s ^ i₀ := by ring
    have key2 : A ≤ Kc * w s := le_of_mul_le_mul_right key (pow_pos hs0 _)
    have key3 : w s * (Kc + 1) < A := (lt_div_iff₀ (by positivity)).1 hsA
    have : Kc * w s ≤ w s * (Kc + 1) := by rw [mul_comm]; gcongr; exact le_self_add
    exact absurd (key2.trans this) (not_le.2 key3)
  have hZ0 : IsZeroOfOrderAtLeast w e 0 m := by
    intro i hi
    have hterm : ∀ k, ((k.choose i : ℕ) : Ω) * e k * (0 : Ω) ^ (k - i) = 0 := by
      intro k
      rcases lt_trichotomy k i with hki | hki | hki
      · rw [Nat.choose_eq_zero_of_lt hki]; simp
      · rw [hki, hezero i hi]; simp
      · rw [zero_pow (by omega)]; simp
    intro ε hε
    exact ⟨0, fun M _ => by simp [hterm, hε]⟩
  have := taylorShiftZeroOrder Ω w hΩ σ.Ψ e y 0 hΨ1 hy1 (by simp) he m hZ0
  simpa using this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex


open scoped NNReal
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem expansionPolynomial_comp_X_add_C (Pk : ℕ → Polynomial Ω) (K j : ℕ) (a' β : Ω) (hβ : β ^ p ^ j = a') :
    (expansionPolynomial Pk K (p ^ j) a').comp (X + C β) =
      ∑ k ∈ Finset.range (K + 1), (Pk k).comp (X + C β) * X ^ (p ^ j * k) := by
  unfold expansionPolynomial
  rw [sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comp, pow_comp, sub_comp, X_pow_comp, C_comp, add_pow_char_pow, ← C_pow, hβ, add_sub_cancel_right,
    ← pow_mul]

theorem coeff_sum_mul_X_pow_mul_add (A : ℕ → Polynomial Ω) (K q : ℕ) (hq : 0 < q) (hA : ∀ k, (A k).natDegree < q) (k i : ℕ)
    (hi : i < q) :
    (∑ k' ∈ Finset.range (K + 1), A k' * X ^ (q * k')).coeff (q * k + i) =
      if k ≤ K then (A k).coeff i else 0 := by
  rw [finsetSum_coeff]
  have hterm : ∀ k', (A k' * X ^ (q * k')).coeff (q * k + i) = if k' = k then (A k).coeff i else 0 := by
    intro k'
    rw [coeff_mul_X_pow']
    split_ifs with h1 h2 h2
    · subst h2; congr 1; omega
    · apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_lt_of_le (hA k') ?_
      rcases lt_or_gt_of_ne h2 with h | h
      · have : q * k' + q ≤ q * k := by nlinarith
        omega
      · have : q * k + q ≤ q * k' := by nlinarith
        omega
    · subst h2; omega
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_coeff_comp_mul_pow_le_eval_of_roots_far (P : Polynomial Ω) (hP : P ≠ 0) (β : Ω) {r : ℝ≥0} (hr : 0 < r)
    (hfar : ∀ ρ, P.eval ρ = 0 → r < w (ρ - β)) :
    (∀ i, w ((P.comp (X + C β)).coeff i) * r ^ i ≤ w (P.eval β)) ∧
      ∀ i, 0 < i → w ((P.comp (X + C β)).coeff i) * r ^ i < w (P.eval β) := by
  classical
  set A := P.comp (X + C β) with hAdef
  have hA : A ≠ 0 := comp_X_add_C_ne_zero_iff.2 hP
  have h0 : A.coeff 0 = P.eval β := by
    rw [coeff_zero_eq_eval_zero, hAdef, eval_comp]; simp
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_isLargestDominantIndex w (fun i => C (A.coeff i)) A.natDegree 0 r
  simp only [eval_C] at hn2 hn3
  have hlead : 0 < w (A.coeff A.natDegree) * r ^ A.natDegree :=
    mul_pos ((Valuation.pos_iff w).2 (leadingCoeff_ne_zero.2 hA)) (pow_pos hr _)
  have hnpos : 0 < w (A.coeff n) * r ^ n := lt_of_lt_of_le hlead (hn2 _ le_rfl)
  have hle : ∀ i, w (A.coeff i) * r ^ i ≤ w (A.coeff n) * r ^ n := fun i => by
    by_cases hi : i ≤ A.natDegree
    · exact hn2 i hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]; exact zero_le
  have hlt : ∀ i, n < i → w (A.coeff i) * r ^ i < w (A.coeff n) * r ^ n := fun i hi => by
    by_cases hi' : i ≤ A.natDegree
    · exact hn3 i hi' hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]; exact hnpos
  have hcard := ((Desingularization.LogResolution.Henselization.HenselizationField.newtonPolygonRootCount w) A r n hA hr hle).1 hlt
  have hempty : A.roots.filter (fun τ => w τ ≤ r) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro τ hτ hle'
    have hroot : P.eval (τ + β) = 0 := by
      have := (mem_roots hA).1 hτ
      rw [IsRoot, hAdef, eval_comp] at this
      simpa using this
    have := hfar _ hroot
    rw [add_sub_cancel_right] at this
    exact absurd hle' (not_le.2 this)
  rw [hempty, Multiset.card_zero] at hcard
  subst hcard
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · have := hle i; rwa [pow_zero, mul_one, h0] at this
  · have := hlt i hi; rwa [pow_zero, mul_one, h0] at this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem card_roots_comp_X_add_C_of_isLargestDominantIndex (Pk : ℕ → Polynomial Ω) (K j : ℕ) (a' β : Ω) (hβ : β ^ p ^ j = a') {r : ℝ≥0} (hr : 0 < r)
    (hdeg : ∀ k, (Pk k).natDegree < p ^ j) (hK : ∀ k, K < k → Pk k = 0) (hmon : (Pk K).Monic)
    (hfar : ∀ k ρ, Pk k ≠ 0 → (Pk k).eval ρ = 0 → r < w (ρ - β)) (k : ℕ) (htop : IsLargestDominantIndex w Pk K β (r ^ p ^ j) k) :
    Multiset.card (((expansionPolynomial Pk K (p ^ j) a').comp (X + C β)).roots.filter (fun τ => w τ ≤ r)) = p ^ j * k ∧
      (expansionPolynomial Pk K (p ^ j) a').comp (X + C β) ≠ 0 := by
  classical
  set q := p ^ j with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos j
  set A : ℕ → Polynomial Ω := fun k => (Pk k).comp (X + C β) with hAdef
  have hAdeg : ∀ k, (A k).natDegree < q := fun k => by
    simp only [hAdef, natDegree_comp, natDegree_X_add_C, mul_one]; exact hdeg k
  set Q := (expansionPolynomial Pk K q a').comp (X + C β) with hQ
  have hQe : Q = ∑ k ∈ Finset.range (K + 1), A k * X ^ (q * k) := expansionPolynomial_comp_X_add_C Pk K j a' β hβ
  have hcoef : ∀ k' i, i < q → Q.coeff (q * k' + i) = if k' ≤ K then (A k').coeff i else 0 := fun k' i hi => by
    rw [hQe]; exact coeff_sum_mul_X_pow_mul_add A K q hq0 hAdeg k' i hi
  have hA0 : ∀ k', (A k').coeff 0 = (Pk k').eval β := fun k' => by
    rw [coeff_zero_eq_eval_zero, hAdef]; simp [eval_comp]
  have hPK : Pk K ≠ 0 := hmon.ne_zero
  have hβK : (Pk K).eval β ≠ 0 := fun h => by
    have := hfar K β hPK h; rw [sub_self, map_zero] at this; exact absurd this (not_lt.2 zero_le)
  have htoppos : 0 < w ((Pk k).eval β) * (r ^ q) ^ k :=
    lt_of_lt_of_le (mul_pos ((Valuation.pos_iff w).2 hβK) (pow_pos (pow_pos hr _) _)) (htop.2.1 K le_rfl)
  have hn : Q.coeff (q * k) = (Pk k).eval β := by
    have := hcoef k 0 hq0; rw [add_zero] at this; rw [this, if_pos htop.1, hA0]
  have hpowr : ∀ k' i, r ^ (q * k' + i) = r ^ i * (r ^ q) ^ k' := fun k' i => by
    rw [← pow_mul, ← pow_add]; ring_nf
  have hval : ∀ idx, w (Q.coeff idx) * r ^ idx ≤ w (Q.coeff (q * k)) * r ^ (q * k) ∧
      (q * k < idx → w (Q.coeff idx) * r ^ idx < w (Q.coeff (q * k)) * r ^ (q * k)) := by
    intro idx
    have hdm : idx = q * (idx / q) + idx % q := (Nat.div_add_mod idx q).symm
    set k' := idx / q
    set i := idx % q
    have hi : i < q := Nat.mod_lt _ hq0
    rw [hn, show r ^ (q * k) = (r ^ q) ^ k from pow_mul r q k]
    rw [hdm, hcoef k' i hi, hpowr k' i]
    by_cases hk' : k' ≤ K
    · rw [if_pos hk']
      by_cases hP : Pk k' = 0
      · have : A k' = 0 := by simp [hAdef, hP]
        rw [this, coeff_zero, map_zero, zero_mul]
        exact ⟨zero_le, fun _ => htoppos⟩
      · obtain ⟨hd1, hd2⟩ := valuation_coeff_comp_mul_pow_le_eval_of_roots_far w (Pk k') hP β hr (hfar k' · hP ·)
        have hb1 : w ((A k').coeff i) * (r ^ i * (r ^ q) ^ k') ≤ w ((Pk k').eval β) * (r ^ q) ^ k' := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hd1 i) zero_le
        refine ⟨hb1.trans (htop.2.1 k' hk'), fun hlt => ?_⟩
        rcases Nat.lt_or_ge k k' with hkk | hkk
        · exact lt_of_le_of_lt hb1 (htop.2.2 k' hk' hkk)
        · have hkeq : k' = k := by
            by_contra hne
            have : k' < k := lt_of_le_of_ne hkk hne
            have : q * k' + i < q * k := by nlinarith
            omega
          have hipos : 0 < i := by
            by_contra h0; push Not at h0
            have : i = 0 := by omega
            rw [this, hkeq] at hlt; omega
          rw [hkeq] at hd2 ⊢
          rw [← mul_assoc]
          exact mul_lt_mul_of_pos_right (hd2 i hipos) (pow_pos (pow_pos hr _) _)
    · rw [if_neg hk', map_zero, zero_mul]; exact ⟨zero_le, fun _ => htoppos⟩
  have hQ0 : Q ≠ 0 := fun h0 => by
    have := htoppos; rw [← hn, h0, coeff_zero, map_zero, zero_mul] at this; exact lt_irrefl _ this
  have hcard := ((Desingularization.LogResolution.Henselization.HenselizationField.newtonPolygonRootCount w) Q r (q * k) hQ0 hr (fun i => (hval i).1)).1 (fun i hi => (hval i).2 hi)
  exact ⟨hcard, hQ0⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def RootsFarFromCenter : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ (k : ℕ) (ρ : Ω), Pk k ≠ 0 → (Pk k).eval ρ = 0 →
      w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) <
        w (ρ ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)

theorem dominantIndexMulLeRootCount_of_rootsFarFromCenter (hR : RootsFarFromCenter.{u} p) : DominantIndexMulLeRootCount.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL β k hβ hk
  classical
  have hExchangeStepData : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  obtain ⟨_, hjj, _, _, haL, _, _, _, _, hb0, hwb, _, _, ha', _⟩ := hExchangeStepData
  have hL0 := hL
  obtain ⟨_, _, _, _, _, _, hdeg, hKz, hmon, _, _⟩ := hL
  set q := p ^ rc.j with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  set a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j with ha'def
  set T1 := (σ.U - rc.c) / rc.b with hT1
  set r := w (T1 - β) with hrdef
  have hrq : r ^ q = w (T1 ^ q - a') := by
    rw [hrdef, ← map_pow, sub_pow_char_pow, hβ]
  have hUa : rc.b ^ q * (T1 ^ q - a') = σ.U ^ q - rc.a := by
    rw [hT1, ha'def, div_pow]; field_simp; rw [sub_pow_char_pow]; ring
  have hr : 0 < r := by
    rw [hrdef, Valuation.pos_iff]
    intro h0
    have hT : T1 ^ q - a' = 0 := by rw [sub_eq_zero.1 h0, hβ, sub_self]
    have hUq : σ.U ^ q - rc.a = 0 := by rw [← hUa, hT, mul_zero]
    apply σ.Utr
    refine ⟨X ^ q - C (⟨rc.a, haL⟩ : σ.l), X_pow_sub_C_ne_zero hq0 _, ?_⟩
    simp [hUq]
  have hwT : w T1 = 1 := by
    rw [hT1, map_div₀, ← hwb, div_self ((Valuation.ne_zero_iff w).2 hb0)]
  have ha'1 : w a' ≤ 1 := valuation_le_one_of_mem_ambientSubring rc.Sp ha'
  have hσ1 : r ^ q ≤ 1 := by
    rw [hrq]; exact (w.map_sub _ _).trans (max_le (by rw [map_pow, hwT, one_pow]) ha'1)
  have hr1 : r ≤ 1 := (pow_le_one_iff_of_nonneg zero_le hq0.ne').1 hσ1
  have hβ1 : w β ≤ 1 := by
    have : w β ^ q ≤ 1 := by rw [← map_pow, hβ]; exact ha'1
    exact (pow_le_one_iff_of_nonneg zero_le hq0.ne').1 this
  have hfar : ∀ k ρ, Pk k ≠ 0 → (Pk k).eval ρ = 0 → r < w (ρ - β) := fun k ρ hP hρ => by
    have h1 := hR Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL0 k ρ hP hρ
    have h2 : w (ρ - β) ^ q = w (ρ ^ q - a') := by rw [← map_pow, sub_pow_char_pow, hβ]
    rw [← hrq, ← h2] at h1
    exact lt_of_pow_lt_pow_left₀ q zero_le h1
  have htop : IsLargestDominantIndex w Pk K β (r ^ p ^ rc.j) k := by rw [← hq, hrq]; exact hk
  obtain ⟨hcard, hQ0⟩ := card_roots_comp_X_add_C_of_isLargestDominantIndex w Pk K rc.j a' β hβ hr hdeg hKz hmon hfar k htop
  set Q := (expansionPolynomial Pk K (p ^ rc.j) a').comp (X + C β) with hQ
  set S := Q.roots.filter (fun τ => w τ ≤ r) with hS
  refine ⟨S.toFinset.image (· + β), fun z => S.count (z - β), ?_, ?_⟩
  · intro z hz
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
    have hτS := Multiset.mem_toFinset.1 hτ
    have hτr : w τ ≤ r := (Multiset.mem_filter.1 hτS).2
    refine ⟨(w.map_add _ _).trans (max_le (hτr.trans hr1) hβ1), ?_, ?_⟩
    · rw [add_pow_char_pow, hβ, add_sub_cancel_right, map_pow, ← hrq]
      exact pow_le_pow_left₀ zero_le hτr _
    · show (X - C (τ + β)) ^ S.count (τ + β - β) ∣ _
      rw [add_sub_cancel_right]
      have hcnt : S.count τ ≤ rootMultiplicity τ Q := by
        rw [← count_roots]; exact Multiset.count_le_of_le _ (Multiset.filter_le _ _)
      have hdvdQ : (X - C τ) ^ S.count τ ∣ Q := (pow_dvd_pow _ hcnt).trans (pow_rootMultiplicity_dvd Q τ)
      obtain ⟨R, hR⟩ := hdvdQ
      have hback : Q.comp (X - C β) = expansionPolynomial Pk K (p ^ rc.j) a' := by
        rw [hQ, comp_assoc]; simp
      refine ⟨R.comp (X - C β), ?_⟩
      rw [← hback, hR, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
      congr 2
      rw [C_add]; ring
  · rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
    have : ∑ τ ∈ S.toFinset, S.count (τ + β - β) = Multiset.card S := by
      simp_rw [add_sub_cancel_right]; exact Multiset.toFinset_sum_count_eq S
    rw [this, hcard, ← hjj, mul_comm]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable {p : ℕ} [Fact p.Prime]

theorem rootsFarFromCenter : RootsFarFromCenter.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH ψ0 uu K Pk hL k ρ hPk hρ
  classical
  obtain ⟨hPrep, -, hCL, -⟩ := hH
  obtain ⟨_, hjj, haa, _, haL, _, hP, hcL, hbL, hb0, hwb, _⟩ := hCL.1.1
  obtain ⟨_, _, _, _, _, hPc, hdeg, _, _, _, _⟩ := hL
  subst hjj
  subst haa
  obtain ⟨_, _, _, hmin, hstab⟩ := hPrep
  set q := p ^ rc.j with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  set E := closureSubfield w (σ.l : Set Ω) with hE
  have hdE : infDist w σ.U (E : Set Ω) = infDist w σ.U σ.l := infDist_closureSubfield w σ.l σ.U
  set ρ₁ := infDist w σ.U σ.l with hρ₁def
  have hρ₁ : 0 < ρ₁ := by
    by_contra h0
    have : ρ₁ = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [this, zero_pow hq0.ne'] at hP
    exact absurd hP (not_lt.2 zero_le)
  obtain ⟨s₀, hs₀, hst⟩ := hstab
  have hminE : ∀ i < rc.j, ∀ a0 ∈ E, infDist w σ.U (E : Set Ω) ^ p ^ i ≤ w (σ.U ^ p ^ i - a0) := by
    intro i hi a0 ha0
    rw [hdE]
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [pow_zero, pow_one] at hlt
      have := infDist_le_valuation_sub (w := w) σ.U (E : Set Ω) ha0
      rw [hdE] at this
      exact absurd hlt (not_lt.2 this)
    · obtain ⟨g, hg, hgl⟩ := exists_mem_sub_lt_of_mem_closureSubfield w σ.l ha0 (ρ₁ ^ p ^ i) (pow_pos hρ₁ _)
      have h1 : w (σ.U ^ p ^ i - g) < ρ₁ ^ p ^ i := by
        have e : σ.U ^ p ^ i - g = (σ.U ^ p ^ i - a0) + (a0 - g) := by ring
        rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt hlt hgl)
      exact absurd h1 (not_lt.2 (hmin i hi hpos g hg))
  have hcE : rc.c ∈ E := mem_closureSubfield_of_mem hcL
  have hbE : rc.b ∈ E := mem_closureSubfield_of_mem hbL
  have hlift : Pk k ∈ Polynomial.lifts E.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, mem_closureSubfield_of_mem_adicCompletion rc.Sp (hPc k i)⟩, rfl⟩
  obtain ⟨PE, hPE⟩ := Polynomial.mem_lifts _ |>.1 hlift
  set Lin : Polynomial Ω := C rc.b⁻¹ * (X - C rc.c) with hLin
  have hLdeg : Lin.natDegree = 1 := by
    rw [hLin, natDegree_C_mul (inv_ne_zero hb0), natDegree_X_sub_C]
  set Pt := (Pk k).comp Lin with hPt
  have hPtmap : Pt = (PE.comp (C (⟨rc.b, hbE⟩ : E)⁻¹ * (X - C ⟨rc.c, hcE⟩))).map E.subtype := by
    rw [Polynomial.map_comp, hPE, hPt, hLin]
    simp
  have hPt0 : Pt ≠ 0 := by
    intro h0
    rw [hPt, comp_eq_zero_iff] at h0
    rcases h0 with h | ⟨_, h⟩
    · exact hPk h
    · have := congrArg natDegree h
      rw [hLdeg, natDegree_C] at this
      exact one_ne_zero this
  have hPtdeg : Pt.natDegree < q := by
    rw [hPt, natDegree_comp, hLdeg, mul_one]; exact hdeg k
  have hPtc : ∀ i, Pt.coeff i ∈ E := fun i => by
    rw [hPtmap, coeff_map]; exact (PE.comp _).coeff i |>.2
  have hroot : Pt.eval (rc.c + rc.b * ρ) = 0 := by
    rw [hPt, eval_comp, hLin]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul, hρ]
  have hA2 := noRootInOpenDiscOfMinimalFrobenius p Ω w hΩ E σ.U s₀ rc.j (by rw [hdE]; exact hρ₁) (by rw [hdE]; exact hs₀)
    (by rw [hdE]; exact fun s h1 h2 => hst s h1 h2) ⟨rc.a, mem_closureSubfield_of_mem haL, by rw [hdE]; exact hP⟩ hminE
    Pt hPt0 hPtdeg hPtc _ hroot
  rw [hdE] at hA2
  set T1 := (σ.U - rc.c) / rc.b with hT1
  set a' := (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j with ha'
  have hUa : rc.b ^ q * (T1 ^ q - a') = σ.U ^ q - rc.a := by
    rw [hT1, ha', div_pow]; field_simp; rw [sub_pow_char_pow]; ring
  have hdist : σ.U - (rc.c + rc.b * ρ) = rc.b * (T1 - ρ) := by
    rw [hT1]; field_simp; ring
  rw [hdist, map_mul] at hA2
  have hwb0 : 0 < w rc.b ^ q := pow_pos ((Valuation.pos_iff w).2 hb0) _
  have h1 : w rc.b ^ q * w (T1 ^ q - a') < w rc.b ^ q * w (T1 - ρ) ^ q := by
    rw [← map_pow, ← map_mul, hUa]
    calc w (σ.U ^ q - rc.a) < ρ₁ ^ q := hP
      _ ≤ (w rc.b * w (T1 - ρ)) ^ q := pow_le_pow_left₀ zero_le hA2 _
      _ = _ := by rw [mul_pow, map_pow]
  have h2 : w (T1 ^ q - a') < w ((ρ - T1) ^ q) := by
    rw [map_pow, Valuation.map_sub_swap w ρ T1]
    exact lt_of_mul_lt_mul_left h1 zero_le
  have e : ρ ^ q - a' = (ρ - T1) ^ q + (T1 ^ q - a') := by rw [sub_pow_char_pow]; ring
  show w (T1 ^ q - a') < w (ρ ^ q - a')
  rw [e, Valuation.map_add_eq_of_lt_left w h2]
  exact h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isStrassmannIndex_of_isLastDominantIndex {Ψ : ℕ → Ω} {r γ : ℝ≥0} {n : ℕ} (h : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w r (PowerSeries.mk Ψ) n γ)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ j, J ≤ j → w (Ψ j) * r ^ j < ε) : IsStrassmannIndex w Ψ r n := by
  have hγ : 0 < γ := Desingularization.LogResolution.GoodCharts.LastDominantIndex.pos_of_isLastDominantIndex h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [PowerSeries.coeff_mk] at h1 h2 h3
  refine ⟨fun h0 => ?_, fun j => h1 ▸ h2 j, fun j hj => h1 ▸ h3 j hj, ht⟩
  rw [h0, map_zero, zero_mul] at h1
  exact hγ.ne' h1.symm

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

variable {p : ℕ} [Fact p.Prime]

theorem dominantIndexMulLePotential : DominantIndexMulLePotential.{u} p := dominantIndexMulLePotential_of_rootCount_of_zeroOrder (dominantIndexMulLeRootCount_of_rootsFarFromCenter rootsFarFromCenter) zeroOrderOfRootMultiplicity

theorem reexpansionPotentialMulPowLe_of_reexpansionIndexEq (hN : ReexpansionIndexEqDominantIndex.{u} p) : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions.ReexpansionPotentialMulPowLe.{u} p :=
  reexpansionPotentialMulPowLe_of_dominantIndexMulLePotential dominantIndexMulLePotential hN

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex

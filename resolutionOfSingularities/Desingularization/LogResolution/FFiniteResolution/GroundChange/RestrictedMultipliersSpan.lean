import Desingularization.LogResolution.FFiniteResolution.GroundChange.IdempotentPIndepValues
import Desingularization.LogResolution.PurelyInseparableApproximation.SeriesEvaluation
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative
open MvPowerSeries
open scoped Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma bddAbove_norm_coeff_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    BddAbove (Set.range fun I => ‖coeff I f‖) := by
  obtain ⟨A, -, hA⟩ := exists_pos_norm_le_of_tendsToZeroCofinite (P := E) (t := fun I => coeff I f) hf
  exact ⟨A, by rintro _ ⟨I, rfl⟩; exact hA I⟩

lemma norm_coeff_le_supNorm {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (I : σ →₀ ℕ) : ‖coeff I f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  le_ciSup (bddAbove_norm_coeff_of_isRestricted hf) I

lemma supNorm_nonneg (f : MvPowerSeries σ E) : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma supNorm_le_of_forall_norm_coeff_le {f : MvPowerSeries σ E} {c : ℝ} (h : ∀ I, ‖coeff I f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ c :=
  ciSup_le h

lemma eq_zero_of_supNorm_eq_zero {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f = 0) : f = 0 := by
  ext I
  have := norm_coeff_le_supNorm hf I
  rw [h] at this
  simpa using norm_le_zero_iff.1 this

lemma supNorm_add_le {f g : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f + g) ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm f) (Desingularization.NonarchimedeanAnalysis.supNorm g) :=
  supNorm_le_of_forall_norm_coeff_le fun I => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_coeff_le_supNorm hf I) (norm_coeff_le_supNorm hg I))

lemma supNorm_neg (f : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm (-f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp

lemma supNorm_sub_le {f g : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f - g) ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm f) (Desingularization.NonarchimedeanAnalysis.supNorm g) := by
  rw [sub_eq_add_neg]
  have := supNorm_add_le hf (isRestricted_neg hg)
  rwa [supNorm_neg] at this

lemma supNorm_mul_le {f g : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f * g) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * Desingularization.NonarchimedeanAnalysis.supNorm g := by
  classical
  exact supNorm_le_of_forall_norm_coeff_le fun I => by
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun p _ => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_coeff_le_supNorm hf _) (norm_coeff_le_supNorm hg _) (norm_nonneg _) (supNorm_nonneg f)

lemma isRestricted_one : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries σ E) := by
  have := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) (1 : E); rwa [map_one] at this

lemma isRestricted_pow {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isRestricted_one
  | succ n ih => rw [pow_succ]; exact isRestricted_mul ih hf

lemma supNorm_pow_succ_le {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hf1 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ (n + 1)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ (Desingularization.NonarchimedeanAnalysis.supNorm f)]
    exact (supNorm_mul_le (isRestricted_pow hf _) hf).trans
      (mul_le_mul_of_nonneg_right ih (supNorm_nonneg f))

lemma tendsToZeroCofinite_of_norm_le_geometric {ι : Type*} {t : ℕ → E} {K : ℝ} (hK0 : 0 ≤ K) (h : ∀ n, ‖t n‖ ≤ K * (1 / 2) ^ n) : TendsToZeroCofinite t := by
  intro δ hδ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, K * (1 / 2) ^ N < δ := by
    rcases le_or_gt K 0 with hK | hK
    · exact ⟨0, by nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) 0]⟩
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK) (by norm_num : (1:ℝ) / 2 < 1)
      exact ⟨N, by rwa [lt_div_iff₀ hK, mul_comm] at hN⟩
  refine (Finset.range N).finite_toSet.subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  push Not at hc
  have : K * (1 / 2) ^ n ≤ K * (1 / 2) ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc) hK0
  linarith [h n]

end

section
variable {r : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

def MemSpanRestrictedMultipliers {n : ℕ} (g : Fin n → MvPowerSeries (Fin r) E) (G : MvPowerSeries (Fin r) E) : Prop :=
  ∃ q : Fin n → MvPowerSeries (Fin r) E, (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧ G = ∑ i, q i * g i

variable {n : ℕ} {g : Fin n → MvPowerSeries (Fin r) E}

lemma memSpanRestrictedMultipliers_zero : MemSpanRestrictedMultipliers g 0 := ⟨fun _ => 0, fun _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, by simp⟩

lemma memSpanRestrictedMultipliers_add {A B : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) (hB : MemSpanRestrictedMultipliers g B) : MemSpanRestrictedMultipliers g (A + B) := by
  obtain ⟨q, hq, rfl⟩ := hA
  obtain ⟨q', hq', rfl⟩ := hB
  exact ⟨q + q', fun i => isRestricted_add (hq i) (hq' i), by simp [add_mul, Finset.sum_add_distrib]⟩

lemma memSpanRestrictedMultipliers_mul {A : MvPowerSeries (Fin r) E} (c : MvPowerSeries (Fin r) E) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hA : MemSpanRestrictedMultipliers g A) :
    MemSpanRestrictedMultipliers g (c * A) := by
  obtain ⟨q, hq, rfl⟩ := hA
  exact ⟨fun i => c * q i, fun i => isRestricted_mul hc (hq i), by simp [Finset.mul_sum, mul_assoc]⟩

lemma memSpanRestrictedMultipliers_neg {A : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) : MemSpanRestrictedMultipliers g (-A) := by
  have := memSpanRestrictedMultipliers_mul (-1) (isRestricted_neg isRestricted_one) hA
  rwa [neg_one_mul] at this

lemma memSpanRestrictedMultipliers_sub {A B : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) (hB : MemSpanRestrictedMultipliers g B) : MemSpanRestrictedMultipliers g (A - B) := by
  rw [sub_eq_add_neg]; exact memSpanRestrictedMultipliers_add hA (memSpanRestrictedMultipliers_neg hB)

lemma memSpanRestrictedMultipliers_sum {ι : Type*} (s : Finset ι) (A : ι → MvPowerSeries (Fin r) E) (h : ∀ i ∈ s, MemSpanRestrictedMultipliers g (A i)) :
    MemSpanRestrictedMultipliers g (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memSpanRestrictedMultipliers_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memSpanRestrictedMultipliers_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma memSpanRestrictedMultipliers_generator (i : Fin n) : MemSpanRestrictedMultipliers g (g i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · simp only [hj, if_true]; exact isRestricted_one
    · simp only [hj, if_false]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero
  · simp

lemma isRestricted_of_memSpanRestrictedMultipliers (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (g i)) {A : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) : Desingularization.NonarchimedeanAnalysis.IsRestricted A := by
  obtain ⟨q, hq, rfl⟩ := hA
  exact isRestricted_sum (σ := Fin r) Finset.univ _ fun i _ => isRestricted_mul (hq i) (hg i)

theorem memSpanRestrictedMultipliers_of_forall_supNorm_sub_le [CompleteSpace E] (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (g i)) {G : MvPowerSeries (Fin r) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (happ : ∀ δ : ℝ, 0 < δ → ∃ A, MemSpanRestrictedMultipliers g A ∧ Desingularization.NonarchimedeanAnalysis.supNorm (G - A) ≤ δ) : MemSpanRestrictedMultipliers g G := by
  classical
  set M : Set (Fin 1 → MvPowerSeries (Fin r) E) := {x | MemSpanRestrictedMultipliers g (x 0)} with hMdef
  obtain ⟨t, g', hg'M, hrep⟩ := tateSubmoduleNormedGenerators E r 1 M
    (fun x hx i => by rw [Subsingleton.elim i 0]; exact isRestricted_of_memSpanRestrictedMultipliers hg hx)
    (by show MemSpanRestrictedMultipliers g 0; exact memSpanRestrictedMultipliers_zero)
    (fun x hx y hy => by show MemSpanRestrictedMultipliers g (x 0 + y 0); exact memSpanRestrictedMultipliers_add hx hy)
    (fun c hc x hx => by show MemSpanRestrictedMultipliers g (c * x 0); exact memSpanRestrictedMultipliers_mul c hc hx)
  choose A hA hAle using fun k : ℕ => happ ((1 / 2) ^ k) (by positivity)
  have hAr : ∀ k, Desingularization.NonarchimedeanAnalysis.IsRestricted (A k) := fun k => isRestricted_of_memSpanRestrictedMultipliers hg (hA k)
  set D : ℕ → MvPowerSeries (Fin r) E := fun k => A (k + 1) - A k with hD
  have hDg : ∀ k, MemSpanRestrictedMultipliers g (D k) := fun k => memSpanRestrictedMultipliers_sub (hA _) (hA _)
  have hDle : ∀ k, Desingularization.NonarchimedeanAnalysis.supNorm (D k) ≤ (1 / 2) ^ k := by
    intro k
    have : D k = (G - A k) - (G - A (k + 1)) := by simp [hD]
    rw [this]
    refine (supNorm_sub_le (isRestricted_sub hG (hAr k)) (isRestricted_sub hG (hAr (k + 1)))).trans (max_le (hAle k) ?_)
    exact (hAle (k + 1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hrepD := fun k => hrep (fun _ => D k) (hDg k)
  choose c hc hceq hcle using hrepD
  set h : Fin t → MvPowerSeries (Fin r) E := fun l => g' l 0 with hh
  have hhr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (h l) := fun l => isRestricted_of_memSpanRestrictedMultipliers hg (hg'M l)
  set c' : ℕ → Fin t → MvPowerSeries (Fin r) E := fun k l => if Desingularization.NonarchimedeanAnalysis.supNorm (h l) = 0 then 0 else c k l with hc'
  have hc'r : ∀ k l, Desingularization.NonarchimedeanAnalysis.IsRestricted (c' k l) := fun k l => by
    simp only [hc']; split_ifs
    · exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero
    · exact hc k l
  have hDeq : ∀ k, D k = ∑ l, c' k l * h l := by
    intro k
    have := congrFun (hceq k) 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hc', hh]
    split_ifs with h0
    · have h00 : g' l 0 = 0 := eq_zero_of_supNorm_eq_zero (hhr l) h0
      rw [h00, mul_zero, mul_zero]
    · rfl
  set K : Fin t → ℝ := fun l => if Desingularization.NonarchimedeanAnalysis.supNorm (h l) = 0 then 0 else (Desingularization.NonarchimedeanAnalysis.supNorm (h l))⁻¹ with hK
  have hK0 : ∀ l, 0 ≤ K l := fun l => by
    simp only [hK]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (supNorm_nonneg _)
  have hc'le : ∀ k l, Desingularization.NonarchimedeanAnalysis.supNorm (c' k l) ≤ K l * (1 / 2) ^ k := by
    intro k l
    simp only [hc', hK]
    split_ifs with h0
    · rw [zero_mul]; exact le_of_eq (by unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp)
    · have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm (h l) := lt_of_le_of_ne (supNorm_nonneg _) (Ne.symm h0)
      have h1 := hcle k l 0
      rw [ciSup_const] at h1
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact h1.trans (hDle k)
  have hnull : ∀ l J, TendsToZeroCofinite fun k => coeff J (c' k l) := fun l J =>
    tendsToZeroCofinite_of_norm_le_geometric (ι := ℕ) (hK0 l) fun k => (norm_coeff_le_supNorm (hc'r k l) J).trans (hc'le k l)
  set Cl : Fin t → MvPowerSeries (Fin r) E := fun l => fun J => ∑' k, coeff J (c' k l) with hCl
  have hCcoeff : ∀ l J, coeff J (Cl l) = ∑' k, coeff J (c' k l) := fun l J => rfl
  have hClr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (Cl l) := by
    intro l δ hδ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, K l * (1 / 2) ^ N < δ := by
      rcases le_or_gt (K l) 0 with hK0 | hK0
      · exact ⟨0, by nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) 0]⟩
      · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK0) (by norm_num : (1:ℝ) / 2 < 1)
        exact ⟨N, by rwa [lt_div_iff₀ hK0, mul_comm] at hN⟩
    refine (Set.Finite.biUnion (Finset.range N).finite_toSet fun k _ => hc'r k l δ hδ).subset fun J hJ => ?_
    simp only [Set.mem_ofPred_eq] at hJ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio, exists_prop]
    by_contra hno
    push Not at hno
    have hall : ∀ k, ‖coeff J (c' k l)‖ ≤ max (K l * (1 / 2) ^ N)
        ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k => ‖coeff J (c' k l)‖) := by
      intro k
      by_cases hk : k < N
      · exact le_max_of_le_right (Finset.le_sup' (fun k => ‖coeff J (c' k l)‖) (by simp; omega))
      · push Not at hk
        refine le_max_of_le_left ((norm_coeff_le_supNorm (hc'r k l) J).trans ((hc'le k l).trans ?_))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (hK0 l)
    have hlt : max (K l * (1 / 2) ^ N) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k => ‖coeff J (c' k l)‖) < δ := by
      refine max_lt hN ?_
      obtain ⟨k0, hk0, hk0eq⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (N + 1)).Nonempty)
        fun k => ‖coeff J (c' k l)‖
      rw [hk0eq]
      by_cases hk : k0 < N
      · exact hno k0 hk
      · push Not at hk
        refine lt_of_le_of_lt ((norm_coeff_le_supNorm (hc'r k0 l) J).trans ((hc'le k0 l).trans ?_)) hN
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (hK0 l)
    have := Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan.norm_tsum_le_of_norm_le (le_trans (norm_nonneg _) (hall 0)) hall
    rw [← hCcoeff] at this
    linarith
  have hid : G = A 0 + ∑ l, Cl l * h l := by
    ext J
    have hsumm : ∀ l (p : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)), Summable fun k => coeff p.1 (c' k l) * coeff p.2 (h l) :=
      fun l p => (summable_of_tendsToZeroCofinite (hnull l p.1)).mul_right _
    have h1 : coeff J (∑ l, Cl l * h l) = ∑' k, coeff J (D k) := by
      simp only [map_sum, coeff_mul, hCcoeff]
      simp_rw [← tsum_mul_right]
      rw [Finset.sum_congr rfl (fun l _ => (Summable.tsum_finsetSum (fun p _ => hsumm l p)).symm)]
      rw [← Summable.tsum_finsetSum (fun l _ => summable_sum fun p _ => hsumm l p)]
      refine tsum_congr fun k => ?_
      rw [hDeq k, map_sum]
      simp only [coeff_mul]
    have hDs : Summable fun k => coeff J (D k) :=
      summable_of_tendsToZeroCofinite (tendsToZeroCofinite_of_norm_le_geometric (ι := ℕ) (K := 1) zero_le_one fun k =>
        (norm_coeff_le_supNorm (isRestricted_sub (hAr (k+1)) (hAr k)) J).trans (by rw [one_mul]; exact hDle k))
    have hpart : ∀ N, ∑ k ∈ Finset.range N, coeff J (D k) = coeff J (A N) - coeff J (A 0) := by
      intro N
      simp only [hD, map_sub]
      exact Finset.sum_range_sub (fun k => coeff J (A k)) N
    have hlim : Filter.Tendsto (fun N => coeff J (A N) - coeff J (A 0)) Filter.atTop
        (𝓝 (coeff J G - coeff J (A 0))) := by
      refine Filter.Tendsto.sub_const ?_ _
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
      rw [← norm_neg, neg_sub, ← map_sub]
      exact (norm_coeff_le_supNorm (isRestricted_sub hG (hAr N)) J).trans (hAle N)
    have htend := hDs.hasSum.tendsto_sum_nat
    simp only [hpart] at htend
    have := tendsto_nhds_unique htend hlim
    rw [map_add, h1, this]
    ring
  rw [hid]
  refine memSpanRestrictedMultipliers_add (hA 0) (memSpanRestrictedMultipliers_sum _ _ fun l _ => memSpanRestrictedMultipliers_mul _ (hClr l) (hg'M l))

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ResidueEmbeddingSphericalCompleteness
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] {d : ℕ} (σ : E →+* E) (b : Fin d → E)

def IsInValuationSubring (x : E) : Prop := ∃ c : Fin d → E, x = ∑ i, σ (c i) * b i

lemma zero_mem_subspace : IsInValuationSubring σ b 0 := ⟨0, by simp⟩

lemma add_mem_subspace {x y : E} (hx : IsInValuationSubring σ b x) (hy : IsInValuationSubring σ b y) : IsInValuationSubring σ b (x + y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩

lemma smul_mem_subspace (y : E) {x : E} (hx : IsInValuationSubring σ b x) : IsInValuationSubring σ b (σ y * x) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => y * c i, by simp [Finset.mul_sum, mul_assoc]⟩

lemma sum_mem_subspace {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IsInValuationSubring σ b (f i)) :
    IsInValuationSubring σ b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_subspace σ b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_subspace σ b (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma mul_mem_subspace (hbb : ∀ i l, IsInValuationSubring σ b (b i * b l)) {x y : E} (hx : IsInValuationSubring σ b x) (hy : IsInValuationSubring σ b y) :
    IsInValuationSubring σ b (x * y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem_subspace σ b _ _ fun i _ => sum_mem_subspace σ b _ _ fun l _ => ?_
  have e : σ (c i) * b i * (σ (c' l) * b l) = σ (c i * c' l) * (b i * b l) := by
    rw [map_mul]; ring
  rw [e]
  exact smul_mem_subspace σ b _ (hbb i l)

lemma mem_span_iff (x : E) : x ∈ Submodule.span σ.fieldRange (Set.range b) ↔ IsInValuationSubring σ b x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    choose y hy using fun i => (RingHom.mem_fieldRange).1 (c i).2
    refine ⟨y, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [Algebra.smul_def, hy]; rfl
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => ⟨σ (c i), RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩,
      Finset.sum_congr rfl fun i _ => ?_⟩
    rw [Algebra.smul_def]; rfl

lemma inv_mem_subspace (h1 : IsInValuationSubring σ b 1) (hbb : ∀ i l, IsInValuationSubring σ b (b i * b l)) {x : E} (hx : IsInValuationSubring σ b x) :
    IsInValuationSubring σ b x⁻¹ := by
  let A : Subalgebra σ.fieldRange E :=
    { carrier := {x | IsInValuationSubring σ b x}
      mul_mem' := fun ha hb' => mul_mem_subspace σ b hbb ha hb'
      add_mem' := fun ha hb' => add_mem_subspace σ b ha hb'
      algebraMap_mem' := fun r => by
        obtain ⟨y, hy⟩ := (RingHom.mem_fieldRange).1 r.2
        have h := smul_mem_subspace σ b y h1
        rw [mul_one, hy] at h
        exact h }
  have hA : Subalgebra.toSubmodule A = Submodule.span σ.fieldRange (Set.range b) := by
    ext z; rw [mem_span_iff]; rfl
  have hFG : (Subalgebra.toSubmodule A).FG := by
    rw [hA]; exact Submodule.fg_span (Set.finite_range b)
  have hint : _root_.IsIntegral σ.fieldRange x := IsIntegral.of_mem_of_fg A hFG x hx
  exact Subalgebra.inv_mem_of_algebraic A (x := ⟨x, hx⟩) hint.isAlgebraic

lemma isClosed_subspace [CompleteSpace E] (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (horth : ∀ (c : Fin d → E) i, ‖c i‖ ≤ ‖∑ l, σ (c l) * b l‖) (x : E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, IsInValuationSubring σ b y ∧ ‖x - y‖ < ε) : IsInValuationSubring σ b x := by
  choose y hy using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose c hc using fun n => (hy n).1
  have hyx : ∀ n, ‖y n - x‖ < 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_sub_rev]; exact (hy n).2
  have hcau : ∀ i, CauchySeq fun n => c n i := by
    intro i
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have e1 : y n - y N = ∑ l, σ ((fun l => c n l - c N l) l) * b l := by
      rw [hc n, hc N, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, sub_mul]
    have h2 := horth (fun l => c n l - c N l) i
    rw [← e1] at h2
    have h3 : ‖y n - y N‖ ≤ ‖y n - x‖ + ‖x - y N‖ := by
      have := norm_sub_le (y n - x) (y N - x)
      simpa [norm_sub_rev x (y N)] using this
    have h4 : ‖x - y N‖ < 1 / ((N : ℝ) + 1) := (hy N).2
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    have h6 : 2 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    calc ‖c n i - c N i‖ ≤ ‖y n - y N‖ := h2
      _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by linarith [hyx n]
      _ = 2 / ((N : ℝ) + 1) := by ring
      _ < ε := h6
  choose z hz using fun i => cauchySeq_tendsto_of_complete (hcau i)
  have hσc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).continuous
  have t1 : Filter.Tendsto y Filter.atTop (nhds (∑ i, σ (z i) * b i)) := by
    have ht : Filter.Tendsto (fun n => ∑ i, σ (c n i) * b i) Filter.atTop
        (nhds (∑ i, σ (z i) * b i)) :=
      tendsto_finsetSum _ fun i _ => ((hσc.tendsto _).comp (hz i)).mul_const _
    exact ht.congr fun n => (hc n).symm
  have t2 : Filter.Tendsto y Filter.atTop (nhds x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hyx n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨z, tendsto_nhds_unique t2 t1⟩

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion

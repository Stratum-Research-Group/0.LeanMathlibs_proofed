import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IsometricAutomorphisms
import Desingularization.CompleteValuedFields.EvalTsum
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
theorem summable_of_tendsto_zero [CompleteSpace Ω] {u : ℕ → Ω} (h : Tendsto u atTop (𝓝 0)) : Summable u := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop]

theorem norm_tsum_lt_of_tendsto_zero {u : ℕ → Ω} {r : ℝ} (hr : 0 < r) (h : Tendsto u atTop (𝓝 0)) (hu : ∀ e, ‖u e‖ < r) :
    ‖∑' e, u e‖ < r := by
  have h2 : ∀ᶠ e in atTop, ‖u e‖ < r / 2 := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually (gt_mem_nhds (half_pos hr))
    exact this
  obtain ⟨E, hE⟩ := eventually_atTop.1 h2
  set M : ℝ≥0 := (Finset.range E).sup (fun e => ‖u e‖₊) with hM
  have hMr : (M : ℝ) < r := by
    have hr' : (⊥ : ℝ≥0) < ⟨r, hr.le⟩ := by
      change (0 : ℝ≥0) < ⟨r, hr.le⟩; exact_mod_cast hr
    have : M < ⟨r, hr.le⟩ := (Finset.sup_lt_iff hr').2 fun e _ => by
      change (‖u e‖₊ : ℝ) < r; exact hu e
    exact_mod_cast this
  have hb : ∀ e, ‖u e‖ ≤ max (M : ℝ) (r / 2) := by
    intro e
    by_cases he : e < E
    · refine le_max_of_le_left ?_
      have : ‖u e‖₊ ≤ M := Finset.le_sup (f := fun e => ‖u e‖₊) (Finset.mem_range.2 he)
      exact_mod_cast this
    · exact le_max_of_le_right (hE e (not_lt.1 he)).le
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (le_max_of_le_right (by positivity)) hb) ?_
  exact max_lt hMr (half_lt_self hr)

theorem norm_tsum_le_of_forall_norm_le {u : ℕ → Ω} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ e, ‖u e‖ ≤ r) : ‖∑' e, u e‖ ≤ r :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hr hu
end

variable {L : IntermediateField k Ω}

noncomputable def seriesTerm (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) (e : ℕ) : Ω :=
  P (PowerSeries.coeff e (A.τ f)) * x ^ e

noncomputable def series (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) : Ω := ∑' e, seriesTerm A P x f e

def TermsTendstoZero (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) : Prop := Tendsto (seriesTerm A P x f) atTop (𝓝 0)

variable (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω)

theorem seriesTerm_add (f g : L) (e : ℕ) : seriesTerm A P x (f + g) e = seriesTerm A P x f e + seriesTerm A P x g e := by
  simp only [seriesTerm, map_add, add_mul]

theorem seriesTerm_mul (f g : L) (n : ℕ) :
    seriesTerm A P x (f * g) n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, seriesTerm A P x f kl.1 * seriesTerm A P x g kl.2 := by
  simp only [seriesTerm, map_mul, PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; ring

theorem seriesTerm_algebraMap (c : k) (e : ℕ) :
    seriesTerm A P x (algebraMap k L c) e = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [seriesTerm, AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

variable [CompleteSpace Ω]

theorem series_add {f g : L} (hf : TermsTendstoZero A P x f) (hg : TermsTendstoZero A P x g) : series A P x (f + g) = series A P x f + series A P x g := by
  simp only [series, seriesTerm_add]
  exact (summable_of_tendsto_zero hf).tsum_add (summable_of_tendsto_zero hg)

theorem termsTendstoZero_mul {f g : L} (hf : TermsTendstoZero A P x f) (hg : TermsTendstoZero A P x g) : TermsTendstoZero A P x (f * g) ∧
    series A P x (f * g) = series A P x f * series A P x g := by
  have sf := summable_of_tendsto_zero hf
  have sg := summable_of_tendsto_zero hg
  have sfg := sf.mul_of_nonarchimedean sg
  have sa := summable_sum_mul_antidiagonal_of_summable_mul sfg
  have e1 : seriesTerm A P x (f * g) = fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, seriesTerm A P x f kl.1 * seriesTerm A P x g kl.2 :=
    funext (seriesTerm_mul A P x f g)
  refine ⟨?_, ?_⟩
  · unfold TermsTendstoZero; rw [e1]; exact sa.tendsto_atTop_zero
  · unfold series; rw [e1]; exact (sf.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg sfg).symm

theorem termsTendstoZero_algebraMap (c : k) : TermsTendstoZero A P x (algebraMap k L c) ∧ series A P x (algebraMap k L c) = algebraMap k Ω c := by
  have e1 : seriesTerm A P x (algebraMap k L c) = fun e => if e = 0 then algebraMap k Ω c else 0 :=
    funext (seriesTerm_algebraMap A P x c)
  refine ⟨?_, ?_⟩
  · unfold TermsTendstoZero; rw [e1]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun e he => ?_
    rw [if_neg (by omega)]
  · unfold series; rw [e1, tsum_ite_eq]

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

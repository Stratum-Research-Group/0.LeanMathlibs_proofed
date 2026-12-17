import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.OrthogonalDecomposition
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [CharP C p]
  (f : C →+* M) {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → C)

theorem span_eq_top (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthogonalBasis p z) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) (x : M) :
    ∃ a : (σ → Fin p) → M, x = ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p := by
  have : CharP M p := charP_of_injective_ringHom f.injective p
  have hfz : ∀ m, ‖f (z m)‖ ≤ 1 := fun m => by rw [hf]; exact norm_expansion_le hp.out.pos hz m
  let Φ : ((σ → Fin p) → M) → M := fun a => ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p
  have hsub : ∀ a a', Φ a - Φ a' = Φ (fun I => a I - a' I) := fun a a' => by
    have e := sum_monomial_sub (p := p) (k := 1) (fun m => f (z m)) a a'
    simp only [pow_one, monomial] at e
    exact e.symm
  have hadd : ∀ a a', Φ (fun I => a I + a' I) = Φ a + Φ a' := fun a a' => by
    have e := sum_monomial_add (p := p) (k := 1) (fun m => f (z m)) a a'
    simp only [pow_one, monomial] at e
    exact e
  let r : ((σ → Fin p) → M) → ℝ := fun a => ‖x - Φ a‖
  have hr0 : ∀ a, 0 ≤ r a := fun a => norm_nonneg _
  have hpair : ∀ a a' I, ‖a I - a' I‖ ^ p ≤ max (r a) (r a') := by
    intro a a' I
    have h1 := orthogonal_decomposition f z hf hz himm (fun I => a I - a' I) I
    refine h1.trans ?_
    change ‖Φ (fun I => a I - a' I)‖ ≤ _
    rw [← hsub]
    have : Φ a - Φ a' = (x - Φ a') - (x - Φ a) := by ring
    rw [this]
    exact (norm_sub_le_max_norm _ _).trans (le_of_eq (max_comm _ _))
  have hy : ∀ I, ∃ y : M, ∀ a, ‖y - a I‖ ^ p ≤ r a := by
    intro I
    obtain ⟨y, hy⟩ := hsph (Set.range fun a => (a I, root p (r a)))
      ⟨_, fun _ => 0, rfl⟩ (by
        rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
        have hd := hpair a a' I
        rcases le_total (r a) (r a') with h | h
        · refine ⟨a I, Metric.mem_closedBall_self (root_nonneg (hr0 a)), ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, le_root_iff (hr0 a') (norm_nonneg _)]
          exact hd.trans (max_le h le_rfl)
        · refine ⟨a' I, ?_, Metric.mem_closedBall_self (root_nonneg (hr0 a'))⟩
          rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub,
            le_root_iff (hr0 a) (norm_nonneg _)]
          exact hd.trans (max_le le_rfl h))
    refine ⟨y, fun a => ?_⟩
    have := Set.mem_iInter₂.mp hy _ ⟨a, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, le_root_iff (hr0 a) (norm_nonneg _)] at this
    exact this
  choose y hy using hy
  have hbest : ∀ a, r y ≤ r a := by
    intro a
    have h1 : ‖Φ y - Φ a‖ ≤ r a := by
      rw [hsub]
      exact norm_sum_monomial_le (q := p) (z := fun m => f (z m)) hfz (fun I => y I - a I) (hr0 a)
        (fun I => hy I a)
    have : x - Φ y = (x - Φ a) - (Φ y - Φ a) := by ring
    change ‖x - Φ y‖ ≤ r a
    rw [this]
    exact (norm_sub_le_max_norm _ _).trans (max_le le_rfl h1)
  refine ⟨y, ?_⟩
  by_contra hne
  have hd : x - Φ y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨c, hc⟩ := himm _ hd
  obtain ⟨e, he⟩ := hz.1 c
  have hfc : f c = Φ (fun I => f (e I)) := by rw [he, map_sum_monomial]
  have h2 := hbest (fun I => y I + f (e I))
  change ‖x - Φ y‖ ≤ ‖x - Φ (fun I => y I + f (e I))‖ at h2
  rw [hadd, ← hfc, ← sub_sub] at h2
  linarith

theorem norm_eval_le (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthogonalBasis p z) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) : IsOrthogonalBasis p fun s => f (z s) :=
  ⟨span_eq_top f z hf hz hsph himm, fun a J => ⟨orthogonal_decomposition f z hf hz himm a J,
    fun m => by rw [hf]; exact norm_expansion_le hp.out.pos hz m⟩⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound

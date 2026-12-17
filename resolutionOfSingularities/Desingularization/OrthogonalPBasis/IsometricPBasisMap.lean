import Desingularization.OrthogonalPBasis.PthRootNorm
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [CharP C p]
  (f : C →+* M) {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → C)

theorem exists_eq_sum_mul_pow_of_isometry (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthonormalPBasis p z) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) (x : M) :
    ∃ a : (σ → Fin p) → M, x = ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p := by
  have : CharP M p := charP_of_injective_ringHom f.injective p
  have hfz : ∀ m, ‖f (z m)‖ ≤ 1 := fun m => by rw [hf]; exact norm_le_one_of_isOrthonormalPBasis hp.out.pos hz m
  let Φ : ((σ → Fin p) → M) → M := fun a => ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p
  have hsub : ∀ a a', Φ a - Φ a' = Φ (fun I => a I - a' I) := fun a a' => by
    have e := sum_basisMonomial_mul_sub_pow (p := p) (k := 1) (fun m => f (z m)) a a'
    simp only [pow_one, basisMonomial] at e
    exact e.symm
  have hadd : ∀ a a', Φ (fun I => a I + a' I) = Φ a + Φ a' := fun a a' => by
    have e := sum_basisMonomial_mul_add_pow (p := p) (k := 1) (fun m => f (z m)) a a'
    simp only [pow_one, basisMonomial] at e
    exact e
  let r : ((σ → Fin p) → M) → ℝ := fun a => ‖x - Φ a‖
  have hr0 : ∀ a, 0 ≤ r a := fun a => norm_nonneg _
  have hpair : ∀ a a' I, ‖a I - a' I‖ ^ p ≤ max (r a) (r a') := by
    intro a a' I
    have h1 := norm_pow_le_norm_sum_mul_pow f z hf hz himm (fun I => a I - a' I) I
    refine h1.trans ?_
    change ‖Φ (fun I => a I - a' I)‖ ≤ _
    rw [← hsub]
    have : Φ a - Φ a' = (x - Φ a') - (x - Φ a) := by ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (le_of_eq (max_comm _ _))
  have hy : ∀ I, ∃ y : M, ∀ a, ‖y - a I‖ ^ p ≤ r a := by
    intro I
    obtain ⟨y, hy⟩ := hsph (Set.range fun a => (a I, pthRoot p (r a)))
      ⟨_, fun _ => 0, rfl⟩ (by
        rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
        have hd := hpair a a' I
        rcases le_total (r a) (r a') with h | h
        · refine ⟨a I, Metric.mem_closedBall_self (pthRoot_nonneg (hr0 a)), ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, le_pthRoot_iff (hr0 a') (norm_nonneg _)]
          exact hd.trans (max_le h le_rfl)
        · refine ⟨a' I, ?_, Metric.mem_closedBall_self (pthRoot_nonneg (hr0 a'))⟩
          rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub,
            le_pthRoot_iff (hr0 a) (norm_nonneg _)]
          exact hd.trans (max_le le_rfl h))
    refine ⟨y, fun a => ?_⟩
    have := Set.mem_iInter₂.mp hy _ ⟨a, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, le_pthRoot_iff (hr0 a) (norm_nonneg _)] at this
    exact this
  choose y hy using hy
  have hbest : ∀ a, r y ≤ r a := by
    intro a
    have h1 : ‖Φ y - Φ a‖ ≤ r a := by
      rw [hsub]
      exact norm_sum_basisMonomial_mul_pow_le (q := p) (z := fun m => f (z m)) hfz (fun I => y I - a I) (hr0 a)
        (fun I => hy I a)
    have : x - Φ y = (x - Φ a) - (Φ y - Φ a) := by ring
    change ‖x - Φ y‖ ≤ r a
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le le_rfl h1)
  refine ⟨y, ?_⟩
  by_contra hne
  have hd : x - Φ y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨c, hc⟩ := himm _ hd
  obtain ⟨e, he⟩ := hz.1 c
  have hfc : f c = Φ (fun I => f (e I)) := by rw [he, map_sum_basisMonomial_mul_pow]
  have h2 := hbest (fun I => y I + f (e I))
  change ‖x - Φ y‖ ≤ ‖x - Φ (fun I => y I + f (e I))‖ at h2
  rw [hadd, ← hfc, ← sub_sub] at h2
  linarith

theorem isOrthonormalPBasis_map_of_isometry (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthonormalPBasis p z) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) : IsOrthonormalPBasis p fun s => f (z s) :=
  ⟨exists_eq_sum_mul_pow_of_isometry f z hf hz hsph himm, fun a J => ⟨norm_pow_le_norm_sum_mul_pow f z hf hz himm a J,
    fun m => by rw [hf]; exact norm_le_one_of_isOrthonormalPBasis hp.out.pos hz m⟩⟩

end

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

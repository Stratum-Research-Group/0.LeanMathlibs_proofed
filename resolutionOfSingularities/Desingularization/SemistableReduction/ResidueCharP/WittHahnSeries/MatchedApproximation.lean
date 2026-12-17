import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AdjoinMatchedPair

open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace MatchedPairs


variable {F N : Type*} [Field F] [NormedField N]
variable {v : Valuation F ℝ≥0} {M : F → N → Prop}

theorem mem_ball_add_iff (y a z : N) (r : ℝ≥0) : y ∈ Metric.ball (a + z) (r : ℝ) ↔ ‖y - a - z‖₊ < r := by
  rw [Metric.mem_ball, dist_eq_norm, ← coe_nnnorm, NNReal.coe_lt_coe, sub_add_eq_sub_sub]

theorem exists_matched_sub_forall (hsph : SphericallyCompleteOpen N) (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) (b : F)
    (hb : ∀ c, fstHom 𝒢 c ≠ b) : ∃ y : N, ∀ c : 𝒢, M (b - fstHom 𝒢 c) (y - sndHom 𝒢 c) := by
  choose z hz using fun c : 𝒢 => h.ex (b - fstHom 𝒢 c)
  have hne : ∀ c, b - fstHom 𝒢 c ≠ 0 := fun c => sub_ne_zero.2 (hb c).symm
  have hpos : ∀ c, 0 < v (b - fstHom 𝒢 c) := fun c => by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hne c
  have key : ∀ c d : 𝒢, v (b - fstHom 𝒢 c) ≤ v (b - fstHom 𝒢 d) →
      sndHom 𝒢 c + z c ∈ Metric.ball (sndHom 𝒢 d + z d) ((v (b - fstHom 𝒢 d) : ℝ≥0) : ℝ) := by
    intro c d hle
    rw [mem_ball_add_iff]
    have h1 : M (b - fstHom 𝒢 c) (sndHom 𝒢 c + z c - sndHom 𝒢 c) := by rw [add_sub_cancel_left]; exact hz c
    exact h.nnnorm_sub_lt_of_matched (matched_sub_of_valuation_le h 𝒢 hG b _ c d hle h1) (hz d) (hne d)
  obtain ⟨y, hy⟩ := hsph (Set.range fun c : 𝒢 => (sndHom 𝒢 c + z c, ((v (b - fstHom 𝒢 c) : ℝ≥0) : ℝ))) ⟨_, ⟨0, rfl⟩⟩
    (by rintro _ ⟨c, rfl⟩; exact_mod_cast hpos c)
    (by
      rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
      rcases le_total (v (b - fstHom 𝒢 c)) (v (b - fstHom 𝒢 d)) with hle | hle
      · exact ⟨_, key c c le_rfl, key c d hle⟩
      · exact ⟨_, key d c hle, key d d le_rfl⟩)
  refine ⟨y, fun c => ?_⟩
  have h1 : y ∈ Metric.ball (sndHom 𝒢 c + z c) ((v (b - fstHom 𝒢 c) : ℝ≥0) : ℝ) := by
    have := Set.mem_iInter₂.1 hy _ ⟨c, rfl⟩
    exact this
  rw [mem_ball_add_iff, ← h.norm _ _ (hz c)] at h1
  exact h.of_nnnorm_sub_lt (hz c) h1

theorem exists_root_matched_sub_forall [IsUltrametricDist N] [IsAlgClosed N] (h : IsValuationMatching v M) (𝒢 : Subring (F × N)) (hG : ∀ q ∈ 𝒢, M q.1 q.2) (b : F)
    (hb : ∀ c, fstHom 𝒢 c ≠ b) (p₀ : 𝒢[X]) (hp : p₀.Monic) (h0 : p₀.eval₂ (fstHom 𝒢) b = 0) :
    ∃ y : N, p₀.eval₂ (sndHom 𝒢) y = 0 ∧ ∀ c : 𝒢, M (b - fstHom 𝒢 c) (y - sndHom 𝒢 c) := by
  classical
  have step1 : ∀ c : 𝒢, ∃ y : N, p₀.eval₂ (sndHom 𝒢) y = 0 ∧ M (b - fstHom 𝒢 c) (y - sndHom 𝒢 c) := by
    intro c
    obtain ⟨y', hy', hm⟩ := exists_root_matched_of_eval₂_eq_zero h (fstHom 𝒢) (sndHom 𝒢) (fun c => hG _ c.2) (fstHom_injective h 𝒢 hG) (p₀.comp (X + Polynomial.C c))
      (hp.comp_X_add_C c) (b - fstHom 𝒢 c) (sub_ne_zero.2 (hb c).symm) (by
        rw [eval₂_comp, eval₂_add, eval₂_X, eval₂_C, sub_add_cancel, h0])
    refine ⟨y' + sndHom 𝒢 c, ?_, by rwa [add_sub_cancel_right]⟩
    rwa [eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at hy'
  by_contra hcon
  have hc2 : ∀ y : N, ∃ c : 𝒢, p₀.eval₂ (sndHom 𝒢) y = 0 → ¬ M (b - fstHom 𝒢 c) (y - sndHom 𝒢 c) := by
    intro y
    by_cases hy : p₀.eval₂ (sndHom 𝒢) y = 0
    · by_contra h2
      refine hcon ⟨y, hy, fun c => ?_⟩
      by_contra h3
      exact h2 ⟨c, fun _ => h3⟩
    · exact ⟨0, fun h2 => absurd h2 hy⟩
  choose cf hcf using hc2
  have hmem : ∀ y : N, p₀.eval₂ (sndHom 𝒢) y = 0 → y ∈ (p₀.map (sndHom 𝒢)).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots (hp.map _).ne_zero, IsRoot.def, eval_map]
    exact hy
  obtain ⟨ya, hya, -⟩ := step1 0
  obtain ⟨y0, -, hmin⟩ := Finset.exists_min_image (p₀.map (sndHom 𝒢)).roots.toFinset (fun y => v (b - fstHom 𝒢 (cf y))) ⟨ya, hmem ya hya⟩
  obtain ⟨y1, hy1, hg1⟩ := step1 (cf y0)
  exact hcf y1 hy1 (matched_sub_of_valuation_le h 𝒢 hG b y1 (cf y0) (cf y1) (hmin y1 (hmem y1 hy1)) hg1)

end MatchedPairs
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

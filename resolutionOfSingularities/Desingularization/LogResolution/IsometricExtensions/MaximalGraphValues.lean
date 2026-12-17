import Desingularization.LogResolution.IsometricExtensions.RelativelyAlgClosed
open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

lemma exists_norm_fstHom_eq_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c)
    (hval : ∀ b ∈ A, b ≠ 0 → ∃ y : E₂, ‖y‖ = ‖b‖) (x : E₁) (hx : x ∈ A) (hx0 : x ≠ 0) :
    ∃ c : G, ‖fstHom G c‖ = ‖x‖ := by
  obtain ⟨y, hy⟩ := hval x hx hx0
  obtain ⟨n, hn, c, hc⟩ := exists_pow_norm_eq_norm_fstHom_of_maximal hG x hx hx0 y hy
  obtain ⟨d, hd⟩ := hroot (X ^ n - C c) (by rw [natDegree_X_pow_sub_C]; exact hn)
  refine ⟨d, ?_⟩
  have hdc : d ^ n = c := by
    have h := hd
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    exact h
  rw [← hdc, map_pow, norm_pow] at hc
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').1 hc.symm

lemma norm_sub_eq_max_of_norm_eq_one {E : Type*} [NormedField E] [IsUltrametricDist E] (w z : E) (hw : ‖w‖ = 1)
    (hwz : 1 ≤ ‖w - z‖) : ‖w - z‖ = max 1 ‖z‖ := by
  rcases lt_or_ge 1 ‖z‖ with h | h
  · rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hw]; exact h.ne), norm_neg, hw]
  · rw [max_eq_left h]
    refine le_antisymm ?_ hwz
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg, hw]
    exact max_le le_rfl h

lemma false_of_maximal_of_one_le_norm_sub {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : E₁) (huA : u ∈ A)
    (hu : ‖u‖ = 1) (hu' : ∀ c : G, 1 ≤ ‖u - fstHom G c‖) (y : E₂) (hy : ‖y‖ = 1)
    (hy' : ∀ c : G, 1 ≤ ‖y - sndHom G c‖) : False := by
  have heq : ∀ c : G, ‖u - fstHom G c‖ = ‖y - sndHom G c‖ := fun c => by
    rw [norm_sub_eq_max_of_norm_eq_one u _ hu (hu' c), norm_sub_eq_max_of_norm_eq_one y _ hy (hy' c), norm_fstHom_eq_norm_sndHom hG.prop]
  have hmem := mem_of_maximal_of_norm_eval₂_eq hG u y huA (norm_eval₂_eq_of_norm_sub_eq hG.prop hroot u y heq)
  have h1 := hu' ⟨_, hmem⟩
  simp [fstHom] at h1
  linarith

lemma exists_fstHom_eq_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G)
    (hS : Desingularization.AbsorbingWords.SphericallyComplete E₂)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c)
    (hval : ∀ b ∈ A, b ≠ 0 → ∃ y : E₂, ‖y‖ = ‖b‖)
    (hres : ∀ u ∈ A, ‖u‖ = 1 → ∃ c : G, ‖u - fstHom G c‖ < 1) (b : E₁) (hb : b ∈ A) :
    ∃ c : G, fstHom G c = b := by
  letI : Field G := (isField_of_maximal hG).toField
  by_contra hne
  push Not at hne
  refine false_of_maximal_of_no_best_approximation hG hS hroot b hb fun c => ?_
  have hx0 : b - fstHom G c ≠ 0 := sub_ne_zero.2 (hne c).symm
  have hxA : b - fstHom G c ∈ A := Subfield.sub_mem _ hb (hG.prop _ c.2).2
  obtain ⟨e, he⟩ := exists_norm_fstHom_eq_of_maximal hG hroot hval _ hxA hx0
  have he0 : fstHom G e ≠ 0 := by rw [← norm_ne_zero_iff, he, norm_ne_zero_iff]; exact hx0
  have hpos : 0 < ‖fstHom G e‖ := norm_pos_iff.2 he0
  obtain ⟨d, hd⟩ := hres ((b - fstHom G c) / fstHom G e) (Subfield.div_mem _ hxA (hG.prop _ e.2).2)
    (by rw [norm_div, he, div_self (by rw [← he]; exact hpos.ne')])
  refine ⟨c + e * d, ?_⟩
  have hrw : b - fstHom G (c + e * d) = fstHom G e * ((b - fstHom G c) / fstHom G e - fstHom G d) := by
    rw [map_add, map_mul]; field_simp; ring
  rw [hrw, norm_mul, he]
  calc ‖b - fstHom G c‖ * ‖(b - fstHom G c) / fstHom G e - fstHom G d‖ < ‖b - fstHom G c‖ * 1 :=
        mul_lt_mul_of_pos_left hd (by rw [← he]; exact hpos)
    _ = _ := mul_one _

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

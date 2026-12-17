import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RelativelyAlgebraicallyClosed
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

lemma valueGroup_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (graded A) G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c)
    (hval : ∀ b ∈ A, b ≠ 0 → ∃ y : E₂, ‖y‖ = ‖b‖) (x : E₁) (hx : x ∈ A) (hx0 : x ≠ 0) :
    ∃ c : G, ‖formalSeries G c‖ = ‖x‖ := by
  obtain ⟨y, hy⟩ := hval x hx hx0
  obtain ⟨n, hn, c, hc⟩ := hull_eq_of_maximal hG x hx hx0 y hy
  obtain ⟨d, hd⟩ := hroot (X ^ n - C c) (by rw [natDegree_X_pow_sub_C]; exact hn)
  refine ⟨d, ?_⟩
  have hdc : d ^ n = c := by
    have h := hd
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    exact h
  rw [← hdc, map_pow, norm_pow] at hc
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').1 hc.symm

lemma norm_sub_of_norm_eq_one {E : Type*} [NormedField E] [IsUltrametricDist E] (w z : E) (hw : ‖w‖ = 1)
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

lemma residueField_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (graded A) G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : E₁) (huA : u ∈ A)
    (hu : ‖u‖ = 1) (hu' : ∀ c : G, 1 ≤ ‖u - formalSeries G c‖) (y : E₂) (hy : ‖y‖ = 1)
    (hy' : ∀ c : G, 1 ≤ ‖y - seminorm G c‖) : False := by
  have heq : ∀ c : G, ‖u - formalSeries G c‖ = ‖y - seminorm G c‖ := fun c => by
    rw [norm_sub_of_norm_eq_one u _ hu (hu' c), norm_sub_of_norm_eq_one y _ hy (hy' c), norm_distinguished hG.prop]
  have hmem := polynomial_of_maximal hG u y huA (dist_extension hG.prop hroot u y heq)
  have h := hu' ⟨_, hmem⟩
  simp [formalSeries] at h
  linarith

lemma eq_top_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (graded A) G)
    (hS : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete E₂)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c)
    (hval : ∀ b ∈ A, b ≠ 0 → ∃ y : E₂, ‖y‖ = ‖b‖)
    (hres : ∀ u ∈ A, ‖u‖ = 1 → ∃ c : G, ‖u - formalSeries G c‖ < 1) (b : E₁) (hb : b ∈ A) :
    ∃ c : G, formalSeries G c = b := by
  letI : Field G := (isField hG).toField
  by_contra hne
  push Not at hne
  refine immediate_of_maximal hG hS hroot b hb fun c => ?_
  have hx0 : b - formalSeries G c ≠ 0 := sub_ne_zero.2 (hne c).symm
  have hxA : b - formalSeries G c ∈ A := Subfield.sub_mem _ hb (hG.prop _ c.2).2
  obtain ⟨e, he⟩ := valueGroup_of_maximal hG hroot hval _ hxA hx0
  have he0 : formalSeries G e ≠ 0 := by rw [← norm_ne_zero_iff, he, norm_ne_zero_iff]; exact hx0
  have hpos : 0 < ‖formalSeries G e‖ := norm_pos_iff.2 he0
  obtain ⟨d, hd⟩ := hres ((b - formalSeries G c) / formalSeries G e) (Subfield.div_mem _ hxA (hG.prop _ e.2).2)
    (by rw [norm_div, he, div_self (by rw [← he]; exact hpos.ne')])
  refine ⟨c + e * d, ?_⟩
  have hrw : b - formalSeries G (c + e * d) = formalSeries G e * ((b - formalSeries G c) / formalSeries G e - formalSeries G d) := by
    rw [map_add, map_mul]; field_simp; ring
  rw [hrw, norm_mul, he]
  calc ‖b - formalSeries G c‖ * ‖(b - formalSeries G c) / formalSeries G e - formalSeries G d‖ < ‖b - formalSeries G c‖ * 1 :=
        mul_lt_mul_of_pos_left hd (by rw [← he]; exact hpos)
    _ = _ := mul_one _

end Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

import Desingularization.SemistableReduction.EquivariantFamilies.EquivariantWordProduct
open Set

namespace Desingularization.SemistableReduction.OneParameterFlows.TransformedEmbeddingFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem map_foldr_eq_list_prod_apply (hExt : ExtendsEquivariantly S R sh u h) {e : ℕ} (A : Ξ → Fin e → Fin (M * N) → κ)
    (hα : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0) (sb : Fin e → κ) {X : Type*}
    (cls : X → Y) (act : Fin e → X → X)
    (hact : ∀ j x, cls (act j x) = ((h (cls x) (A (S.xi (cls x)) j) (sb j)).1 ⟨cls x, rfl⟩).1)
    (y₀ : Y) (l : List (Fin e)) (x : X) (hx : S.xi (cls x) = S.xi y₀) :
    cls (l.foldr act x) =
      (((l.map fun j => h y₀ (A (S.xi y₀) j) (sb j)).prod).1 ⟨cls x, hx⟩).1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [hact]
    have hmul : ∀ a b : S.finiteRankSupportSubgroup y₀, ((a * b).1 ⟨cls x, hx⟩).1 = (a.1 (b.1 ⟨cls x, hx⟩)).1 :=
      fun _ _ => rfl
    rw [hmul]
    have hxi : S.xi (cls (l.foldr act x)) = S.xi y₀ := by
      rw [ih]; exact (((l.map fun j => h y₀ (A (S.xi y₀) j) (sb j)).prod).1 ⟨cls x, hx⟩).2
    have eA : A (S.xi (cls (l.foldr act x))) j = A (S.xi y₀) j := by rw [hxi]
    rw [eA]
    rw [extendsEquivariantly_apply_eq_of_index_eq hExt hxi.symm (hα _ j) (sb j) (cls (l.foldr act x)) hxi rfl]
    congr 2
    exact Subtype.ext ih

theorem map_foldr_finRange_eq_flow (hExt : ExtendsEquivariantly S R sh u h) {e : ℕ} (A : Ξ → Fin e → Fin (M * N) → κ)
    (hα : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0) (Θb : (Fin e → κ) → Y → Y)
    (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 = ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1)
    (sb : Fin e → κ) {X : Type*} (cls : X → Y) (act : Fin e → X → X)
    (hact : ∀ j x, cls (act j x) = ((h (cls x) (A (S.xi (cls x)) j) (sb j)).1 ⟨cls x, rfl⟩).1)
    (x : X) : cls ((List.finRange e).foldr act x) = Θb sb (cls x) := by
  rw [map_foldr_eq_list_prod_apply hExt A hα sb cls act hact (cls x) _ x rfl, hΘ (cls x) sb ⟨cls x, rfl⟩]
  unfold Desingularization.AbsorbingWords.valueWord
  simp only [zpow_one, List.ofFn_eq_map]

end Desingularization.SemistableReduction.OneParameterFlows.TransformedEmbeddingFlows

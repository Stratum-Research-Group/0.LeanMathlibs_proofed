import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PointsOverValuation
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem isEquivariantExtension_apply_eq_of_grade_eq (hExt : IsEquivariantExtension S R sh u h) {y₀ y₁ : Y} (hxi : S.xi y₀ = S.xi y₁)
    {α : Fin (M * N) → κ} (hα : MvPolynomial.aeval α (u y₀) ≠ 0) (s : κ) (z : Y)
    (hz0 : S.xi z = S.xi y₀) (hz1 : S.xi z = S.xi y₁) :
    ((h y₁ α s).1 ⟨z, hz1⟩).1 = ((h y₀ α s).1 ⟨z, hz0⟩).1 := by
  obtain ⟨g, hg, hgy⟩ := S.Gp_trans y₀ y₁ hxi
  subst hgy
  have hres : S.res g = 1 := S.Gp_res g hg
  set w : S.Fiber y₀ := ⟨g⁻¹ • z, by rw [S.xi_smul, S.Gp_xi _ (inv_mem hg), hz0]⟩ with hw
  have h1 := hExt.smul g y₀ α s w ⟨z, hz1⟩ hα (by simp [w])
  simp only [hres, AlgEquiv.one_apply] at h1
  have h2 := (h y₀ α s).2.1 g hg w ⟨z, hz0⟩ (by simp [w])
  rw [h1, h2]

theorem foldr_eq_list_prod_of_isEquivariantExtension (hExt : IsEquivariantExtension S R sh u h) {e : ℕ} (αs : Fin e → Fin (M * N) → κ)
    (hα : ∀ y₀ j, MvPolynomial.aeval (αs j) (u y₀) ≠ 0) (sb : Fin e → κ) {X : Type*}
    (cls : X → Y) (act : Fin e → X → X)
    (hact : ∀ j x, cls (act j x) = ((h (cls x) (αs j) (sb j)).1 ⟨cls x, rfl⟩).1) (y₀ : Y)
    (l : List (Fin e)) (x : X) (hx : S.xi (cls x) = S.xi y₀) :
    cls (l.foldr act x) = (((l.map fun j => h y₀ (αs j) (sb j)).prod).1 ⟨cls x, hx⟩).1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [hact]
    have hmul : ∀ a b : S.finiteRankSupportSubgroup y₀, ((a * b).1 ⟨cls x, hx⟩).1 = (a.1 (b.1 ⟨cls x, hx⟩)).1 :=
      fun _ _ => rfl
    rw [hmul]
    have hxi : S.xi (cls (l.foldr act x)) = S.xi y₀ := by
      rw [ih]; exact (((l.map fun j => h y₀ (αs j) (sb j)).prod).1 ⟨cls x, hx⟩).2
    rw [isEquivariantExtension_apply_eq_of_grade_eq hExt hxi.symm (hα _ j) (sb j) (cls (l.foldr act x)) hxi rfl]
    congr 2
    exact Subtype.ext ih

theorem foldr_finRange_eq_wordEval (hExt : IsEquivariantExtension S R sh u h) {e : ℕ} (αs : Fin e → Fin (M * N) → κ)
    (hα : ∀ y₀ j, MvPolynomial.aeval (αs j) (u y₀) ≠ 0) (Θb : (Fin e → κ) → Y → Y)
    (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 = ((wordEval (h y₀) (fun _ => 1) αs s).1 y).1)
    (sb : Fin e → κ) {X : Type*} (cls : X → Y) (act : Fin e → X → X)
    (hact : ∀ j x, cls (act j x) = ((h (cls x) (αs j) (sb j)).1 ⟨cls x, rfl⟩).1) (x : X) :
    cls ((List.finRange e).foldr act x) = Θb sb (cls x) := by
  rw [foldr_eq_list_prod_of_isEquivariantExtension hExt αs hα sb cls act hact (cls x) _ x rfl, hΘ (cls x) sb ⟨cls x, rfl⟩]
  unfold wordEval
  simp only [zpow_one, List.ofFn_eq_map]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

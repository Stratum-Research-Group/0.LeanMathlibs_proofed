import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveEquationsCommutingWithMove
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup

namespace FiberGroup

theorem wordProduct_move_comm_of_isAdditiveCover {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} (p : ℕ)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : IsEquivariantExtension S R sh u h)
    (hgr : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ i b s, S.IsGradedTrivialFamily i → S.IsLegal y b →
      S.evalShape R sh α s (S.mv (i, true) b y) = S.mv (i, true) b (S.evalShape R sh α s y))
    {e : ℕ} (αc : Fin e → Fin (M * N) → κ) (hu : ∀ j w, MvPolynomial.aeval (αc j) (u w) ≠ 0)
    {y : Y} (hF : IsAdditiveCover p (S.L (S.xi y)) (h y) (fun s => wordEval (h y) (fun _ => 1) αc s))
    (i : I) {b : Fin N → κ} (s : Fin e → κ) (hi : S.IsGradedTrivialFamily i) (hb : S.IsLegal y b) :
    wordProduct h e αc s (S.mv (i, true) b y) = S.mv (i, true) b (wordProduct h e αc s y) := by
  let mvF : S.Fiber y → S.Fiber y := fun z =>
    ⟨S.mv (i, true) b z.1, (hi z.1 b (hb.of_grade_eq z.2)).trans z.2⟩
  let Q : S.finiteRankSupportSubgroup y → Prop := fun γ => ∀ z, γ.1 (mvF z) = mvF (γ.1 z)
  have hQ : ∀ γ ∈ genericSubgroup (S.L (S.xi y)) (h y), Q γ := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨β, t, hβ, rfl⟩ := hx
      have hβ' := (isAlgebraicallyGenericOver_empty_iff _).1 hβ
      intro z
      have hz : AlgebraicIndependent (S.L (S.xi z.1)) β := by rw [z.2]; exact hβ'
      have hmz : AlgebraicIndependent (S.L (S.xi (mvF z).1)) β := by rw [(mvF z).2]; exact hβ'
      apply Subtype.ext
      change ((h y β t).1 (mvF z)).1 = S.mv (i, true) b ((h y β t).1 z).1
      simp only [apply_fiber_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hβ' (E.ne y))]
      change wordAtBasePoint h β t (S.mv (i, true) b z.1) = S.mv (i, true) b (wordAtBasePoint h β t z.1)
      rw [wordAtBasePoint_eq_evalShape E hmz, wordAtBasePoint_eq_evalShape E hz]
      exact hgr z.1 _ ((isGenericBlock_curry_iff_algebraicIndependent _ β).2 hz) i b t hi (hb.of_grade_eq z.2)
    | one => intro z; rfl
    | mul x y' _ _ hx hy =>
      intro z
      rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx]
    | inv x _ hx =>
      intro z
      have h1 := hx (x.1⁻¹ z)
      have e1 : x.1 (x.1⁻¹ z) = z := by simp
      rw [e1] at h1
      rw [Subgroup.coe_inv, ← h1]
      simp
  have hmem : wordEval (h y) (fun _ => 1) αc s ∈ genericSubgroup (S.L (S.xi y)) (h y) := by
    rw [← SetLike.mem_coe, ← hF.onto]; exact ⟨s, rfl⟩
  have h1 := congrArg Subtype.val (hQ _ hmem (S.basePoint y))
  rw [wordEval_apply_eq_wordProduct E e αc s (fun j => hu j y) (mvF (S.basePoint y))] at h1
  change wordProduct h e αc s (S.mv (i, true) b y) =
    S.mv (i, true) b ((wordEval (h y) (fun _ => 1) αc s).1 (S.basePoint y)).1 at h1
  rw [wordEval_apply_eq_wordProduct E e αc s (fun j => hu j y)] at h1
  exact h1

end FiberGroup

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

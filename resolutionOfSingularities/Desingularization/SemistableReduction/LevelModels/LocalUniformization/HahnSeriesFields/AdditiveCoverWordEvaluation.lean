import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberConjugation
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u w x

theorem exists_isAdditiveCover_wordEval (hExistsAdditiveCover : ExistsAdditiveCover.{u, u, w}) {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x}
    [Field k] [Infinite k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : IsEquivariantExtension S R sh u h)
    (hxi : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    (hne : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∃ s, S.evalShape R sh α s y ≠ y)
    (hcomm : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ β s t, IsGenericBlock k (S.L (S.xi y)) β →
      S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y)) (y₀ : Y) :
    ∃ (e : ℕ) (α : Fin e → Fin (M * N) → k), 1 ≤ e ∧
      (∀ w j, MvPolynomial.aeval (fun i => algebraMap k κ (α j i)) (u w) ≠ 0) ∧
      ∀ w, IsAdditiveCover p (S.L (S.xi w)) (h w)
        (fun s => wordEval (h w) (fun _ => 1) (fun j i => algebraMap k κ (α j i)) s) := by
  set L := S.L (S.xi y₀) with hLdef
  have hinfL : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ :=
    fun hf => hinf ((isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
  obtain ⟨e, α, he, hu0, hF0⟩ := hExistsAdditiveCover k L κ p hinfL (FiberGroupWithGaloisAction S y₀ L le_rfl) n (hasBoundedSupport_fiberGroupWithGaloisAction y₀) (M * N)
    (fun α s => toFiberGroupWithGaloisAction le_rfl (h y₀ α s)) (u y₀) (E.ne y₀)
    (fun σ α s hu => smul_toFiberGroupWithGaloisAction E le_rfl σ α s hu)
    (fun α hα => by
      have hα' := (isAlgebraicallyGenericOver_empty_iff L).1 hα
      refine ⟨fun s t => congrArg (toFiberGroupWithGaloisAction le_rfl) (apply_add_eq_mul hxi E hadd hα' s t), ?_,
        fun β s t hβ => commute_apply_of_algebraicIndependent hxi E hcomm hα' ((isAlgebraicallyGenericOver_empty_iff L).1 hβ) s t⟩
      obtain ⟨s, hs⟩ := exists_apply_ne_one E hne hα'
      exact ⟨s, fun e' => hs e'⟩)
    (fun m ε α α' s s' h1 h2 h3 h4 => E.spec y₀ m ε α α' s s' h1 h2 h3 h4)
  set αc : Fin e → Fin (M * N) → κ := fun j i => algebraMap k κ (α j i) with hαc
  have e1 : (fun j i => algebraMap L κ (algebraMap k L (α j i))) = αc := by
    funext j i; exact (IsScalarTower.algebraMap_apply k L κ _).symm
  have hc : ∀ j i (g : 𝒜), S.res g (αc j i) = αc j i := fun j i g => AlgEquiv.commutes _ _
  have hu1 : ∀ j, MvPolynomial.aeval (αc j) (u y₀) ≠ 0 := fun j => by
    have := hu0 j; rwa [show (fun i => algebraMap L κ (algebraMap k L (α j i))) = αc j from
      congrFun e1 j] at this
  have hu : ∀ w j, MvPolynomial.aeval (αc j) (u w) ≠ 0 := by
    intro w j
    obtain ⟨g, rfl⟩ := S.trans y₀ w
    have := E.u_smul g y₀ _ (hu1 j)
    simpa only [hc] using this
  refine ⟨e, α, he, hu, ?_⟩
  rw [e1] at hF0
  have hF : IsAdditiveCover p L (h y₀) (fun s => wordEval (h y₀) (fun _ => 1) αc s) := hF0
  intro w
  obtain ⟨g, rfl⟩ := S.trans y₀ w
  refine isAdditiveCover_of_algEquiv p (S.res g) (S.residueField_grade_smul g y₀) (S.L_fin _) (conjFiberGroup S g y₀)
    (conjFiberGroup_injective S g y₀) (fun α s hα => ?_) (fun z => ?_) hF
  · apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
    apply Subtype.ext
    rw [conjFiberGroup_apply_basePoint]
    exact wordAtBasePoint_smul E g α s (aeval_ne_zero_of_algebraicIndependent ((isAlgebraicallyGenericOver_empty_iff _).1 hα) (E.ne y₀))
  · apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
    apply Subtype.ext
    rw [conjFiberGroup_apply_basePoint, wordEval_apply_eq_wordProduct E e αc _ (fun j => hu _ j), wordEval_apply_eq_wordProduct E e αc _ (fun j => hu _ j)]
    exact wordProduct_smul E g e αc z y₀ (fun j i => hc j i g) (fun j w => hu w j)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup

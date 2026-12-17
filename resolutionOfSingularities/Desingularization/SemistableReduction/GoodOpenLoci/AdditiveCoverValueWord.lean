import Desingularization.SemistableReduction.GoodOpenLoci.WordProductAtPoint
import Desingularization.SemistableReduction.EquivariantFamilies.FiberGroupTransport
open Set

namespace Desingularization.SemistableReduction.OneParameterFlows.WordProducts
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
universe u w x

theorem exists_isAdditiveCover_valueWord (hAdditiveCover : Desingularization.AbsorbingWords.ExistsAdditiveCover.{u, u, w}) {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x}
    [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
    (k₀ : Type u) [Field k₀] [Infinite k₀] (ι : ∀ y : Y, k₀ →+* S.L (S.xi y))
    (hιf : ∀ y y' c, S.xi y = S.xi y' → (ι y c : κ) = ι y' c)
    (hιs : ∀ (g : 𝒜) y c, S.res g (ι y c : κ) = ι (g • y) c)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : ExtendsEquivariantly S R sh u h)
    (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    (hne : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∃ s, S.evalShape R sh α s y ≠ y)
    (hcomm : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ β s t, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) β →
      S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y)) (y₀ : Y) :
    ∃ (e : ℕ) (α : Fin e → Fin (M * N) → k₀), 1 ≤ e ∧
      (∀ w j, MvPolynomial.aeval (fun i => (ι w (α j i) : κ)) (u w) ≠ 0) ∧
      ∀ w, Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w)
        (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (fun j i => (ι w (α j i) : κ)) s) := by
  set L := S.L (S.xi y₀) with hLdef
  letI : Algebra k₀ L := (ι y₀).toAlgebra
  have hinfL : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ :=
    fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
  obtain ⟨e, α, he, hu0, hF0⟩ := hAdditiveCover k₀ L κ p hinfL (FiberGroupWithAutAction S y₀ L le_rfl) n (hasBoundedRankSupport_of_stabilizer y₀) (M * N)
    (fun α s => toFiberGroupWithAut le_rfl (h y₀ α s)) (u y₀) (E.ne y₀)
    (fun σ α s hu => smul_toFiberGroupWithAut_family E le_rfl σ α s hu)
    (fun α hα => by
      have hα' := (isGenericTupleOver_empty_iff L).1 hα
      refine ⟨fun s t => congrArg (toFiberGroupWithAut le_rfl) (family_add_eq_mul hxi E hadd hα' s t), ?_,
        fun β s t hβ => commute_family hxi E hcomm hα' ((isGenericTupleOver_empty_iff L).1 hβ) s t⟩
      obtain ⟨s, hs⟩ := exists_family_ne_one E hne hα'
      exact ⟨s, fun e' => hs e'⟩)
    (fun m ε α α' s s' h1 h2 h3 h4 => E.spec y₀ m ε α α' s s' h1 h2 h3 h4)
  set c : Y → Fin e → Fin (M * N) → κ := fun w j i => (ι w (α j i) : κ) with hcdef
  have hc : ∀ (g : 𝒜) y j i, S.res g (c y j i) = c (g • y) j i :=
    fun g y j i => hιs g y (α j i)
  have hcf : ∀ y y', S.xi y = S.xi y' → c y = c y' :=
    fun y y' hy => funext fun j => funext fun i => hιf y y' (α j i) hy
  have hu1 : ∀ j, MvPolynomial.aeval (c y₀ j) (u y₀) ≠ 0 := fun j => hu0 j
  have hu : ∀ w j, MvPolynomial.aeval (c w j) (u w) ≠ 0 := by
    intro w j
    obtain ⟨g, rfl⟩ := S.trans y₀ w
    have := E.u_smul g y₀ _ (hu1 j)
    simpa only [hc] using this
  refine ⟨e, α, he, hu, ?_⟩
  have hF : Desingularization.AbsorbingWords.IsAdditiveCover p L (h y₀) (fun s => Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (c y₀) s) := hF0
  intro w
  obtain ⟨g, rfl⟩ := S.trans y₀ w
  refine isAdditiveCover_map_algEquiv p (S.res g) (S.defField_index_smul g y₀) (S.L_fin _) (fiberGroupTransport S g y₀)
    (fiberGroupTransport_injective S g y₀) (fun α s hα => ?_) (fun z => ?_) hF
  · apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
    apply Subtype.ext
    rw [fiberGroupTransport_apply_fiberBasePoint]
    exact wordAtBasePoint_toAut_smul E g α s (aeval_ne_zero_of_algebraicIndependent ((isGenericTupleOver_empty_iff _).1 hα) (E.ne y₀))
  · apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
    apply Subtype.ext
    rw [fiberGroupTransport_apply_fiberBasePoint, valueWord_apply_eq_wordProductAtPoint E e c _ (fun y hy => hcf y _ hy) (fun j => hu _ j),
      valueWord_apply_eq_wordProductAtPoint E e c _ (fun y hy => hcf y _ hy) (fun j => hu _ j)]
    exact wordProductAtPoint_smul E g e c z y₀ (hc g) (fun j w => hu w j)

end Desingularization.SemistableReduction.OneParameterFlows.WordProducts

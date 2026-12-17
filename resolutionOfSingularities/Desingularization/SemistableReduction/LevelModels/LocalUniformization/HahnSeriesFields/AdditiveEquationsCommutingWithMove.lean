import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericSubgroupOfWords
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u w x

theorem exists_additiveEquations_commuting_with_move (hExistsAddEqOfTwoCovers : ExistsAdditiveEquationsOfTwoCovers.{u, u, w}) {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x}
    [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
    (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : IsEquivariantExtension S R sh u h)
    (hxi : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {e : ℕ} (αc : Fin e → Fin (M * N) → κ) (hc : ∀ j i (g : 𝒜), S.res g (αc j i) = αc j i)
    (hu : ∀ j w, MvPolynomial.aeval (αc j) (u w) ≠ 0)
    (hF : ∀ w, IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => wordEval (h w) (fun _ => 1) αc s))
    (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)
    (hW1 : ∀ (B : Set κ), (algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α : Fin M → Fin N → κ, IsGenericBlock k B α → ∃ α', IsGenericBlock k B α' ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    (hW2 : ∀ (B : Set κ), (algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, IsGenericBlock k B α' → ∃ α, IsGenericBlock k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y'')) :
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
      (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
      (∀ l j, CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
        IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
      (∀ l j, (ψ l j).natDegree ≤ D l) ∧
      (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
        (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
      IsConnectedSubgroup (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
      (∀ z, (∀ l, evalCharacter p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
      ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
        wordProduct h e αc (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
          S.mv (i, true) b (wordProduct h e αc (fun j => z (Sum.inr j)) y') := by
  set L := S.L (S.xi y) with hLdef
  set y' := S.mv (i, true) b y with hy'def
  set L' := S.L (S.xi y') with hL'def
  set L₀ : IntermediateField k κ := L ⊔ IntermediateField.adjoin k (range b) with hL₀def
  have fL : (algebraicMatroid k κ).IsRkFinite L := S.L_fin _
  have fL' : (algebraicMatroid k κ).IsRkFinite L' := S.L_fin _
  have fL₀ : (algebraicMatroid k κ).IsRkFinite L₀ :=
    ((fL.union (isRkFinite_range _ b)).closure).subset (sup_adjoin_subset_closure_union _ _)
  have hLL₀ : L ≤ L₀ := le_sup_left
  have hL'L₀ : L' ≤ L₀ := S.L_mv (i, true) b y hb
  have hbL₀ : range b ⊆ (L₀ : Set κ) := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k (range b) ≤ L₀)
      (IntermediateField.subset_adjoin k _ hx)
  have hinfL₀ : ¬ (algebraicMatroid L₀ κ).IsRkFinite univ := fun hf => hinf ((isRkFinite_intermediateField_iff fL₀).1 hf)
  have FΘ : IsAdditiveCover p L₀ (h y) (fun s => wordEval (h y) (fun _ => 1) αc s) := by
    refine isAdditiveCover_of_le_of_range_eq_genericSubgroup p fL fL₀ hLL₀ (hF y) ?_
    rw [genericSubgroup_eq_genericWordSubgroup fL fL₀ hLL₀, genericWordSubgroup_eq_range_wordEval p hinf E αc hc hu hF y fL₀]
  have FΘ' : IsAdditiveCover p L₀ (h y) (fun s => conjByMove S i hb (wordEval (h y') (fun _ => 1) αc s)) := by
    refine ⟨fun s t => by rw [(hF y').add, map_mul], ?_, fun s hs j => ?_,
      hasDegreeEquality_conjByMove p hinf hb E hW2 (hF y')⟩
    · have e1 : range (fun s => conjByMove S i hb (wordEval (h y') (fun _ => 1) αc s)) =
          conjByMove S i hb '' range (fun s => wordEval (h y') (fun _ => 1) αc s) := by
        rw [← range_comp]; rfl
      rw [e1, ← genericWordSubgroup_eq_range_wordEval p hinf E αc hc hu hF y' fL₀, ← Subgroup.coe_map, genericWordSubgroup,
        MonoidHom.map_closure, genericSubgroup]
      congr 2
      ext g
      constructor
      · rintro ⟨_, ⟨α, t, hα, rfl⟩, rfl⟩
        have hαB : IsGenericBlock k (L₀ : Set κ) (fun i j => α (finProdFinEquiv (i, j))) :=
          (isGenericBlock_curry_iff_algebraicIndependent L₀ α).2 ((isAlgebraicallyGenericOver_intermediateField_iff fL' fL₀ hL'L₀).1 hα)
        obtain ⟨α'c, hα'c, hrel⟩ := hW1 _ fL₀ hLL₀ hbL₀ _ hαB
        rw [← curry_uncurryBlocks α'c] at hα'c hrel
        exact ⟨uncurryBlocks α'c, t, (isAlgebraicallyGenericOver_empty_iff _).2 ((isGenericBlock_curry_iff_algebraicIndependent L₀ _).1 hα'c),
          conjByMove_eq_of_evalShape_move hb E fL₀ hLL₀ hbL₀ hαB hα'c hrel t⟩
      · rintro ⟨α', t, hα', rfl⟩
        have hα'B : IsGenericBlock k (L₀ : Set κ) (fun i j => α' (finProdFinEquiv (i, j))) :=
          (isGenericBlock_curry_iff_algebraicIndependent L₀ α').2 ((isAlgebraicallyGenericOver_empty_iff _).1 hα')
        obtain ⟨αcc, hαcc, hrel⟩ := hW2 _ fL₀ hLL₀ hbL₀ _ hα'B
        rw [← curry_uncurryBlocks αcc] at hαcc hrel
        exact ⟨_, ⟨uncurryBlocks αcc, t, (isAlgebraicallyGenericOver_intermediateField_iff fL' fL₀ hL'L₀).2
          ((isGenericBlock_curry_iff_algebraicIndependent L₀ _).1 hαcc), rfl⟩, conjByMove_eq_of_evalShape_move hb E fL₀ hLL₀ hbL₀ hαcc hα'B hrel t⟩
    · have h1 : wordEval (h y') (fun _ => 1) αc s = 1 :=
        conjByMove_injective S i hb (by rw [hs, map_one])
      exact isAlgebraic_of_le hL'L₀ ((hF y').ker s h1 j)
  have huL : ∀ α : Fin (M * N) → κ, IsAlgebraicallyGenericOver L₀ ∅ α → AlgebraicIndependent L α := fun α hα =>
    (isAlgebraicallyGenericOver_empty_iff _).1 (isAlgebraicallyGenericOver_empty_of_finite _ ((isRkFinite_intermediateField_iff fL).2 fL₀)
      ((isAlgebraicallyGenericOver_intermediateField_iff fL fL₀ hLL₀).2 ((isAlgebraicallyGenericOver_empty_iff _).1 hα)))
  let Θ₁ : (Fin e → κ) → FiberGroupWithGaloisAction S y L₀ hLL₀ := fun s => toFiberGroupWithGaloisAction hLL₀ (wordEval (h y) (fun _ => 1) αc s)
  let Θ₂ : (Fin e → κ) → FiberGroupWithGaloisAction S y L₀ hLL₀ :=
    fun s => toFiberGroupWithGaloisAction hLL₀ (conjByMove S i hb (wordEval (h y') (fun _ => 1) αc s))
  have F₁ : IsAdditiveCover p L₀ (fun α s => toFiberGroupWithGaloisAction hLL₀ (h y α s)) Θ₁ := FΘ
  have F₂ : IsAdditiveCover p L₀ (fun α s => toFiberGroupWithGaloisAction hLL₀ (h y α s)) Θ₂ := FΘ'
  let T₁ : Multiplicative (Fin e ⊕ Fin e → κ) →* FiberGroupWithGaloisAction S y L₀ hLL₀ :=
    { toFun := fun z => Θ₂ fun j => z.toAdd (Sum.inl j)
      map_one' := map_zero_eq_one_of_map_add F₂.add
      map_mul' := fun x y => F₂.add _ _ }
  let T₂ : Multiplicative (Fin e ⊕ Fin e → κ) →* FiberGroupWithGaloisAction S y L₀ hLL₀ :=
    { toFun := fun z => Θ₁ fun j => z.toAdd (Sum.inr j)
      map_one' := map_zero_eq_one_of_map_add F₁.add
      map_mul' := fun x y => F₁.add _ _ }
  obtain ⟨ψ, D, a₁, a₂, hψ, ha₁, ha₂, hdeg, hlead, hiff⟩ := hExistsAddEqOfTwoCovers L₀ κ p hinfL₀
    (FiberGroupWithGaloisAction S y L₀ hLL₀) (M * N) e (fun α s => toFiberGroupWithGaloisAction hLL₀ (h y α s)) Θ₁ Θ₂
    (fun σ α s hα => smul_toFiberGroupWithGaloisAction E hLL₀ σ α s (aeval_ne_zero_of_algebraicIndependent (huL α hα) (E.ne y)))
    (fun α hα s t => congrArg (toFiberGroupWithGaloisAction hLL₀) (apply_add_eq_mul hxi E hadd (huL α hα) s t))
    (fun σ s => smul_toFiberGroupWithGaloisAction_wordEval E hLL₀ σ αc hc hu s)
    (fun σ s => by
      change σ • toFiberGroupWithGaloisAction hLL₀ (conjByMove S i hb _) = _
      rw [conjByMove_smul hb hLL₀ hL'L₀ (fun j => hbL₀ ⟨j, rfl⟩) σ, smul_toFiberGroupWithGaloisAction_wordEval E hL'L₀ σ αc hc hu s]
      rfl)
    F₁ F₂ (MonoidHom.eqLocus T₁ T₂) (fun z => Iff.rfl)
  refine ⟨ψ, D, a₁, a₂, identityComponent (κ ≃ₐ[L₀] κ) (AlgebraicIndependent.matroid L₀ κ)
    (MonoidHom.eqLocus T₁ T₂), fun l j n => ?_, ha₁, ha₂, hdeg, hlead,
    isConnectedSubgroup_of_isConnectedSubgroup_over fL₀ (isConnectedSubgroup_identityComponent (algebraicMatroidIsHomogeneous L₀ κ hinfL₀) hasBoundedSupport_pi _), hiff, ?_⟩
  · obtain ⟨x, hx⟩ := hψ l j n
    rw [← hx]
    exact x.2
  · intro z w hz hw
    have hS := identityComponent_le _ hz
    have hS' : conjByMove S i hb (wordEval (h y') (fun _ => 1) αc fun j => z (Sum.inl j)) =
        wordEval (h y) (fun _ => 1) αc fun j => z (Sum.inr j) := hS
    have h1 := conjByMove_apply S i hb (wordEval (h y') (fun _ => 1) αc fun j => z (Sum.inl j)) ⟨w, hw⟩
    rw [hS', wordEval_apply_eq_wordProduct E e αc _ (fun j => hu j y') ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩),
      wordEval_apply_eq_wordProduct E e αc _ (fun j => hu j y) ⟨w, hw⟩] at h1
    exact h1

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup

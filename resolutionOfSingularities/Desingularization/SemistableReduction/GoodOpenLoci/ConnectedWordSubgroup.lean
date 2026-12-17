import Desingularization.SemistableReduction.GoodOpenLoci.WordProductAtPoint
open Set

namespace Desingularization.SemistableReduction.OneParameterFlows.WordProducts
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
universe u w x

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem index_wordAtBasePoint (α : Fin (M * N) → κ) (s : κ) (w : Y) : S.xi (wordAtBasePoint h α s w) = S.xi w :=
  ((h w α s).1 (S.fiberBasePoint w)).2

theorem index_wordProduct : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ) (w : Y),
    S.xi (wordProduct h m α s w) = S.xi w
  | 0, _, _, _ => rfl
  | m + 1, α, s, w => by
    change S.xi (wordAtBasePoint h (α 0) (s 0) (wordProduct h m (fun j => α j.succ) (fun j => s j.succ) w)) = _
    rw [index_wordAtBasePoint, index_wordProduct m]

theorem wordProduct_smul_of_aeval_ne_zero_on_fiber (E : ExtendsEquivariantly S R sh u h) (g : 𝒜) : ∀ (m : ℕ) (α : Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) (w : Y), (∀ j i, S.res g (α j i) = α j i) →
    (∀ j w', S.xi w' = S.xi w → MvPolynomial.aeval (α j) (u w') ≠ 0) →
    wordProduct h m α (fun j => S.res g (s j)) (g • w) = g • wordProduct h m α s w
  | 0, α, s, w, _, _ => rfl
  | m + 1, α, s, w, hc, hu => by
    have ih := wordProduct_smul_of_aeval_ne_zero_on_fiber E g m (fun j => α j.succ) (fun j => s j.succ) w (fun j => hc j.succ)
      (fun j => hu j.succ)
    have h1 := wordAtBasePoint_toAut_smul E g (α 0) (s 0)
      (hu 0 (wordProduct h m (fun j => α j.succ) (fun j => s j.succ) w) (index_wordProduct _ _ _ _))
    simp only [hc] at h1
    change wordAtBasePoint h (α 0) (S.res g (s 0)) (wordProduct h m _ (fun j => S.res g (s j.succ)) (g • w)) = _
    rw [ih, h1]
    rfl

theorem smul_toFiberGroupWithAut_valueWord_of_mem_defField (E : ExtendsEquivariantly S R sh u h) {w : Y} {L' : IntermediateField k κ}
    (hL : S.L (S.xi w) ≤ L') (σ : κ ≃ₐ[L'] κ) {e : ℕ} (α : Fin e → Fin (M * N) → κ)
    (hcL : ∀ j i, α j i ∈ S.L (S.xi w))
    (hu : ∀ j w', S.xi w' = S.xi w → MvPolynomial.aeval (α j) (u w') ≠ 0) (s : Fin e → κ) :
    σ • toFiberGroupWithAut hL (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s) =
      toFiberGroupWithAut hL (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α fun i => σ (s i)) := by
  apply toFiniteRankSupportSubgroup_injective
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  rw [ofFiberGroupWithAut_smul_apply_fiberBasePoint]
  simp only [toFiniteRankSupportSubgroup_ofFiniteRankSupportSubgroup]
  rw [valueWord_apply_eq_wordProduct E e α s (fun j => hu j w rfl), valueWord_apply_eq_wordProduct E e α _ (fun j => hu j w rfl)]
  have hfix : ∀ j i, S.res (liftToStabilizer hL σ).val (α j i) = α j i := fun j i => by
    rw [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, liftStabilizer_smul]
    exact σ.commutes (⟨α j i, hL (hcL j i)⟩ : L')
  have h1 := wordProduct_smul_of_aeval_ne_zero_on_fiber E (liftToStabilizer hL σ).val e α s w hfix hu
  rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq] at h1
  simp only [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, liftStabilizer_smul] at h1
  exact h1.symm

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n} {M : ℕ}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem wordProductAtPoint_eq_wordProduct : ∀ (m : ℕ) (c : Y → Fin m → Fin (M * N) → κ),
    (∀ w w', S.xi w = S.xi w' → c w = c w') → ∀ (s : Fin m → κ) (w : Y),
    wordProductAtPoint h m c s w = wordProduct h m (c w) s w
  | 0, _, _, _, _ => rfl
  | m + 1, c, hcf, s, w => by
    have ih := wordProductAtPoint_eq_wordProduct m (fun y j => c y j.succ)
      (fun w w' e => by rw [hcf w w' e]) (fun j => s j.succ) w
    change wordAtBasePoint h (c (wordProductAtPoint h m (fun y j => c y j.succ) (fun j => s j.succ) w) 0) (s 0)
        (wordProductAtPoint h m (fun y j => c y j.succ) (fun j => s j.succ) w) =
      wordAtBasePoint h (c w 0) (s 0) (wordProduct h m (fun j => c w j.succ) (fun j => s j.succ) w)
    rw [ih, hcf _ w (index_wordProduct _ _ _ _)]

end

section
variable {k κ : Type u} {𝒜 Y Ξ : Type w} {I : Type x} [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ]
  {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem coe_genericWordSubgroup_eq_range_valueWord (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ) (E : ExtendsEquivariantly S R sh u h) {e : ℕ}
    (w : Y) (α : Fin e → Fin (M * N) → κ) (hcL : ∀ j i, α j i ∈ S.L (S.xi w))
    (hu : ∀ j w', S.xi w' = S.xi w → MvPolynomial.aeval (α j) (u w') ≠ 0)
    (hF : Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s))
    {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B) :
    (genericWordSubgroup (S.L (S.xi w)) B (h w) : Set (S.finiteRankSupportSubgroup w)) =
      range (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s) := by
  have hinfw : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (S.L (S.xi w)) κ).IsRkFinite univ :=
    fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).1 hf)
  exact genericWordSubgroup_eq_range (G := FiberGroupWithAutAction S w (S.L (S.xi w)) le_rfl) p hinfw
    (h := fun α s => toFiberGroupWithAut le_rfl (h w α s))
    (Θ := fun s => toFiberGroupWithAut le_rfl (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) α s))
    (fun σ α s hα => smul_toFiberGroupWithAut_family E le_rfl σ α s
      (aeval_ne_zero_of_algebraicIndependent ((isGenericTupleOver_empty_iff _).1 hα) (E.ne w)))
    (fun σ s => smul_toFiberGroupWithAut_valueWord_of_mem_defField E le_rfl σ α hcL hu s) hF ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (S.L_fin _)).2 fB)

theorem exists_connected_subgroup_wordProduct_move_comm (hComponentZeroLocus : Desingularization.AbsorbingWords.ComponentOfCoverGraphZeroLocus.{u, u, w}) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)
    (E : ExtendsEquivariantly S R sh u h)
    (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {e : ℕ} (c : Y → Fin e → Fin (M * N) → κ) (hcL : ∀ w j i, c w j i ∈ S.L (S.xi w))
    (hcf : ∀ w w', S.xi w = S.xi w' → c w = c w')
    (hu : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0)
    (hF : ∀ w, Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (c w) s))
    (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)
    (hW1 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α → ∃ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    (hW2 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y'')) :
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
      (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
      (∀ l j, Desingularization.AbsorbingWords.CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
        IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
      (∀ l j, (ψ l j).natDegree ≤ D l) ∧
      (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
        (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
      Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
      (∀ z, (∀ l, Desingularization.AbsorbingWords.characterEval p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
      ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
        wordProduct h e (c (S.mv (i, true) b y')) (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
          S.mv (i, true) b (wordProduct h e (c y') (fun j => z (Sum.inr j)) y') := by
  have huF : ∀ w j w', S.xi w' = S.xi w → MvPolynomial.aeval (c w j) (u w') ≠ 0 :=
    fun w j w' e' => by rw [hcf w w' e'.symm]; exact hu j w'
  set L := S.L (S.xi y) with hLdef
  set y' := S.mv (i, true) b y with hy'def
  set L' := S.L (S.xi y') with hL'def
  set L₀ : IntermediateField k κ := L ⊔ IntermediateField.adjoin k (range b) with hL₀def
  have fL : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L := S.L_fin _
  have fL' : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L' := S.L_fin _
  have fL₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite L₀ :=
    ((fL.union (Desingularization.AbsorbingWords.isRkFinite_range _ b)).closure).subset (Desingularization.AbsorbingWords.sup_adjoin_subset_closure_union _ _)
  have hLL₀ : L ≤ L₀ := le_sup_left
  have hL'L₀ : L' ≤ L₀ := S.L_mv (i, true) b y hb
  have hbL₀ : range b ⊆ (L₀ : Set κ) := fun x hx =>
    (le_sup_right : IntermediateField.adjoin k (range b) ≤ L₀)
      (IntermediateField.subset_adjoin k _ hx)
  have hinfL₀ : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L₀ κ).IsRkFinite univ := fun hf => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL₀).1 hf)
  have FΘ : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (h y) (fun s => Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s) := by
    refine isAdditiveCover_of_le_of_range_eq p fL fL₀ hLL₀ (hF y) ?_
    rw [genericValuesSubgroup_eq_genericWordSubgroup fL fL₀ hLL₀, coe_genericWordSubgroup_eq_range_valueWord p hinf E y (c y) (hcL y) (huF y) (hF y) fL₀]
  have FΘ' : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (h y) (fun s => conjByLegalMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s)) := by
    refine ⟨fun s t => by rw [(hF y').add, map_mul], ?_, fun s hs j => ?_,
      characterDegreeCondition_conjByLegalMove p hinf hb E hW2 (hF y')⟩
    · have e1 : range (fun s => conjByLegalMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s)) =
          conjByLegalMove S i hb '' range (fun s => Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s) := by
        rw [← range_comp]; rfl
      rw [e1, ← coe_genericWordSubgroup_eq_range_valueWord p hinf E y' (c y') (hcL y') (huF y') (hF y') fL₀,
        ← Subgroup.coe_map, genericWordSubgroup, MonoidHom.map_closure, Desingularization.AbsorbingWords.genericValuesSubgroup]
      congr 2
      ext g
      constructor
      · rintro ⟨_, ⟨α, t, hα, rfl⟩, rfl⟩
        have hαB : Desingularization.AbsorbingWords.IsGenericFamilyOver k (L₀ : Set κ) (fun i j => α (finProdFinEquiv (i, j))) :=
          (isGenericFamilyOver_curry_iff_algebraicIndependent L₀ α).2 ((isGenericTupleOver_intermediateField_iff fL' fL₀ hL'L₀).1 hα)
        obtain ⟨α'c, hα'c, hrel⟩ := hW1 _ fL₀ hLL₀ hbL₀ _ hαB
        rw [← curry_uncurryBlock α'c] at hα'c hrel
        exact ⟨uncurryBlock α'c, t, (isGenericTupleOver_empty_iff _).2 ((isGenericFamilyOver_curry_iff_algebraicIndependent L₀ _).1 hα'c),
          conjByLegalMove_eq_of_evalShape_move hb E fL₀ hLL₀ hbL₀ hαB hα'c hrel t⟩
      · rintro ⟨α', t, hα', rfl⟩
        have hα'B : Desingularization.AbsorbingWords.IsGenericFamilyOver k (L₀ : Set κ) (fun i j => α' (finProdFinEquiv (i, j))) :=
          (isGenericFamilyOver_curry_iff_algebraicIndependent L₀ α').2 ((isGenericTupleOver_empty_iff _).1 hα')
        obtain ⟨αcc, hαcc, hrel⟩ := hW2 _ fL₀ hLL₀ hbL₀ _ hα'B
        rw [← curry_uncurryBlock αcc] at hαcc hrel
        exact ⟨_, ⟨uncurryBlock αcc, t, (isGenericTupleOver_intermediateField_iff fL' fL₀ hL'L₀).2
          ((isGenericFamilyOver_curry_iff_algebraicIndependent L₀ _).1 hαcc), rfl⟩, conjByLegalMove_eq_of_evalShape_move hb E fL₀ hLL₀ hbL₀ hαcc hα'B hrel t⟩
    · have h1 : Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s = 1 :=
        conjByLegalMove_injective S i hb (by rw [hs, map_one])
      exact isAlgebraic_of_le hL'L₀ ((hF y').ker s h1 j)
  have huL : ∀ α : Fin (M * N) → κ, Desingularization.AbsorbingWords.IsGenericTupleOver L₀ ∅ α → AlgebraicIndependent L α := fun α hα =>
    (isGenericTupleOver_empty_iff _).1 (isGenericTupleOver_empty_of_isGenericTupleOver _ ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff fL).2 fL₀)
      ((isGenericTupleOver_intermediateField_iff fL fL₀ hLL₀).2 ((isGenericTupleOver_empty_iff _).1 hα)))
  let Θ₁ : (Fin e → κ) → FiberGroupWithAutAction S y L₀ hLL₀ :=
    fun s => toFiberGroupWithAut hLL₀ (Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s)
  let Θ₂ : (Fin e → κ) → FiberGroupWithAutAction S y L₀ hLL₀ :=
    fun s => toFiberGroupWithAut hLL₀ (conjByLegalMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') s))
  have F₁ : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (fun α s => toFiberGroupWithAut hLL₀ (h y α s)) Θ₁ := FΘ
  have F₂ : Desingularization.AbsorbingWords.IsAdditiveCover p L₀ (fun α s => toFiberGroupWithAut hLL₀ (h y α s)) Θ₂ := FΘ'
  let T₁ : Multiplicative (Fin e ⊕ Fin e → κ) →* FiberGroupWithAutAction S y L₀ hLL₀ :=
    { toFun := fun z => Θ₂ fun j => z.toAdd (Sum.inl j)
      map_one' := map_zero_eq_one_of_map_add F₂.add
      map_mul' := fun x y => F₂.add _ _ }
  let T₂ : Multiplicative (Fin e ⊕ Fin e → κ) →* FiberGroupWithAutAction S y L₀ hLL₀ :=
    { toFun := fun z => Θ₁ fun j => z.toAdd (Sum.inr j)
      map_one' := map_zero_eq_one_of_map_add F₁.add
      map_mul' := fun x y => F₁.add _ _ }
  obtain ⟨ψ, D, a₁, a₂, hψ, ha₁, ha₂, hdeg, hlead, hiff⟩ := hComponentZeroLocus L₀ κ p hinfL₀
    (FiberGroupWithAutAction S y L₀ hLL₀) (M * N) e (fun α s => toFiberGroupWithAut hLL₀ (h y α s)) Θ₁ Θ₂
    (fun σ α s hα => smul_toFiberGroupWithAut_family E hLL₀ σ α s (aeval_ne_zero_of_algebraicIndependent (huL α hα) (E.ne y)))
    (fun α hα s t => congrArg (toFiberGroupWithAut hLL₀) (family_add_eq_mul hxi E hadd (huL α hα) s t))
    (fun σ s => smul_toFiberGroupWithAut_valueWord_of_mem_defField E hLL₀ σ (c y) (hcL y) (huF y) s)
    (fun σ s => by
      change σ • toFiberGroupWithAut hLL₀ (conjByLegalMove S i hb _) = _
      rw [smul_toFiberGroupWithAut_conjByLegalMove hb hLL₀ hL'L₀ (fun j => hbL₀ ⟨j, rfl⟩) σ,
        smul_toFiberGroupWithAut_valueWord_of_mem_defField E hL'L₀ σ (c y') (hcL y') (huF y') s]
      rfl)
    F₁ F₂ (MonoidHom.eqLocus T₁ T₂) (fun z => Iff.rfl)
  refine ⟨ψ, D, a₁, a₂, Desingularization.AbsorbingWords.identityComponent (κ ≃ₐ[L₀] κ) (AlgebraicIndependent.matroid L₀ κ)
    (MonoidHom.eqLocus T₁ T₂), fun l j n => ?_, ha₁, ha₂, hdeg, hlead,
    isConnected_of_isConnected_over_intermediateField fL₀ (Desingularization.AbsorbingWords.isConnected_identityComponent (Desingularization.AbsorbingWords.algebraicMatroidGeometry L₀ κ hinfL₀) Desingularization.AbsorbingWords.hasBoundedRankSupport_pi _), hiff, ?_⟩
  · obtain ⟨x, hx⟩ := hψ l j n
    rw [← hx]
    exact x.2
  · intro z w hz hw
    have hS := Desingularization.AbsorbingWords.identityComponent_le _ hz
    have hS' : conjByLegalMove S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') fun j => z (Sum.inl j)) =
        Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) fun j => z (Sum.inr j) := hS
    have h1 := conjByLegalMove_apply S i hb (Desingularization.AbsorbingWords.valueWord (h y') (fun _ => 1) (c y') fun j => z (Sum.inl j)) ⟨w, hw⟩
    rw [hS', valueWord_apply_eq_wordProduct E e (c y') _ (fun j => hu j y') ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩),
      valueWord_apply_eq_wordProduct E e (c y) _ (fun j => hu j y) ⟨w, hw⟩] at h1
    have ew : c w = c y := hcf w y hw
    have ew' : c ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩).1 = c y' :=
      hcf _ _ ((S.moveFiberEquiv (i, true) hb) ⟨w, hw⟩).2
    rw [ew]
    rw [← ew'] at h1
    exact h1

theorem exists_connected_subgroup_wordProductAtPoint_move_comm (hComponentZeroLocus : Desingularization.AbsorbingWords.ComponentOfCoverGraphZeroLocus.{u, u, w}) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)
    (E : ExtendsEquivariantly S R sh u h)
    (hxi : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
    (hadd : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {e : ℕ} (c : Y → Fin e → Fin (M * N) → κ) (hcL : ∀ w j i, c w j i ∈ S.L (S.xi w))
    (hcf : ∀ w w', S.xi w = S.xi w' → c w = c w')
    (hu : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0)
    (hF : ∀ w, Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi w)) (h w) (fun s => Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (c w) s))
    (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)
    (hW1 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α → ∃ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    (hW2 : ∀ (B : Set κ), (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y'')) :
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ)
      (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (C : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))),
      (∀ l j, Desingularization.AbsorbingWords.CoeffsMem (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) :
        IntermediateField k κ) (ψ l j)) ∧ IsUnit a₁ ∧ IsUnit a₂ ∧
      (∀ l j, (ψ l j).natDegree ≤ D l) ∧
      (∀ l j, (ψ l (Sum.inl j)).coeff (D l) = a₁ l j ^ p ^ D l ∧
        (ψ l (Sum.inr j)).coeff (D l) = a₂ l j ^ p ^ D l) ∧
      Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[k] κ) (AlgebraicIndependent.matroid k κ) C ∧
      (∀ z, (∀ l, Desingularization.AbsorbingWords.characterEval p (ψ l) z = 0) ↔ Multiplicative.ofAdd z ∈ C) ∧
      ∀ z y', Multiplicative.ofAdd z ∈ C → S.xi y' = S.xi y →
        wordProductAtPoint h e c (fun j => z (Sum.inl j)) (S.mv (i, true) b y') =
          S.mv (i, true) b (wordProductAtPoint h e c (fun j => z (Sum.inr j)) y') := by
  obtain ⟨ψ, D, a₁, a₂, C, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_connected_subgroup_wordProduct_move_comm p hComponentZeroLocus hinf E hxi hadd c hcL hcf hu hF i hb hW1 hW2
  refine ⟨ψ, D, a₁, a₂, C, h1, h2, h3, h4, h5, h6, h7, fun z y' hz hy' => ?_⟩
  rw [wordProductAtPoint_eq_wordProduct e c hcf, wordProductAtPoint_eq_wordProduct e c hcf]
  exact h8 z y' hz hy'

end

end Desingularization.SemistableReduction.OneParameterFlows.WordProducts

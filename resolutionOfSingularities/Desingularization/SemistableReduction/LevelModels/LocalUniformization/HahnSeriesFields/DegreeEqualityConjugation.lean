import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConjugationByMoveGenericity
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

theorem hasDegreeEquality_conjByMove {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (p : ℕ)
    [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
    (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
    {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
    {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (E : IsEquivariantExtension S R sh u h)
    (hW2 : ∀ (B : Set κ), (algebraicMatroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B → range b ⊆ B →
      ∀ α' : Fin M → Fin N → κ, IsGenericBlock k B α' → ∃ α, IsGenericBlock k B α ∧ ∀ s y'', S.xi y'' = S.xi y →
        S.evalShape R sh α s (S.mv (i, true) b y'') = S.mv (i, true) b (S.evalShape R sh α' s y''))
    {e : ℕ} {Θ' : (Fin e → κ) → S.finiteRankSupportSubgroup (S.mv (i, true) b y)}
    (hF' : IsAdditiveCover p (S.L (S.xi (S.mv (i, true) b y))) (h (S.mv (i, true) b y)) Θ') :
    HasDegreeEquality p (S.L (S.xi y) ⊔ IntermediateField.adjoin k (range b) : IntermediateField k κ) (h y)
      (fun s => conjByMove S i hb (Θ' s)) := by
  set L := S.L (S.xi y) with hLdef
  set L' := S.L (S.xi (S.mv (i, true) b y)) with hL'def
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
  intro B hB χ hχ hχB α hα B' hB' s z hs hz a bb ha hbb hbb0 hrel
  obtain ⟨hB1, hB2⟩ := isFiniteRankFlat_restrict_of_le fL fL₀ hLL₀ hB
  have fB : (algebraicMatroid k κ).IsRkFinite B := (isRkFinite_intermediateField_iff fL).1 hB1.2
  have hSubfieldSubset : (L : Set κ) ⊆ B := (show (L : Set κ) ⊆ L₀ from hLL₀).trans hB2
  have hL'B : (L' : Set κ) ⊆ B := (show (L' : Set κ) ⊆ L₀ from hL'L₀).trans hB2
  have hbB : range b ⊆ B := hbL₀.trans hB2
  have hαk : (algebraicMatroid k κ).eRk (B ∪ range α) = (algebraicMatroid k κ).eRk B + ↑(M * N) :=
    (isAlgebraicallyGenericOver_iff_eRk fL₀ hB2).1 hα
  obtain ⟨α₂c, hα₂c, hrel2⟩ := hW2 B fB hSubfieldSubset hbB _ ((isGenericBlock_curry_iff_eRk fB).2 hαk)
  set α₂ : Fin (M * N) → κ := fun j => α₂c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    with hα₂def
  have hc2 : (fun i j => α₂ (finProdFinEquiv (i, j))) = α₂c := by
    funext i' j'; simp only [α₂, Equiv.symm_apply_apply]
  rw [← hc2] at hα₂c hrel2
  have hαL : AlgebraicIndependent L α :=
    (isGenericBlock_curry_iff_algebraicIndependent L α).1 (((isGenericBlock_curry_iff_eRk fB).2 hαk).of_subset fB hSubfieldSubset)
  have hα₂L' : AlgebraicIndependent L' α₂ := (isGenericBlock_curry_iff_algebraicIndependent L' α₂).1 (hα₂c.of_subset fB hL'B)
  have hrelH : ∀ t w, S.xi w = S.xi y →
      wordAtBasePoint h α₂ t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α t w) := fun t w hw => by
    rw [wordAtBasePoint_eq_evalShape E (by rw [S.grade_move_congr (i, true) hb hw]; exact hα₂L'),
      wordAtBasePoint_eq_evalShape E (by rw [hw]; exact hαL)]
    exact hrel2 t w hw
  have hP : B' = (algebraicMatroid k κ).closure (B ∪ range α) := by
    rw [hB', algebraicMatroid_closure_eq_of_subset L₀ (hB2.trans subset_union_left)]
  have hBB' : B ⊆ B' := by
    rw [hB']; exact subset_union_left.trans ((algebraicMatroid L₀ κ).subset_closure _ (subset_univ _))
  have hαB' : range α ⊆ B' := by
    rw [hB']; exact subset_union_right.trans ((algebraicMatroid L₀ κ).subset_closure _ (subset_univ _))
  have fBα : (algebraicMatroid L₀ κ).IsRkFinite (B ∪ range α) := (isRkFinite_intermediateField_iff fL₀).2 (fB.union (isRkFinite_range _ α))
  have fT : (algebraicMatroid L₀ κ).IsRkFinite (B' ∪ range α₂) := by
    rw [hB']; exact fBα.closure.union (isRkFinite_range _ α₂)
  obtain ⟨σ, hσ, hσs⟩ := TwistedCombination.exists_fixing_apply_not_mem_closure (L := L₀) hinfL₀ fBα (by rw [← hB']; exact hs) fT
  rw [← hB'] at hσ
  have hσx : ∀ x ∈ B', σ x = x := fun x hx => mem_fixingSubgroup_iff.1 hσ x hx
  have hτ : ∀ x ∈ B', σ.symm x = x := fun x hx => (σ.symm_apply_eq).2 (hσx x hx).symm
  set α₃ : Fin (M * N) → κ := fun j => σ.symm (α₂ j) with hα₃def
  have hs3 : s ∉ (algebraicMatroid L₀ κ).closure (B' ∪ range α₃) := by
    intro hm
    apply hσs
    have h1 : σ '' (B' ∪ range α₃) = B' ∪ range α₂ := by
      rw [image_union, ← range_comp]
      congr 1
      · ext x
        constructor
        · rintro ⟨x', hx', rfl⟩; rwa [hσx x' hx']
        · intro hx; exact ⟨x, hx, hσx x hx⟩
      · congr 1; funext j; simp [α₃]
    rw [← h1, closure_image_algEquiv]
    exact mem_image_of_mem _ hm
  set g := liftToStabilizer (S := S) (y₀ := y) hLL₀ σ.symm with hgdef
  have hgc : ∀ c, S.res g.val c = σ.symm c := fun c => by
    rw [← MoveSystem.Stabilizer.smul_def, liftToStabilizer_smul]
  have hgb : ∀ j, S.res g.val (b j) = b j := fun j => by
    rw [hgc]; exact hτ _ (hBB' (hbB ⟨j, rfl⟩))
  have hgα : ∀ j, S.res g.val (α j) = α j := fun j => by
    rw [hgc]; exact hτ _ (hαB' ⟨j, rfl⟩)
  have hrel3 := wordAtBasePoint_move_residueAction hb E hαL hα₂L' hrelH g.val (MoveSystem.Stabilizer.smul_eq_self g) hgb hgα
  have e3 : (fun j => S.res g.val (α₂ j)) = α₃ := by funext j; exact hgc _
  rw [e3] at hrel3
  have hα₃c : IsGenericBlock k B (fun i j => α₃ (finProdFinEquiv (i, j))) :=
    hα₂c.map_of_forall_mem_eq_self fB (σ.symm.restrictScalars k) (fun c hc => hτ c (hBB' hc))
  have hα₃L' : AlgebraicIndependent L' α₃ := (isGenericBlock_curry_iff_algebraicIndependent L' α₃).1 (hα₃c.of_subset fB hL'B)
  have hz3 : Θ' z = h (S.mv (i, true) b y) α₃ s := by
    apply conjByMove_injective S i hb
    have hz' : conjByMove S i hb (Θ' z) = h y α s := hz
    rw [hz', conjByMove_apply_eq hb E hα₃L' (fun t w hw => hrel3 t w hw) s]
  have hgen3 : (algebraicMatroid k κ).eRk (B ∪ range α₃) = (algebraicMatroid k κ).eRk B + ↑(M * N) :=
    (isGenericBlock_curry_iff_eRk fB).1 hα₃c
  classical
  obtain ⟨β, hβA, hβg, hβcl⟩ := exists_subset_eRk_add_and_subset_closure (algebraicMatroid k κ) rfl fB hgen3 (Finset.univ.image α)
  have hAα : ((Finset.univ.image α : Finset κ) : Set κ) = range α := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
  rw [hAα] at hβA hβcl
  have fβ : (algebraicMatroid k κ).IsRkFinite (B ∪ β) := fB.union ((isRkFinite_range _ α).subset hβA)
  have hL'Bβ : (L' : Set κ) ⊆ B ∪ β := hL'B.trans subset_union_left
  have hBs : (algebraicMatroid L' κ).closure (B ∪ β) = (algebraicMatroid k κ).closure (B ∪ β) := algebraicMatroid_closure_eq_of_subset L' hL'Bβ
  have hBsB : IsFiniteRankFlat (algebraicMatroid L' κ) ((algebraicMatroid L' κ).closure (B ∪ β)) :=
    ⟨Matroid.isFlat_closure _, ((isRkFinite_intermediateField_iff fL').2 fβ).closure⟩
  have hsubBs : B ∪ β ⊆ (algebraicMatroid L' κ).closure (B ∪ β) := (algebraicMatroid L' κ).subset_closure _ (subset_univ _)
  have hL'Bs : (L' : Set κ) ⊆ (algebraicMatroid L' κ).closure (B ∪ β) := hL'Bβ.trans hsubBs
  have k1 : (algebraicMatroid k κ).eRk ((algebraicMatroid k κ).closure (B ∪ β) ∪ range α₃) =
      (algebraicMatroid k κ).eRk (B ∪ β ∪ range α₃) := by
    rw [← Matroid.eRk_closure_eq, Matroid.closure_union_closure_left_eq, Matroid.eRk_closure_eq]
  have hα₃Bs : IsAlgebraicallyGenericOver L' ((algebraicMatroid L' κ).closure (B ∪ β)) α₃ := by
    rw [isAlgebraicallyGenericOver_iff_eRk fL' hL'Bs, hBs, k1, Matroid.eRk_closure_eq]
    exact hβg
  have hB's : (algebraicMatroid L' κ).closure ((algebraicMatroid L' κ).closure (B ∪ β) ∪ range α₃) =
      (algebraicMatroid k κ).closure (B ∪ β ∪ range α₃) := by
    rw [algebraicMatroid_closure_eq_of_subset L' (hL'Bs.trans subset_union_left), hBs,
      Matroid.closure_union_closure_left_eq]
  have hsub1 : B' ⊆ (algebraicMatroid k κ).closure (B ∪ β ∪ range α₃) := by
    rw [hP]
    refine Matroid.closure_subset_closure_of_subset_closure (union_subset ?_ hβcl)
    exact (subset_union_left.trans subset_union_left).trans
      ((algebraicMatroid k κ).subset_closure _ (subset_univ _))
  have hsub2 : (algebraicMatroid k κ).closure (B ∪ β ∪ range α₃) ⊆ (algebraicMatroid L₀ κ).closure (B' ∪ range α₃) := by
    rw [algebraicMatroid_closure_eq_of_subset L₀ ((hB2.trans hBB').trans subset_union_left)]
    exact (algebraicMatroid k κ).closure_subset_closure
      (union_subset_union (union_subset hBB' (hβA.trans hαB')) subset_rfl)
  have hsub3 : B' ⊆ (algebraicMatroid L' κ).closure ((algebraicMatroid L' κ).closure (B ∪ β) ∪ range α₃) := by
    rw [hB's]; exact hsub1
  exact hF'.characterDegree _ hBsB χ hχ (fun j n => hsubBs (Or.inl (hχB j n))) α₃ hα₃Bs _ rfl s z
    (fun hm => hs3 (hsub2 (hB's ▸ hm))) hz3 a bb (fun n => hsub3 (ha n)) (fun n => hsub3 (hbb n))
    hbb0 (hsub3 hrel)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup

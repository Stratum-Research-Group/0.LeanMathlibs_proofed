import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.IdealGermImagesOnAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace DominatingModel
open Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem modelOfIsIsoOnDense_stalkSubalgebra_dominates (x' : S') : Desingularization.LogRegularModels.Dominates ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  let β : S.presheaf.stalk (f.base x') →+* (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x' :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x').toRingHom.comp (f.stalkMap x').hom
  have : IsLocalHom β := ⟨fun a ha => by
    have h2 : IsUnit ((f.stalkMap x').hom a) := by
      have := ha.map (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x').symm.toRingHom
      simpa [β] using this
    exact IsLocalHom.map_nonunit _ h2⟩
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.dominates_of_isLocalHom M β (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.compatible_modelOfIsIsoOnDense M f U0 hU0 x' a)

theorem germ_appLE_apply_eq_stalkMap_germ (V : S.Opens) (W : S'.Opens) (e : W ≤ f ⁻¹ᵁ V) (x' : S') (hx : x' ∈ W) (a : Γ(S, V)) :
    (S'.presheaf.germ W x' hx).hom ((f.appLE V W e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx)).hom a) := by
  have k : f.appLE V W e ≫ S'.presheaf.germ W x' hx =
      S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx) ≫ f.stalkMap x' := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res, Scheme.Hom.germ_stalkMap]
  exact ConcreteCategory.congr_hom k a

omit [IsIntegral S'] in
theorem germ_presheaf_map_apply {X : Scheme.{u}} (W1 W2 : X.Opens) (i : W1 ⟶ W2) (x : X) (hx1 : x ∈ W1) (a : Γ(X, W2)) :
    (X.presheaf.germ W1 x hx1).hom ((X.presheaf.map i.op).hom a) = (X.presheaf.germ W2 x (i.le hx1)).hom a := by
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

theorem exists_spanIn_toIdealSheaf_eq_singleton (hDU : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatedPointUnique k) (hPL : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalRingMemSpec k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x' : S') : ∃ t ∈ M.toIdealSheaf I (M.stalkSubalgebra (f.base x')), t ≠ 0 ∧
      Desingularization.LogRegularModels.spanIn ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x') (M.toIdealSheaf I (M.stalkSubalgebra (f.base x'))) = Desingularization.LogRegularModels.spanIn ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x') {t} := by
  obtain ⟨W, g, hxW, hg, hgen⟩ := hf.1 x'
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x')) isOpen_univ
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW', hW'sub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (show x' ∈ ((W : S'.Opens) ⊓ f ⁻¹ᵁ V : S'.Opens) from ⟨hxW, hxV⟩) ((W : S'.Opens) ⊓ f ⁻¹ᵁ V).isOpen
  let Wa : S'.affineOpens := ⟨W', hW'⟩
  have hWW : Wa ≤ W := fun y hy => (hW'sub hy).1
  have e : W' ≤ f ⁻¹ᵁ V := fun y hy => (hW'sub hy).2
  set P := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra x'
  let ρ : Γ(S', W') →+* P := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x').toRingHom.comp (S'.presheaf.germ W' x' hxW').hom
  have h1 : (I.comap f).ideal Wa = Ideal.span {(S'.presheaf.map (homOfLE hWW).op).hom g} := by
    rw [← (I.comap f).map_ideal hWW, hgen, Ideal.map_span, Set.image_singleton]
  have h2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨V, hV⟩ Wa e
  have h3 : Ideal.map (ρ.comp (f.appLE V W' e).hom) (I.ideal ⟨V, hV⟩) =
      Ideal.span {ρ ((S'.presheaf.map (homOfLE hWW).op).hom g)} := by
    rw [← Ideal.map_map, ← h2, h1, Ideal.map_span, Set.image_singleton]
  have hs := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.spanIn_image_eq_image_ideal_map P (ρ.comp (f.appLE V W' e).hom) (SetLike.coe (I.ideal ⟨V, hV⟩))
  rw [Ideal.span_eq, h3] at hs
  have hs2 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.spanIn_image_eq_image_ideal_map P (RingHom.id P) {ρ ((S'.presheaf.map (homOfLE hWW).op).hom g)}
  rw [Set.image_singleton, Ideal.map_id, RingHom.id_apply] at hs2
  rw [← hs2] at hs
  have himg : (fun a => ((ρ.comp (f.appLE V W' e).hom) a : K)) '' SetLike.coe (I.ideal ⟨V, hV⟩) =
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.idealGermImagesOnAffine M I (f.base x') ⟨V, hV⟩ hxV := by
    apply Set.image_congr
    intro a _
    show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x' ((S'.presheaf.germ W' x' hxW').hom ((f.appLE V W' e).hom a)) = _
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.germ_appLE_apply_eq_stalkMap_germ f V W' e x' hxW' a]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.compatible_modelOfIsIsoOnDense M f U0 hU0 x' _
  rw [himg] at hs
  have hγ : ((ρ ((S'.presheaf.map (homOfLE hWW).op).hom g) : P) : K) ≠ 0 := by
    intro h0
    have hg0 : g ≠ 0 := by
      intro hz
      have : Nontrivial Γ(S', (W : S'.Opens)) := by
        have : Nonempty (W : S'.Opens) := ⟨⟨x', hxW⟩⟩
        infer_instance
      exact (nonZeroDivisors.ne_zero hg) hz
    apply hg0
    have h0' : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x' ((S'.presheaf.germ W x' hxW).hom g) = 0 := by
      rw [← h0]
      show _ = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x' ((S'.presheaf.germ W' x' hxW').hom
        ((S'.presheaf.map (homOfLE hWW).op).hom g))
      exact congrArg _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.germ_presheaf_map_apply W' W (homOfLE (show W' ≤ (W : S'.Opens) from hWW)) x' hxW' g).symm
    have h0'' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkToField_injective (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) x' (h0'.trans (map_zero _).symm)
    exact germ_injective_of_isIntegral S' x' hxW (h0''.trans (map_zero _).symm)
  have hidl := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.toIdealSheaf_stalkSubalgebra_eq_spanIn_idealGermImagesOnAffine M hDU hPL I (f.base x') ⟨V, hV⟩ hxV
  have hsub : M.toIdealSheaf I (M.stalkSubalgebra (f.base x')) ⊆ P := by
    rw [hidl]; exact (Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_subset (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.idealGermImagesOnAffine_subset_stalkSubalgebra M I _ _ hxV)).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense_stalkSubalgebra_dominates M f U0 hU0 x').1
  have hspan : Desingularization.LogRegularModels.spanIn P (M.toIdealSheaf I (M.stalkSubalgebra (f.base x'))) = Desingularization.LogRegularModels.spanIn P {((ρ ((S'.presheaf.map (homOfLE hWW).op).hom g) : P) : K)} := by
    rw [hidl, Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense_stalkSubalgebra_dominates M f U0 hU0 x').1, hs]
  obtain ⟨t, ht, ht0, hteq⟩ := Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.exists_mem_spanIn_eq_singleton_of_principal (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.isLocalSubalgebra_stalkSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0) hPL x') hsub hγ hspan
  exact ⟨t, ht, ht0, hteq⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem toIdealSheaf_subset_stalkSubalgebra (hDU : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatedPointUnique k) (hPL : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalRingMemSpec k) (I : S.IdealSheafData) (x : S) :
    M.toIdealSheaf I (M.stalkSubalgebra x) ⊆ M.stalkSubalgebra x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.toIdealSheaf_stalkSubalgebra_eq_spanIn_idealGermImagesOnAffine M hDU hPL I x ⟨U, hU⟩ hxU]
  exact Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_subset (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.idealGermImagesOnAffine_subset_stalkSubalgebra M I x _ hxU)

omit [IsIntegral S] in
theorem spanIn_eq_singleton_of_subset {L : Subalgebra k K} {J : Set K} {t : K} (hJ : J ⊆ Desingularization.LogRegularModels.spanIn L {t}) (ht : t ∈ J) :
    Desingularization.LogRegularModels.spanIn L J = Desingularization.LogRegularModels.spanIn L {t} := by
  apply le_antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hJ)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono (Set.singleton_subset_iff.mpr ht))

omit [IsIntegral S] in
theorem subset_spanIn_singleton_of_adjoin_le {L : Subalgebra k K} {R : Set K} {J : Set K} {t : K} (ht0 : t ≠ 0)
    (hT : Algebra.adjoin k (R ∪ (fun f => f / t) '' J) ≤ L) : J ⊆ Desingularization.LogRegularModels.spanIn L {t} := by
  intro z hz
  have hzt : z / t ∈ L := hT (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))
  have e : z = (⟨z / t, hzt⟩ : L) • t := by
    rw [Subalgebra.smul_def]; exact (div_mul_cancel₀ z ht0).symm
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem exists_dominates_of_spanIn_eq_singleton (hDU : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatedPointUnique k) (hPL : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalRingMemSpec k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x)) (t : K) (ht : t ∈ L) (ht0 : t ≠ 0)
    (hsp : Desingularization.LogRegularModels.spanIn L (M.toIdealSheaf I (M.stalkSubalgebra x)) = Desingularization.LogRegularModels.spanIn L {t}) :
    ∃ y' : S', f.base y' = x ∧ Desingularization.LogRegularModels.Dominates L ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense M f U0 hU0).stalkSubalgebra y') := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.exists_dominates_of_map_ideal_eq_span_singleton M f U0 hU0 I hf x L hd ⟨V, hV⟩ hxV ⟨t, ht⟩ ht0 (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.ideal_map_eq_span_singleton_of_spanIn_eq L _ _ _ ?_)
  show Desingularization.LogRegularModels.spanIn L (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.idealGermImagesOnAffine M I x ⟨V, hV⟩ hxV) = _
  rw [← Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hd.1, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.toIdealSheaf_stalkSubalgebra_eq_spanIn_idealGermImagesOnAffine M hDU hPL I x ⟨V, hV⟩ hxV, hsp]
end
end DominatingModel
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels

import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineGermImage
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace DominatingMorphisms

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem dominates_birationalModel_point (x' : S') : Dominates ((birationalModel M f U0 hU0).point x') (M.point (f.base x')) := by
  let β : S.presheaf.stalk (f.base x') →+* (birationalModel M f U0 hU0).point x' :=
    (StalkImages.stalkEquivPoint (birationalModel M f U0 hU0) x').toRingHom.comp (f.stalkMap x').hom
  have : IsLocalHom β := ⟨fun a ha => by
    have h2 : IsUnit ((f.stalkMap x').hom a) := by
      have := ha.map (StalkImages.stalkEquivPoint (birationalModel M f U0 hU0) x').symm.toRingHom
      simpa [β] using this
    exact IsLocalHom.map_nonunit _ h2⟩
  exact dominates_point_of_isLocalHom M β (fun a => isFunctionFieldCompatible_birationalModel M f U0 hU0 x' a)

theorem germ_appLE (V : S.Opens) (W : S'.Opens) (e : W ≤ f ⁻¹ᵁ V) (x' : S') (hx : x' ∈ W) (a : Γ(S, V)) :
    (S'.presheaf.germ W x' hx).hom ((f.appLE V W e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx)).hom a) := by
  have hcomm : f.appLE V W e ≫ S'.presheaf.germ W x' hx =
      S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx) ≫ f.stalkMap x' := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res, Scheme.Hom.germ_stalkMap]
  exact ConcreteCategory.congr_hom hcomm a

omit [IsIntegral S'] in
theorem germ_presheaf_map {X : Scheme.{u}} (W1 W2 : X.Opens) (i : W1 ⟶ W2) (x : X) (hx1 : x ∈ W1) (a : Γ(X, W2)) :
    (X.presheaf.germ W1 x hx1).hom ((X.presheaf.map i.op).hom a) = (X.presheaf.germ W2 x (i.le hx1)).hom a := by
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

theorem exists_spanIn_idealOfSheaf_eq_singleton (hDU : DominatesUniquePoint k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x' : S') : ∃ t ∈ M.idealOfSheaf I (M.point (f.base x')), t ≠ 0 ∧
      spanIn ((birationalModel M f U0 hU0).point x') (M.idealOfSheaf I (M.point (f.base x'))) = spanIn ((birationalModel M f U0 hU0).point x') {t} := by
  obtain ⟨W, g, hxW, hg, hgen⟩ := hf.1 x'
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x')) isOpen_univ
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW', hW'sub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (show x' ∈ ((W : S'.Opens) ⊓ f ⁻¹ᵁ V : S'.Opens) from ⟨hxW, hxV⟩) ((W : S'.Opens) ⊓ f ⁻¹ᵁ V).isOpen
  let Wa : S'.affineOpens := ⟨W', hW'⟩
  have hWW : Wa ≤ W := fun y hy => (hW'sub hy).1
  have e : W' ≤ f ⁻¹ᵁ V := fun y hy => (hW'sub hy).2
  set P := (birationalModel M f U0 hU0).point x'
  let ρ : Γ(S', W') →+* P := (StalkImages.stalkEquivPoint (birationalModel M f U0 hU0) x').toRingHom.comp (S'.presheaf.germ W' x' hxW').hom
  have h1 : (I.comap f).ideal Wa = Ideal.span {(S'.presheaf.map (homOfLE hWW).op).hom g} := by
    rw [← (I.comap f).map_ideal hWW, hgen, Ideal.map_span, Set.image_singleton]
  have h2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨V, hV⟩ Wa e
  have h3 : Ideal.map (ρ.comp (f.appLE V W' e).hom) (I.ideal ⟨V, hV⟩) =
      Ideal.span {ρ ((S'.presheaf.map (homOfLE hWW).op).hom g)} := by
    rw [← Ideal.map_map, ← h2, h1, Ideal.map_span, Set.image_singleton]
  have hs := spanIn_image_eq_image_map_span P (ρ.comp (f.appLE V W' e).hom) (SetLike.coe (I.ideal ⟨V, hV⟩))
  rw [Ideal.span_eq, h3] at hs
  have hs2 := spanIn_image_eq_image_map_span P (RingHom.id P) {ρ ((S'.presheaf.map (homOfLE hWW).op).hom g)}
  rw [Set.image_singleton, Ideal.map_id, RingHom.id_apply] at hs2
  rw [← hs2] at hs
  have himg : (fun a => ((ρ.comp (f.appLE V W' e).hom) a : K)) '' SetLike.coe (I.ideal ⟨V, hV⟩) =
      affineGermImage M I (f.base x') ⟨V, hV⟩ hxV := by
    apply Set.image_congr
    intro a _
    show StalkImages.stalkToField (birationalModel M f U0 hU0) x' ((S'.presheaf.germ W' x' hxW').hom ((f.appLE V W' e).hom a)) = _
    rw [germ_appLE f V W' e x' hxW' a]
    exact isFunctionFieldCompatible_birationalModel M f U0 hU0 x' _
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
    have h0' : StalkImages.stalkToField (birationalModel M f U0 hU0) x' ((S'.presheaf.germ W x' hxW).hom g) = 0 := by
      rw [← h0]
      show _ = StalkImages.stalkToField (birationalModel M f U0 hU0) x' ((S'.presheaf.germ W' x' hxW').hom
        ((S'.presheaf.map (homOfLE hWW).op).hom g))
      exact congrArg _ (germ_presheaf_map W' W (homOfLE (show W' ≤ (W : S'.Opens) from hWW)) x' hxW' g).symm
    have h0'' := StalkImages.stalkToField_injective (birationalModel M f U0 hU0) x' (h0'.trans (map_zero _).symm)
    exact germ_injective_of_isIntegral S' x' hxW (h0''.trans (map_zero _).symm)
  have hidl := idealOfSheaf_point_eq_spanIn_affineGermImage M hDU hPL I (f.base x') ⟨V, hV⟩ hxV
  have hsub : M.idealOfSheaf I (M.point (f.base x')) ⊆ P := by
    rw [hidl]; exact (GermGenerators.spanIn_subset (affineGermImage_subset_point M I _ _ hxV)).trans (dominates_birationalModel_point M f U0 hU0 x').1
  have hspan : spanIn P (M.idealOfSheaf I (M.point (f.base x'))) = spanIn P {((ρ ((S'.presheaf.map (homOfLE hWW).op).hom g) : P) : K)} := by
    rw [hidl, GermGenerators.spanIn_spanIn (dominates_birationalModel_point M f U0 hU0 x').1, hs]
  obtain ⟨t, ht, ht0, hteq⟩ := exists_mem_spanIn_eq_singleton_of_eq_singleton (isLocalSubalgebra_point (birationalModel M f U0 hU0) hPL x') hsub hγ hspan
  exact ⟨t, ht, ht0, hteq⟩
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem idealOfSheaf_point_subset (hDU : DominatesUniquePoint k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (x : S) :
    M.idealOfSheaf I (M.point x) ⊆ M.point x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [idealOfSheaf_point_eq_spanIn_affineGermImage M hDU hPL I x ⟨U, hU⟩ hxU]
  exact GermGenerators.spanIn_subset (affineGermImage_subset_point M I x _ hxU)

omit [IsIntegral S] in
theorem spanIn_eq_spanIn_singleton {L : Subalgebra k K} {J : Set K} {t : K} (hJ : J ⊆ spanIn L {t}) (ht : t ∈ J) :
    spanIn L J = spanIn L {t} := by
  apply le_antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hJ)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono (Set.singleton_subset_iff.mpr ht))

omit [IsIntegral S] in
theorem subset_spanIn_singleton_of_adjoin_div_le {L : Subalgebra k K} {R : Set K} {J : Set K} {t : K} (ht0 : t ≠ 0)
    (hT : Algebra.adjoin k (R ∪ (fun f => f / t) '' J) ≤ L) : J ⊆ spanIn L {t} := by
  intro z hz
  have hzt : z / t ∈ L := hT (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))
  have e : z = (⟨z / t, hzt⟩ : L) • t := by
    rw [Subalgebra.smul_def]; exact (div_mul_cancel₀ z ht0).symm
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem exists_dominates_birationalModel_of_spanIn_eq (hDU : DominatesUniquePoint k) (hPL : PointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Dominates L (M.point x)) (t : K) (ht : t ∈ L) (ht0 : t ≠ 0)
    (hsp : spanIn L (M.idealOfSheaf I (M.point x)) = spanIn L {t}) :
    ∃ y' : S', f.base y' = x ∧ Dominates L ((birationalModel M f U0 hU0).point y') := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine exists_dominates_birationalModel_point_of_map_eq_span M f U0 hU0 I hf x L hd ⟨V, hV⟩ hxV ⟨t, ht⟩ ht0 (map_eq_span_singleton_of_spanIn_image_eq L _ _ _ ?_)
  show spanIn L (affineGermImage M I x ⟨V, hV⟩ hxV) = _
  rw [← GermGenerators.spanIn_spanIn hd.1, ← idealOfSheaf_point_eq_spanIn_affineGermImage M hDU hPL I x ⟨V, hV⟩ hxV, hsp]
end
end DominatingMorphisms
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels

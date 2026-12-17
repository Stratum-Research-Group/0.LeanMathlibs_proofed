import LargeCharacteristic.ResolutionCorollaries
import LargeCharacteristic.StatementMixed
import LargeCharacteristic.BlowUp.Properties

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Corollaries

theorem corollaries_dense_of_complementIsStrictNormalCrossings {X W : Scheme.{u}} {π : W ⟶ X}
    {U : X.Opens} (h : ComplementIsStrictNormalCrossings π U) :
    Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) := by
  have hW : IsRegularScheme W := fun w => (h w).1
  have : IsReduced W := resolutionCorollaries_isReduced_of_isRegularScheme hW
  rw [dense_iff_inter_open]
  rintro V hV ⟨w, hwV⟩
  have hZ := irreducibleComponent_mem_irreducibleComponents w
  have hZc : IsClosed (irreducibleComponent w) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  set η := hZ.1.genericPoint
  have hηw : η ⤳ w := by
    rw [specializes_iff_mem_closure, hg.def]
    exact mem_irreducibleComponent
  have hF : IsField (W.presheaf.stalk η) :=
    isField_stalk_of_closure_mem_irreducibleComponents W η (by rw [hg.def]; exact hZ)
  obtain ⟨-, m, z, S, -, hdim, hU⟩ := h η
  rw [ringKrullDim_eq_zero_of_isField hF] at hdim
  have hm : m = 0 := by exact_mod_cast hdim.symm
  subst hm
  refine ⟨η, hηw.mem_open hV hwV, (hU η (specializes_refl η)).2 ?_⟩
  rw [Finset.prod_of_isEmpty, map_one]
  exact isUnit_one

theorem corollaries_isLocallyNoetherian_of_isExcellentScheme {X : Scheme.{u}}
    (hX : IsExcellentScheme X) : IsLocallyNoetherian X := by
  choose V hxV hV using hX
  refine isLocallyNoetherian_of_affine_cover (S := V) ?_ fun x => (hV x).1
  exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩

theorem corollaries_fg_of_isLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    (J : X.IdealSheafData) (V : X.affineOpens) : (J.ideal V).FG := by
  have := IsLocallyNoetherian.component_noetherian V
  exact IsNoetherian.noetherian _

theorem corollaries_isLocallyNoetherian_of_resolutionHypotheses {k : Type u} [Field k] {d : ℕ}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} (hf : ResolutionHypotheses d f) :
    IsLocallyNoetherian X :=
  ⟨BlowUp.isNoetherianRing_of_resolutionHypotheses f hf⟩

theorem corollaries_resolutionConclusion {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    {U : X.Opens} (h : ResolutionConclusion J π U) :
    Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧ (J.support : Set X) = singularLocus X ∧
      (J.support : Set X) = (U : Set X)ᶜ := by
  obtain ⟨hπ, hsing, hW, -, -, -, hU, hsnc⟩ := h
  have hsupp : (J.support : Set X) = singularLocus X := by
    refine Set.Subset.antisymm hsing fun x hx => ?_
    by_contra h'
    exact hx (resolutionCorollaries_isRegularLocalRing_of_not_mem_support hπ hW x h')
  have hcompl : singularLocus X = (U : Set X)ᶜ := by
    ext x
    rw [mem_singularLocus_iff, Set.mem_compl_iff, SetLike.mem_coe, hU x]
  exact ⟨corollaries_dense_of_complementIsStrictNormalCrossings hsnc, hsupp, hsupp.trans hcompl⟩

theorem corollaries_principalisationConclusion {X W : Scheme.{u}} {I J : X.IdealSheafData}
    {π : W ⟶ X} {U : X.Opens} (h : PrincipalisationConclusion I J π U) :
    Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧ singularLocus X ⊆ (J.support : Set X) := by
  obtain ⟨hπ, -, -, hW, -, -, hsnc, -⟩ := h
  refine ⟨corollaries_dense_of_complementIsStrictNormalCrossings hsnc, fun x hx => ?_⟩
  by_contra h'
  exact hx (resolutionCorollaries_isRegularLocalRing_of_not_mem_support hπ hW x h')

theorem corollaries_resolutionConclusion_extend {X W : Scheme.{u}} [IsLocallyNoetherian X]
    {J : X.IdealSheafData} {π : W ⟶ X} {U : X.Opens} (h : ResolutionConclusion J π U) :
    ResolutionConclusion J π U ∧ Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
      (J.support : Set X) = singularLocus X ∧ (J.support : Set X) = (U : Set X)ᶜ ∧
      ∀ V : X.affineOpens, (J.ideal V).FG :=
  ⟨h, (corollaries_resolutionConclusion h).1, (corollaries_resolutionConclusion h).2.1,
    (corollaries_resolutionConclusion h).2.2, corollaries_fg_of_isLocallyNoetherian J⟩

theorem corollaries_principalisationConclusion_extend {X W : Scheme.{u}} [IsLocallyNoetherian X]
    {I J : X.IdealSheafData} {π : W ⟶ X} {U : X.Opens} (h : PrincipalisationConclusion I J π U) :
    PrincipalisationConclusion I J π U ∧ Dense ((π ⁻¹ᵁ U : W.Opens) : Set W) ∧
      singularLocus X ⊆ (J.support : Set X) ∧ ∀ V : X.affineOpens, (J.ideal V).FG :=
  ⟨h, (corollaries_principalisationConclusion h).1, (corollaries_principalisationConclusion h).2,
    corollaries_fg_of_isLocallyNoetherian J⟩

theorem corollaries_isCompositeOfTwoBlowUps_finiteType {X W : Scheme.{u}} [IsLocallyNoetherian X]
    {π : W ⟶ X} {U : X.Opens} (h : IsCompositeOfTwoBlowUps π U) :
    ∃ (J₁ : X.IdealSheafData) (W₁ : Scheme.{u}) (π₁ : W₁ ⟶ X) (J₂ : W₁.IdealSheafData)
      (π₂ : W ⟶ W₁), IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧
        IsBlowUp J₂ π₂ ∧ (J₂.support : Set W₁) ⊆ ((π₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁)ᶜ ∧
        π₂ ≫ π₁ = π ∧ (∀ V : X.affineOpens, (J₁.ideal V).FG) ∧
        ∀ V : W₁.affineOpens, (J₂.ideal V).FG := by
  obtain ⟨J₁, W₁, π₁, J₂, π₂, h1, h2, h3, h4, h5⟩ := h
  have hfg : ∀ V : X.affineOpens, (J₁.ideal V).FG := corollaries_fg_of_isLocallyNoetherian J₁
  have : IsProper π₁ := BlowUp.isProper_of_isBlowUp h1 hfg
  have : IsLocallyNoetherian W₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  exact ⟨J₁, W₁, π₁, J₂, π₂, h1, h2, h3, h4, h5, hfg, corollaries_fg_of_isLocallyNoetherian J₂⟩

end LargeCharacteristic.Corollaries

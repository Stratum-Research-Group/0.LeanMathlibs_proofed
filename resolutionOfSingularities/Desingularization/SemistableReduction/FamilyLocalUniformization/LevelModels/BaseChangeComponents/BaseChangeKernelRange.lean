import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.KernelSumDecomposition
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ImageFunctionField
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.SectionsSubalgebraClosure
open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.SchemeModels

attribute [local instance] Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegral_image

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K O' : Type u} [Field K] [Algebra g.Eb K] [CommRing O']
  {G Y X' : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K) (γ : G ⟶ Y) (β : Y ⟶ X')
  (sY : Y ⟶ Spec (CommRingCat.of g.Eb)) (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* g.Eb)

theorem structureMorphism_appLE (hs : Mg.s = γ ≫ sY) (W : Y.Opens) (e1 : γ ⁻¹ᵁ W ≤ Mg.s ⁻¹ᵁ ⊤) (e2 : W ≤ sY ⁻¹ᵁ ⊤) :
    Mg.s.appLE ⊤ (γ ⁻¹ᵁ W) e1 = sY.appLE ⊤ W e2 ≫ γ.app W := by
  have key : ∀ (s : G ⟶ Spec (CommRingCat.of g.Eb)) (e1 : γ ⁻¹ᵁ W ≤ s ⁻¹ᵁ ⊤), s = γ ≫ sY →
      s.appLE ⊤ (γ ⁻¹ᵁ W) e1 = sY.appLE ⊤ W e2 ≫ γ.app W := by
    rintro s e1 rfl
    rw [γ.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact key Mg.s e1 hs

theorem ker_ideal_le_map_ker_ideal [QuasiCompact γ] [QuasiCompact (γ ≫ β)] (H : IsPullback β sY p' (Spec.map (CommRingCat.ofHom j))) (hs : Mg.s = γ ≫ sY)
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hj : ∀ x ∈ L.E, g.vE x ≤ 1 → ∃ y, j y = x)
    (hR : ∀ z, ∃ w, L.incl w = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg (γ ≫ β) z)
    (V : X'.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (β ⁻¹ᵁ V)) (hη : (γ ≫ β) (genericPoint G) ∈ V) :
    γ.ker.ideal ⟨β ⁻¹ᵁ V, hW⟩ ≤ ((γ ≫ β).ker.ideal ⟨V, hV⟩).map (β.app V).hom := by
  intro z hz
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hz
  have hUY : β ⁻¹ᵁ V = β ⁻¹ᵁ V ⊓ sY ⁻¹ᵁ ⊤ := by simp
  have hpo := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := V) le_top le_top hUY).1
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hUY (isAffineOpen_top _) (isAffineOpen_top _) hV)
  have hcl := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.closure_range_union_range_eq_top_of_isPushout hpo
  have e2 : β ⁻¹ᵁ V ≤ sY ⁻¹ᵁ ⊤ := le_top
  have e3 : V ≤ p' ⁻¹ᵁ ⊤ := le_top
  let βs : Γ(X', V) →+* Γ(Y, β ⁻¹ᵁ V) := (β.app V).hom
  let s : g.Eb →+* Γ(Y, β ⁻¹ᵁ V) := (sY.appLE ⊤ (β ⁻¹ᵁ V) e2).hom.comp (Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv.hom
  let κ : O' →+* Γ(X', V) := (p'.appLE ⊤ V e3).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom
  let θ : Γ(Y, β ⁻¹ᵁ V) →+* K := (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField Mg (γ ⁻¹ᵁ β ⁻¹ᵁ V) hη).comp (γ.app (β ⁻¹ᵁ V)).hom
  have hcl' : Subring.closure (Set.range βs ∪ Set.range s) = ⊤ := by
    have h1 : Set.range s = Set.range (sY.appLE ⊤ (β ⁻¹ᵁ V) e2).hom := by
      have hsur : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv.hom := fun c =>
        ⟨(Scheme.ΓSpecIso (CommRingCat.of g.Eb)).hom.hom c, by rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl⟩
      show Set.range ((sY.appLE ⊤ (β ⁻¹ᵁ V) e2).hom ∘ (Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv.hom) = _
      rw [Set.range_comp, hsur.range_eq, Set.image_univ]
    rw [h1, ← hcl, Scheme.Hom.appLE_eq_app]
  have hsκ : ∀ y, βs (κ y) = s (j y) := by
    intro y
    have h1 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y)) hpo.w
    have h2 := congrArg (fun m => m.hom y) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j))
    have h3 : ∀ e, (Spec.map (CommRingCat.ofHom j)).appLE ⊤ ⊤ e = (Spec.map (CommRingCat.ofHom j)).appTop := fun e =>
      Scheme.Hom.appLE_eq_app (f := Spec.map (CommRingCat.ofHom j)) (U := ⊤)
    rw [Scheme.Hom.appLE_eq_app] at h1
    have h4 : (Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv.hom (j y) =
      (Spec.map (CommRingCat.ofHom j)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y) := h2
    show (β.app V).hom ((p'.appLE ⊤ V e3).hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y)) =
      (sY.appLE ⊤ (β ⁻¹ᵁ V) e2).hom ((Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv.hom (j y))
    rw [h4]
    exact h1.trans (congrArg (sY.appLE ⊤ (β ⁻¹ᵁ V) e2).hom
      (congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y)) (h3 le_top)))
  have hθs : ∀ c, θ (s c) = algebraMap g.Eb K c := by
    intro c
    rw [← Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_algebraMap Mg (γ ⁻¹ᵁ β ⁻¹ᵁ V) hη]
    exact (congrArg (fun m : Γ(Spec (CommRingCat.of g.Eb), ⊤) ⟶ Γ(G, γ ⁻¹ᵁ β ⁻¹ᵁ V) => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField Mg (γ ⁻¹ᵁ β ⁻¹ᵁ V) hη
      (m.hom ((Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv.hom c))) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.structureMorphism_appLE Mg γ sY hs (β ⁻¹ᵁ V) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.le_structureMorphism_preimage_top Mg _) e2)).symm
  have hker : (γ ≫ β).ker.ideal ⟨V, hV⟩ = RingHom.ker (θ.comp βs) := by
    rw [Scheme.Hom.ker_apply]
    ext a
    rw [RingHom.mem_ker, RingHom.mem_ker]
    show _ ↔ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField Mg (γ ⁻¹ᵁ β ⁻¹ᵁ V) hη (((γ ≫ β).app V).hom a) = 0
    exact (map_eq_zero_iff _ (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_injective Mg (γ ⁻¹ᵁ β ⁻¹ᵁ V) hη)).symm
  have hφ : ∀ b, ∃ w, L.incl w = (θ.comp βs) b := by
    intro b
    have hU' : genericPoint (γ ≫ β).image ∈ (γ ≫ β).imageι ⁻¹ᵁ V := by
      rw [← Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.toImage_genericPoint (γ ≫ β)]
      show ((γ ≫ β).toImage ≫ (γ ≫ β).imageι) (genericPoint G) ∈ V
      rw [Scheme.Hom.toImage_imageι]; exact hη
    obtain ⟨w, hw⟩ := hR (((γ ≫ β).image.presheaf.germ ((γ ≫ β).imageι ⁻¹ᵁ V) (genericPoint (γ ≫ β).image) hU').hom
      (((γ ≫ β).imageι.app V).hom b))
    refine ⟨w, hw.trans ?_⟩
    show Mg.φ ((Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField (γ ≫ β)).hom _) = _
    rw [Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField_germ (γ ≫ β) V hη b hU']
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_eq_sectionsToField_app Mg (γ ≫ β) V hη b
  obtain ⟨n, c, b, rfl⟩ := Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.exists_eq_sum_mul_of_closure_eq_top βs s hcl' z
  rw [hker]
  refine Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.sum_mul_mem_map_ker_of_sum_eq_zero L j hj κ (θ.comp βs) (fun y => ?_) hφ βs s hsκ n c b ?_
  · rw [RingHom.comp_apply, hsκ, hθs]
  · have : θ (∑ i, s (c i) * βs (b i)) = 0 := by
      show Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField Mg (γ ⁻¹ᵁ β ⁻¹ᵁ V) hη _ = 0
      rw [hz, map_zero]
    rw [map_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hθs]; rfl

theorem mem_range_of_mem_support_ker [IsClosedImmersion γ] [QuasiCompact (γ ≫ β)] (H : IsPullback β sY p' (Spec.map (CommRingCat.ofHom j)))
    (hs : Mg.s = γ ≫ sY) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hj : ∀ x ∈ L.E, g.vE x ≤ 1 → ∃ y, j y = x)
    (hR : ∀ z, ∃ w, L.incl w = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg (γ ≫ β) z) (y : Y) (hy : β y ∈ (γ ≫ β).ker.support) : y ∈ Set.range γ := by
  have : IsAffineHom β := (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback H.flip inferInstance
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := β y) (U := ⊤) trivial
  have hW : IsAffineOpen (β ⁻¹ᵁ V) := hV.preimage β
  have hη : (γ ≫ β) (genericPoint G) ∈ V := by
    have h1 : β y ∈ closure (Set.range (γ ≫ β)) := by
      rw [← (γ ≫ β).support_ker]; exact hy
    obtain ⟨_, h2, w, rfl⟩ := mem_closure_iff.1 h1 V V.isOpen hyV
    exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem (U := (γ ≫ β) ⁻¹ᵁ V) h2
  have h1 : β y ∈ X'.zeroLocus (U := V) ((γ ≫ β).ker.ideal ⟨V, hV⟩) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hyV).1 hy
  have h2 : y ∈ Y.zeroLocus (U := β ⁻¹ᵁ V) ((β.app V).hom '' ((γ ≫ β).ker.ideal ⟨V, hV⟩)) := by
    rw [← Scheme.preimage_zeroLocus]; exact h1
  have h3 : y ∈ Y.zeroLocus (U := β ⁻¹ᵁ V) (γ.ker.ideal ⟨β ⁻¹ᵁ V, hW⟩) := by
    rw [← Scheme.zeroLocus_span] at h2
    exact Scheme.zeroLocus_mono Y (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.ker_ideal_le_map_ker_ideal Mg γ β sY p' j H hs L hj hR V hV hW hη) h2
  have h4 : y ∈ γ.ker.support := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨β ⁻¹ᵁ V, hW⟩) hyV).2 h3
  have h5 := γ.support_ker
  rw [γ.isClosedEmbedding.isClosed_range.closure_eq] at h5
  rw [← h5]; exact h4

end

theorem mem_range_of_ne_closedPoint {Eb O' : Type u} [Field Eb] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {Y X' : Scheme.{u}}
    (β : Y ⟶ X') (sY : Y ⟶ Spec (CommRingCat.of Eb)) (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* Eb) (hj : Function.Injective j)
    (H : IsPullback β sY p' (Spec.map (CommRingCat.ofHom j))) (x : X') (hx : p' x ≠ IsLocalRing.closedPoint O') : x ∈ Set.range β := by
  have h0 : (p' x).asIdeal = ⊥ := by
    by_contra hne
    have hm := Ring.DimensionLEOne.maximalOfPrime hne (p' x).isPrime
    exact hx (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hm))
  have h1 : p' x = Spec.map (CommRingCat.ofHom j) (IsLocalRing.closedPoint Eb) := by
    refine PrimeSpectrum.ext ?_
    rw [h0]
    show ⊥ = Ideal.comap j (IsLocalRing.maximalIdeal Eb)
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot j).1 hj]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x _ h1
  refine ⟨H.isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst, hz]

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents

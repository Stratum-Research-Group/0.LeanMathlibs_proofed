import Desingularization.WeakFactorization.BlowupSteps.RegularityFromLogCoordinates
import Desingularization.WeakFactorization.SchemeModels.BoundaryIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.LocalGeneratorsOnNormalVarieties
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.WeakFactorization.BlowupSteps
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_span_iff_mem_span_image {A : Type u} [CommRing A] {R : Subalgebra k K} (e : A ≃+* R) (X : Set A) (a : A) :
    a ∈ Ideal.span X ↔ ((e a : R) : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' (e '' X)) := by
  have hset : (((↑) : R → K) '' (e '' X)) = (Algebra.linearMap R K) '' (e '' X) := rfl
  have h1 : ((e a : R) : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' (e '' X)) ↔
      e a ∈ Submodule.span R (e '' X) := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.mem_coe, hset, ← Submodule.map_span]
    constructor
    · intro h
      obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp h
      have : y = e a := Subtype.ext hyeq
      exact this ▸ hy
    · intro h
      exact Submodule.mem_map_of_mem h
  rw [h1, Ideal.submodule_span_eq, ← Ideal.map_span, Ideal.mem_map_of_equiv]
  constructor
  · intro h; exact ⟨a, h, rfl⟩
  · rintro ⟨x, hx, hxa⟩
    rwa [← e.injective hxa]

theorem snc_position_of_permissible_center [Desingularization.PerfectBaseField k] {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K)
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (V₂ : Y.Opens) (X : _root_.Desingularization.LogRegularModels.Model k K) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Csh : W.IdealSheafData)
    (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hpts : ∀ w, M1.stalkSubalgebra w ∈ X) (hdom : ∀ w, _root_.Desingularization.LogRegularModels.Dominates (M1.stalkSubalgebra w) (M.stalkSubalgebra (g.base w)))
    (hP : IsPermissibleCenter X (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf (SchemeModels.complementIdealSheaf V₂))) C)
    (hCsh : ∀ w, M1.idealOfIdealSheaf Csh (M1.stalkSubalgebra w) = C (M1.stalkSubalgebra w)) :
    Desingularization.WeakFactorization.IsSncCompatible W (g ⁻¹ᵁ V₂) Csh := by
  classical
  intro w hw
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hDF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k
  have hSpec := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  have hDom := Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k
  have hNS := Desingularization.SemistableReduction.SchemeModels.notMemSupportOfOneMemIdeal k
  have hRX : M1.stalkSubalgebra w ∈ X := hpts w
  have hpt := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isPoint_of_isNormalVariety hXv hRX
  have h1 : (1 : K) ∉ C (M1.stalkSubalgebra w) := by
    intro h1
    rw [← hCsh w] at h1
    exact hNS K W M1 Csh w h1 hw
  obtain ⟨Cd, hQ, S, T, hST⟩ := hP.2 _ hRX h1
  obtain ⟨hreg, z, hz1, hz2, hspan, hdim, hrad⟩ := regular_of_log_coordinates hB hDF _ _ hpt Cd hQ
  let e := AffineCharts.stalkEquivStalkSubalgebra M1 w
  have he : ∀ a, ((e a : M1.stalkSubalgebra w) : K) = AffineCharts.stalkToField M1 w a :=
    StalkSpecialization.coe_stalkEquivStalkSubalgebra M1 w
  have hstf : ∀ b, AffineCharts.stalkToField M1 w (e.symm b) = (b : K) := fun b => by
    rw [← he, RingEquiv.apply_symm_apply]
  have hsupp : ∀ y, y ∈ (SchemeModels.complementIdealSheaf V₂).support ↔ y ∉ V₂ := fun y => by
    unfold SchemeModels.complementIdealSheaf
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Iff.rfl
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, Cd.r + Cd.c, fun i => e.symm (z i),
    Finset.univ.map (Fin.castAddEmb Cd.c), S.map (Fin.castAddEmb Cd.c) ∪ T.map (Fin.natAddEmb Cd.r), ?_, ?_, ?_, ?_⟩
  · have hr : Set.range (fun i => e.symm (z i)) = e.symm '' Set.range z := Set.range_comp _ _
    rw [hr, ← Ideal.map_span, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e.symm
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro w' h
    have hgs : g.base w' ⤳ g.base w := h.map g.base.hom.continuous
    have hsp : ∀ x, AffineCharts.stalkToField M1 w' ((ConcreteCategory.hom (W.presheaf.stalkSpecializes h)) x) =
        AffineCharts.stalkToField M1 w x := fun x => StalkSpecialization.stalkToField_stalkSpecializes M1 h x
    rw [StalkSpecialization.isUnit_iff_isUnit_stalkToField M1 w', hsp, ← map_prod e.symm, hstf]
    refine Iff.trans ?_ (StalkSpecialization.one_mem_idealOfIdealSheaf_iff_isUnit_of_dominates M hSpec hDom
      (SchemeModels.complementIdealSheaf V₂) hgs M1 h (hdom w) (hdom w') (SetLike.coe_mem _) hrad)
    change g.base w' ∈ V₂ ↔ _
    constructor
    · intro hV
      exact Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M (fun hs => (hsupp _).mp hs hV)
    · intro h1'
      have hn := hNS K Y M _ _ h1'
      by_contra hV
      exact hn ((hsupp _).mpr hV)
  · obtain ⟨U, hwU⟩ := Scheme.exists_affineOpens_mem w
    refine ⟨U, hwU, ?_⟩
    have hgen : genericPoint W ∈ (U : W.Opens) :=
      (IsGenericPoint.mem_open_set_iff (genericPoint_spec W) (U : W.Opens).isOpen).mpr ⟨w, trivial, hwU⟩
    have hsec : ∀ a, AffineCharts.stalkToField M1 w ((CommRingCat.Hom.hom (W.presheaf.germ (U : W.Opens) w hwU)) a) =
        AffineCharts.sectionsToField M1 (U : W.Opens) hgen a := fun a => by
      simp only [AffineCharts.stalkToField, AffineCharts.sectionsToField, RingHom.comp_apply]
      rw [AffineCharts.stalkToFunctionField_germ]
    ext a
    change a ∈ Ideal.span (_ '' _) ↔ _
    rw [mem_span_iff_mem_span_image e, mem_span_iff_mem_span_image e]
    have hL : (((↑) : M1.stalkSubalgebra w → K) '' (e '' ((CommRingCat.Hom.hom (W.presheaf.germ (U : W.Opens) w hwU)) '' (Csh.ideal U : Set _)))) =
        AffineCharts.sectionsToField M1 (U : W.Opens) hgen '' (Csh.ideal U : Set _) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr (fun x _ => by rw [he, hsec])
    have hRt : (((↑) : M1.stalkSubalgebra w → K) '' (e '' ((fun i => e.symm (z i)) '' ↑(S.map (Fin.castAddEmb Cd.c) ∪ T.map (Fin.natAddEmb Cd.r))))) =
        (fun i => ((Cd.e i : Kˣ) : K)) '' ↑S ∪ Cd.y '' ↑T := by
      simp only [Set.image_image, RingEquiv.apply_symm_apply, Finset.coe_union, Finset.coe_map, Set.image_union,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply, hz1, hz2]
    rw [hL, hRt, ← AffineCharts.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image M1 Csh U w hwU, hCsh w, hST]

end Desingularization.WeakFactorization.BlowupSteps

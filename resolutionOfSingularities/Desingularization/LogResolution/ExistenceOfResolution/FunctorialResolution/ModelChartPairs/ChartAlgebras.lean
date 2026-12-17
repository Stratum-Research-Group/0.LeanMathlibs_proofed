import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelIdealSpans
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartAlgebras
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  {Y : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage (U : Y.Opens) [IsIntegral U] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c]
    (hR : Set.range χ.c.base ⊆ (U : Set Y)) (y0 : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :
    genericPoint U.toScheme ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.genericPoint_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.mem_chartImage U χ hR y0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra (U : Y.Opens) [IsIntegral U] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c]
    (hR : Set.range χ.c.base ⊆ (U : Set Y)) (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel U (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (y0 : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.chartOfOpen M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap (U : Y.Opens) [IsIntegral U] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c]
    (hR : Set.range χ.c.base ⊆ (U : Set Y)) (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel U (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (y0 : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) : χ.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra U χ hR M y0 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToChart M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0)).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR).comp (Ideal.Quotient.mk _))

variable (U : Y.Opens) [IsIntegral U] (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ.c]
  (hR : Set.range χ.c.base ⊆ (U : Set Y)) (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel U (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
  (y0 : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_val (s : χ.S) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap U χ hR M y0 s : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra U χ hR M y0) : Kf) =
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR (Ideal.Quotient.mk _ s)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap U χ hR M y0) := by
  intro a
  obtain ⟨t, ht⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff M).1 a.2
  obtain ⟨r, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections_bijective U χ hR).2 t
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨s, Subtype.ext ht⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_ker : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap U χ hR M y0) = Ideal.span {χ.C.equation p} := by
  ext s
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR (Ideal.Quotient.mk _ s)) = 0 := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_val, h]; rfl
    rw [← map_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0))] at h1
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField_injective M _ _ h1
    rw [← map_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR)] at h2
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections_bijective U χ hR).1 h2
  · intro h
    apply Subtype.ext
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_val, h, map_zero, map_zero]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra_isChart (hN : ∀ x, IsIntegrallyClosed (M.point x)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra U χ hR M y0) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.isNormalAffineChart_chartOfOpen M hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.spec_chartAlgebra_subset : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra U χ hR M y0) ⊆ M.pointSpace := by
  intro R hR'
  obtain ⟨x, -, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_mem_eq_point_of_mem_spec M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0) R hR'
  exact ⟨x, rfl⟩

omit [IsIntegral U] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ideal_chartImage (I : Y.IdealSheafData)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _)) :
    (I.comap U.ι).ideal ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen U χ hR⟩ =
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} := by
  have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I.comap U.ι) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p}))
  rw [← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen_comp_ι] at h1
  have e1 : ∀ b : Γ(Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})), ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom b) = b := fun b => by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  have key : ∀ r, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections U χ hR r ∈ (I.comap U.ι).ideal ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen U χ hR⟩ ↔
      r ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} := by
    intro r
    have hsp : r ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} ↔
        r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) := by rw [hI]; rfl
    rw [hsp]
    constructor
    · intro h
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom r, ?_, ?_⟩
      · show _ ∈ (I.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)
        rw [h1]
        exact h
      · show (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom r) = r
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ (I.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) := ha
      rw [h1] at ha'
      show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen U χ hR).appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom a)) ∈ _
      rw [e1 a]
      exact ha'
  ext t
  obtain ⟨r, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections_bijective U χ hR).2 t
  rw [key, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact (map_dvd_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImageSectionsIso U χ hR).commRingCatIsoToRingEquiv).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra_ideal_eq_span (I : Y.IdealSheafData)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _)) :
    ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra U χ hR M y0), M.idealOfSheaf (I.comap U.ι) R =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap U χ hR M y0 (∏ i, χ.C.coord i ^ χ.C.α i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra U χ hR M y0) : Kf)} := by
  intro R hR'
  obtain ⟨x, hx, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_mem_eq_point_of_mem_spec M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen U χ hR) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.genericPoint_mem_chartImage U χ hR y0) R hR'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.modelIdeal_eq_spanIn_germ M (I.comap U.ι) x ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage_isAffineOpen U χ hR⟩ hx _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ideal_chartImage U χ hR I hI), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_val,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage U χ hR) x hx]
  rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartAlgebras

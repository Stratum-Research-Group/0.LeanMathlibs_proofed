import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.UniformizerUnits
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.mem_support_iff_not_mem_basicOpen {A : Type u} [CommRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) (m : A)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I = (Ideal.span {m} : Set A)) (z : Spec (CommRingCat.of A)) :
    z ∈ (I.support : Set _) ↔ z ∉ (Spec (CommRingCat.of A)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv m) := by
  set e := Scheme.ΓSpecIso (CommRingCat.of A)
  have hmem : ∀ f, f ∈ I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) ↔ e.hom f ∈ Ideal.span {m} := by
    intro f
    constructor
    · intro hf
      have : e.hom f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I := ⟨f, hf, rfl⟩
      rwa [hI] at this
    · intro hf
      rw [← SetLike.mem_coe, ← hI] at hf
      obtain ⟨f', hf', he⟩ := hf
      have : f' = f := e.commRingCatIsoToRingEquiv.injective he
      rwa [← this]
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) (show z ∈ (⊤ : (Spec _).Opens) from trivial),
    Scheme.mem_zeroLocus_iff]
  constructor
  · intro h hz
    refine h (e.inv m) ((hmem _).2 ?_) hz
    have : e.hom (e.inv m) = m := e.commRingCatIsoToRingEquiv.apply_symm_apply m
    rw [this]
    exact Ideal.mem_span_singleton_self m
  · intro hz f hf hf'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((hmem f).1 hf)
    have : f = e.inv c * e.inv m := by
      rw [← map_mul, hc]
      exact (e.commRingCatIsoToRingEquiv.symm_apply_apply f).symm
    rw [this] at hf'
    have hf2 : z ∈ (Spec (CommRingCat.of A)).basicOpen (U := ⊤) (e.inv c * e.inv m) := hf'
    rw [Scheme.basicOpen_mul] at hf2
    exact hz hf2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_uniformizer_iff_not_mem_divisor {s' : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s') {W : Scheme.{u}} (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    [IsOpenImmersion χ.c] (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap χ.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _))
    (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MW.point w) ((R.doubleChart.πR : R.doubleChart.R) : R.GenericField) ↔
      (ν ⁻¹ᵁ χ.c.opensRange).ι.base w ∉ ((X.π.comap ν).support : Set W) := by
  have h1 := hT w _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartEquiv_divisorMonomial R)
  rw [← h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_germ_iff, ← Scheme.mem_basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ (∏ i, χ.C.coord i ^ χ.C.α i)) w trivial]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction
  rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage]
  have hfac : χ.c.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base w) = ν.base ((ν ⁻¹ᵁ χ.c.opensRange).ι.base w) := by
    have hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ ≫ χ.c = (ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν := IsOpenImmersion.lift_fac _ _ _
    rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply]
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.mem_support_iff_not_mem_basicOpen (X.π.comap χ.c) _ hπ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base w)
  rw [Scheme.IdealSheafData.support_comap]
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
  rw [Scheme.IdealSheafData.support_comap] at h2
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage] at h2
  rw [← hfac, h2, not_not]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.UniformizerUnits

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartSpectrum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafLocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalVarietyCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryZariskiCharts
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c] (UB : Y.Opens)
  [IsIntegral UB] {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB k K)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) : χB.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.chart M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToChart M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra_coe (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) (s : χB.S) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra χB UB M hgen s : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.chart M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra_surjective (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra χB UB M hgen) := by
  intro a
  obtain ⟨b, hb⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_chart M).1 a.2
  obtain ⟨s, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen_surjective χB UB hsub b
  exact ⟨s, Subtype.ext hb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ker_chartToFunctionAlgebra (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB) (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra χB UB M hgen) = Ideal.span {χB.C.equation p} := by
  ext s
  rw [RingHom.mem_ker, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen_eq_zero_iff χB UB hsub]
  constructor
  · intro h
    have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen 0 := by
      rw [map_zero]; exact congrArg Subtype.val h
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField_injective M _ hgen h'
  · intro h
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToChart M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) = 0
    rw [h, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.spanIn_image_span_singleton {T : Type u} [CommRing T] {R : Subalgebra k K} (ψ : T →+* K) (hψ : ∀ a, ψ a ∈ R)
    (g : T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (ψ '' (Ideal.span {g} : Set T)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {ψ g} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    have : ψ b * ψ g = (⟨ψ b, hψ b⟩ : R) • ψ g := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.span_mono (by
      rintro _ rfl
      exact ⟨g, Ideal.subset_span rfl, rfl⟩)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety M.pointSpace) (I : Y.IdealSheafData) (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB)
    (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χB.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) (∏ i, χB.C.coord i ^ χB.C.α i)} : Set _)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (M.idealOfSheaf (I.comap UB.ι)) M.pointSpace where
  n := χB.n
  S := χB.S
  C := χB.C
  A := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.chart M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen
  chart := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.isNormalAffineChart_chart M hB (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.point_isIntegrallyClosed_of_isNormalVariety M hB hW x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsub) hgen
  sub := fun R hR => by
    obtain ⟨x, -, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.exists_mem_eq_point_of_mem_spec_chart M hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsub) hgen R hR
    exact ⟨x, rfl⟩
  σ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra χB UB M hgen
  surj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartToFunctionAlgebra_surjective χB UB M hsub hgen
  ker := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ker_chartToFunctionAlgebra χB UB M hsub hgen
  pi := fun R hR => by
    obtain ⟨x, hx, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.exists_mem_eq_point_of_mem_spec_chart M hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsub) hgen R hR
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.idealOfSheaf_point M (I.comap UB.ι) ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.isAffineOpen_chartImageInOpen χB UB hsub⟩ x hx,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ideal_chartImageInOpen_eq_span χB UB hsub I _ hI]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.spanIn_image_span_singleton _ (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.chart_le_point M _ x hx ⟨a, rfl⟩) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart_σ_apply (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety M.pointSpace) (I : Y.IdealSheafData) (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB)
    (hgen : genericPoint UB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) (hI) (s : χB.S) :
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart χB UB M hB hW I hsub hgen hI).σ s : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.boundaryZariskiChart χB UB M hB hW I hsub hgen hI).A) : K) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImageInOpen χB UB) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartSectionsToOpen χB UB s) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.BoundaryZariskiCharts

import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.DoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FractionChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ZeroFrames

universe u

section

variable {Λ D : Type u} [CommRing Λ] [CommRing D] [IsDomain D] [Algebra Λ D]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.trivialFiltration (Λ D : Type u) [CommRing Λ] [CommRing D] [Algebra Λ D] : (Fin 0 → ℤ) → Submodule Λ D := fun _ => ⊤

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.trivialFiltration_isGraded : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.IsWeakGrading (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.trivialFiltration Λ D) where
  one := Submodule.mem_top
  mul := fun _ _ => Submodule.mem_top
  top := fun a => (le_iSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.trivialFiltration Λ D) 0) Submodule.mem_top
  ind := by
    intro s M c _ hsum l hl
    have hs : s = {l} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hl, fun l' _ => Subsingleton.elim _ _⟩
    subst hs
    simpa using hsum

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.exists_zeroFrame_isChart [IsNoetherianRing Λ] [Algebra.FiniteType Λ D] (hinj : Function.Injective (algebraMap Λ D))
    (g : D) (p : ℕ) (hp : p.Prime) (hpu : ¬ IsUnit (p : Λ)) (hpg : (p : D) ∈ Ideal.span {g})
    (hsnc : ∀ (Q : Ideal D) [Q.IsPrime], _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncAtPrime Q g) :
    ∃ (_ : FaithfulSMul Λ (FractionRing D)) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ (FractionRing D) 0),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.fractionChart Λ D) ∧ F.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.fractionChart Λ D) ∧
      (∀ R ∈ F.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R) ∧
      (∀ R ∈ F.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {algebraMap D (FractionRing D) g}) := by
  obtain ⟨hf, F, hc, hX, -, -, hs, hpl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading.exists_equivariantBoundaryVariety hinj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.trivialFiltration_isGraded (Λ := Λ) (D := D)) g 0 p hp hpu hpg
    Submodule.mem_top hsnc (fun Q hQ => ⟨1, 1, 0, Q.ne_top_iff_one.1 hQ.ne_top, Q.ne_top_iff_one.1 hQ.ne_top,
      Submodule.mem_top, Submodule.mem_top⟩)
  exact ⟨hf, F, hc, hX, hs, hpl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ZeroFrames

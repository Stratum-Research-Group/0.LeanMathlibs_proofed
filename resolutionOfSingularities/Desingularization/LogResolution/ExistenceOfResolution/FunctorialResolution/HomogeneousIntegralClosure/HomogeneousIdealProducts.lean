import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneousIdealProducts
open AlgebraicGeometry CategoryTheory

universe u

section

variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_one (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g (1 : X.IdealSheafData) := by
  intro U hU x _
  have h1 : (1 : Γ(X, U.1)) ∈ Ideal.span {s | s ∈ (1 : X.IdealSheafData).ideal U ∧ ∃ l : ℤ, s ∈ g.wt U l} := by
    refine Ideal.subset_span ⟨?_, 0, ?_⟩
    · show (1 : Γ(X, U.1)) ∈ (⊤ : X.IdealSheafData).ideal U
      rw [Scheme.IdealSheafData.ideal_top]; trivial
    · have := (hg.2.2.1 U hU).2
      exact SetLike.GradedOne.one_mem
  have := Ideal.mul_mem_left _ x h1
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_mul (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {I J : X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g (I * J) := by
  intro U hU
  have := (hg.2.2.1 U hU).2
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine (Ideal.mul_mono (hI U hU) (hJ U hU)).trans ?_
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨a, ⟨haI, la, ha⟩, b, ⟨hbJ, lb, hb⟩, rfl⟩
  exact ⟨Ideal.mul_mem_mul haI hbJ, la + lb, SetLike.GradedMul.mul_mem ha hb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_prod (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g (I i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g (∏ i ∈ s, I i) :=
  Finset.prod_induction I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g) (fun _ _ ha hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_mul g hg ha hb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_one g hg) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_of_weight (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) {l : ℤ} {I : X.IdealSheafData} (h : g.IsWeightIdeal l I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I := by
  intro U hU
  rw [h U hU]
  refine Ideal.span_mono ?_
  intro s hs
  exact ⟨Ideal.subset_span hs, l, hs⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneousIdealProducts

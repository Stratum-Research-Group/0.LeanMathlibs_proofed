import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.IntegralClosureIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PulledBackClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.IntegralityOfMembers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.PowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedIntegrality
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_mono {R : Type*} [CommRing R] {I A : Ideal R} (hIA : I ≤ A) {x : R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal I x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal A x := by
  obtain ⟨n, c, hn, hc, he⟩ := h
  exact ⟨n, c, hn, fun i => Ideal.pow_right_mono hIA i (hc i), he⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_of_graded {R : Type*} [CommRing R] (𝒜 : ℤ → Submodule ℤ R) [GradedRing 𝒜] (r0 : ℕ) (hr0 : 1 ≤ r0)
    {w : R} (hw : IsUnit w) (hw0 : w ∈ 𝒜 (-(r0 : ℤ))) (J : Ideal R) (hJ : J.IsHomogeneous 𝒜) (A : Ideal R)
    (hA : Ideal.span {y | y ∈ J ^ r0 ∧ y ∈ 𝒜 0} ≤ A) : ∀ x ∈ J ^ r0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal A x := by
  intro x hx
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.isIntegral_rees_of_mem_homogeneous_pow r0 hr0 hw hw0 J hJ 1 1 (c := x) (by simpa using hx)
  rw [pow_one, pow_one] at h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_mono hA (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_of_mem_integralClosureIdeal (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal 𝒜 J r0) h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.powCenterIntegralOverClosure_of_gradedCharts {p : ℕ} [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedChartsOfNormalization.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p := by
  intro Tr κ δ E X hX y
  obtain ⟨V, 𝒜, _, w, hy, hw, hw0, hJ, hA⟩ := hN Tr κ δ E X hX y
  have hr : X.D.Er.r0 = κ.r0 := hX.2.2.1.1.2.2.1
  have hr0 : 1 ≤ κ.r0 := hr ▸ X.D.Er.r0_pos
  exact ⟨V, hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.isIntegralOverIdeal_of_graded 𝒜 κ.r0 hr0 hw hw0 _ hJ _ hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.quotientMap_of_gradedChartsOfNormalization {p : ℕ} [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedChartsOfNormalization.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientMapExists.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.quotientMap_of_powCenterIntegralOverClosure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.powCenterIntegralOverClosure_of_gradedCharts hN)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedIntegrality

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.eq_closedPoint_of_isClosed {R : Type u} [CommRing R] [IsLocalRing R] (x : Spec (CommRingCat.of R))
    (hx : IsClosed ({x} : Set (Spec (CommRingCat.of R)))) : x = IsLocalRing.closedPoint R := by
  have h := IsLocalRing.specializes_closedPoint x
  exact (Set.mem_singleton_iff.mp (h.mem_closed hx (Set.mem_singleton x))).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp {R : Type u} [CommRing R] {I J K : Ideal R} (h₁ : I = J) (h₂ : J = K) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h₂).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h₁).toRingHom) =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h₁.trans h₂)).toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.sameUntiltPoint_trans {V : Scheme.{u}} {χ₁ χ₂ χ₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j₁ : χ₁.S →+* WittVector p O}
    {j₂ : χ₂.S →+* WittVector p O} {j₃ : χ₃.S →+* WittVector p O} (H₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂)
    (H₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₃ j₂ j₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₃ j₁ j₃ := by
  obtain ⟨h₁, e₁⟩ := H₁
  obtain ⟨h₂, e₂⟩ := H₂
  refine ⟨h₁.trans h₂, ?_⟩
  rw [← e₂, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp h₁ h₂, Category.assoc, e₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.imagePoint_closedPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V B : Scheme.{u}} (ρ : V ⟶ B) {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p}
    {χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p} {j : χ.S →+* WittVector p O} {jB : χB.S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hjB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ j χB jB) :
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjB.2
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base (IsLocalRing.closedPoint _) = ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base (IsLocalRing.closedPoint _)) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjB.2
  obtain ⟨h, e⟩ := h
  have hcp : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom)).base (IsLocalRing.closedPoint _) =
      IsLocalRing.closedPoint _ := by
    refine PrimeSpectrum.ext ?_
    ext y
    show (Ideal.quotEquivOfEq h).toRingHom y ∈ IsLocalRing.maximalIdeal _ ↔ y ∈ IsLocalRing.maximalIdeal _
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (MulEquiv.isUnit_map (Ideal.quotEquivOfEq h).toMulEquiv)
  rw [← e]
  exact congrArg (fun x => ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x)) hcp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.exists_common_center_of_move (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB)
    {χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p} {j : χ.S →+* WittVector p O} {j' : χ'.S →+* WittVector p O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j') (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs Bs.X (𝟙 Bs.X.V) χ j χ' j') :
    ∃ w : Bs.X.V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (𝟙 Bs.X.V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (𝟙 Bs.X.V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') w := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj'.2
  obtain ⟨χB, LB, γB, jB, jB', -, -, hjB, hjB', hI, hI', hSC, -⟩ := hM
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjB.2
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hjB'.2
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.imagePoint_closedPoint Vp _ hj hjB hI
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.imagePoint_closedPoint Vp _ hj' hjB' hI'
  have e3 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB).base (IsLocalRing.closedPoint _) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χB jB').base (IsLocalRing.closedPoint _) := by
    exact congrArg χB.c.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.specMap_closedPoint_eq_of_sameCentre Vp hAC χB jB jB' hjB hjB' hSC)
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base (IsLocalRing.closedPoint _),
    ⟨_, Category.comp_id _, fun x hx => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.eq_closedPoint_of_isClosed x hx]⟩, ⟨_, Category.comp_id _, fun x hx => ?_⟩⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.eq_closedPoint_of_isClosed x hx]
  have := e2.symm.trans (e3.symm.trans e1)
  simpa using this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints

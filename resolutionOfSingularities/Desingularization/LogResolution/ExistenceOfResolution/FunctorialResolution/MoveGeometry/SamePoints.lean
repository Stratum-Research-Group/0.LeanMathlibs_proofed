import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.quotEquivOfEq_comp {R : Type u} [CommRing R] {I J K : Ideal R} (h₁ : I = J) (h₂ : J = K) :
    (Ideal.quotEquivOfEq h₂).toRingHom.comp (Ideal.quotEquivOfEq h₁).toRingHom =
      (Ideal.quotEquivOfEq (h₁.trans h₂)).toRingHom := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp {R : Type u} [CommRing R] {I J K : Ideal R} (h₁ : I = J) (h₂ : J = K) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h₂).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h₁).toRingHom) =
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (h₁.trans h₂)).toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.quotEquivOfEq_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ ↔ ∃ h : Ideal.span {j₁ (χ₁.C.equation p)} = Ideal.span {j₂ (χ₂.C.equation p)},
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₂ j₂ :=
  Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans {V : Scheme.{u}} {χ₁ χ₂ χ₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j₁ : χ₁.S →+* WittVector p O}
    {j₂ : χ₂.S →+* WittVector p O} {j₃ : χ₃.S →+* WittVector p O} (H₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) (H₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₃ j₂ j₃) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₃ j₁ j₃ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff] at H₁ H₂ ⊢
  obtain ⟨h₁, e₁⟩ := H₁
  obtain ⟨h₂, e₂⟩ := H₂
  refine ⟨h₁.trans h₂, ?_⟩
  rw [← e₂, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp h₁ h₂, Category.assoc, e₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isImagePoint_of_isSamePoint {V B : Scheme.{u}} (ρ : V ⟶ B) {χQ χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {jQ : χQ.S →+* WittVector p O}
    {jq : χ.S →+* WittVector p O} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χQ χ jQ jq) {χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p} {jB : χB.S →+* WittVector p O}
    (hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χQ jQ χB jB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ jq χB jB := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff] at hs
  obtain ⟨h₁, e₁⟩ := hs
  obtain ⟨h₂, e₂⟩ := hi
  refine ⟨h₁.symm.trans h₂, ?_⟩
  rw [← e₂, ← e₁]
  simp only [Category.assoc]
  rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.spec_quotEquivOfEq_comp h₁ (h₁.symm.trans h₂)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.move_of_isSamePoint_right (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    {χ χQ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {j : χ.S →+* WittVector p O} {jQ : χQ.S →+* WittVector p O} {jq : χ'.S →+* WittVector p O}
    (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χQ jQ) (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χQ χ' jQ jq) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ' jq := by
  obtain ⟨χB, LB, γB, jB, jB', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  exact ⟨χB, LB, γB, jB, jB', h1, h2, h3, h4, h5, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isImagePoint_of_isSamePoint ρ hs h6, h7, h8⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints

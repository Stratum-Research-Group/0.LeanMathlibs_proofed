import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.StrictChartReading
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isClosed_singleton_of_specializes {X : Scheme.{u}} {x : X} (hsp : ∀ y, y ⤳ x) : IsClosed ({x} : Set X) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  rw [← specializes_iff_mem_closure] at hy
  exact Set.mem_singleton_iff.mpr ((hy.antisymm (hsp y)).eq).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.read_on_strict_chart {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V)) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ)
    (hoi : IsOpenImmersion χ.c) {j : χ.S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    {χQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {LQ : Fin s → Finset (Fin χQ.n)} {γQ : Fin χQ.n → ℕ} (hQ : χQ.IsStrictWithColours X LQ γQ)
    {jQ : χQ.S →+* WittVector p O} (hjQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χQ jQ) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χQ jQ) :
    ∃ jq : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ jq ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χQ χ jQ jq ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χ j χ jq := by
  have := hoi
  obtain ⟨w, ⟨P', hP', hPw⟩, ⟨Q', hQ', hQw⟩, -⟩ :=
    hV O Vp hAC hSF χ L γ hχ χQ LQ γQ hQ j jQ hj hjQ hm
  rw [Category.comp_id] at hP' hQ'
  subst hP' hQ'
  obtain ⟨xP, hspP, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hχ) j hj
  obtain ⟨xQ, hspQ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χQ X.π X.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hQ) jQ hjQ
  have hx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χQ jQ).base xQ ∈ Set.range χ.c.base := by
    rw [hQw xQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isClosed_singleton_of_specializes hspQ), ← hPw xP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isClosed_singleton_of_specializes hspP)]
    exact ⟨_, rfl⟩
  obtain ⟨jq, hjq, hsq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF X.π X.B χQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hQ) jQ hjQ xQ hspQ χ hx
    hχ.2.2.2.2.1
  have hsq' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ χQ jq jQ hsq
  exact ⟨jq, hjq, hsq', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.move_of_isSamePoint_right Vp hm hsq'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.StrictChartReading

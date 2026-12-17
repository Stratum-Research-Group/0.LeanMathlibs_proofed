import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.ModelIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TubePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.ChartModelExistenceAndBaseMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOffSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.BaseCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.compatible_id {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M (𝟙 S) := by
  intro x a
  rw [Scheme.Hom.stalkMap_id]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.realizes_base_chart {p : ℕ} [Fact p.Prime] {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V)
    (UB : Bs.X.V.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleBaseModel Bs X ρ UB MB MV B)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p) (LB : Fin sB → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ) (hχB : χB.IsStrictWithColours Bs.X LB γB)
    (hoiB : IsOpenImmersion χB.c) (hrB : Set.range χB.c.base ⊆ (UB : Set Bs.X.V)) (x0 : (UB : Scheme.{u}))
    (hx0 : UB.ι.base x0 ∈ Set.range χB.c.base) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (hQ : Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := Vp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q (MB.point x0)) :
    ∃ jB : χB.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χB jB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MB Q χB jB := by
  have := hoiB
  haveI : IsIntegral ((𝟙 Bs.X.V) ⁻¹ᵁ UB) := ‹IsIntegral UB›
  let MB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel ((𝟙 Bs.X.V) ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf := MB
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MB' (𝟙 Bs.X.V ∣_ UB) := by
    rw [morphismRestrict_id]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.compatible_id MB'
  obtain ⟨hcl, -, hFX, hFπ, hN, hp⟩ := hPk
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleBaseModel Bs Bs.X (𝟙 Bs.X.V) UB MB MB' B := ⟨hcl, hC, hFX, hFπ, hN, hp⟩
  have hO := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself_move_closed.{u} p sB Bs).1
  have hCl := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself_move_closed.{u} p sB Bs).2.1
  have himg : ((χB.c ''ᵁ ⊤ : Bs.X.V.Opens) : Set Bs.X.V) = Set.range χB.c.base := by
    rw [Scheme.Hom.image_top_eq_opensRange]; rfl
  have hle : χB.c ''ᵁ ⊤ ≤ (𝟙 Bs.X.V) ⁻¹ᵁ UB := fun w hw => hrB (himg ▸ hw)
  have hx0' : x0 ∈ ((𝟙 Bs.X.V) ⁻¹ᵁ UB).ι ⁻¹ᵁ (χB.c ''ᵁ ⊤) := by
    show UB.ι.base x0 ∈ ((χB.c ''ᵁ ⊤ : Bs.X.V.Opens) : Set Bs.X.V)
    rw [himg]; exact hx0
  have hgen : genericPoint ((𝟙 Bs.X.V) ⁻¹ᵁ UB) ∈ ((𝟙 Bs.X.V) ⁻¹ᵁ UB).ι ⁻¹ᵁ (χB.c ''ᵁ ⊤) :=
    ((genericPoint_spec ((𝟙 Bs.X.V) ⁻¹ᵁ UB : Scheme.{u})).mem_open_set_iff
      (TopologicalSpace.Opens.isOpen _)).mpr ⟨x0, trivial, hx0'⟩
  obtain ⟨j, hj, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_chart_lift_of_centered_point p sB Bs sB Bs.X (𝟙 Bs.X.V) hO hCl UB Kf MB MB' B hK (MB'.point x0) ⟨x0, rfl⟩ χB LB γB
    hoiB hle hgen hχB (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.model_germ_generic_mem MB' _ x0 hx0' hgen _) O Vp hAC hSF Q hQ hc
  exact ⟨j, hj, hr⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltTubeMoves.BaseCharts

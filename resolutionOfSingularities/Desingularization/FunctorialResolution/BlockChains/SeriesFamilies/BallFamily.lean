import Desingularization.SemistableReduction.SeriesFamilies.BallFamily
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentationCharts
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsBallFamily_of_taylorBall (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hNormBlowupChartDescription : NormalizedBlowupChartDescription k) (hLogChartBallPresentation : LogChartBallPresentationProperties k) (hSA : CoeffSpanProperties k)
    (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hBA : CarrierOfBall k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily k := by
  intro A B i T N s V C c J' h H
  have hv := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPureTranscendentalBasis_of_isOneVariableCube h.cube
  choose A' p hzA' hA'c hA'X hT hAlg hGrp hR₁ hP using
    fun (z : C.X) => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.exists_chart_ballPresentation_of_mem h hB hVar hCoherentIdealProperties hNormBlowupChartDescription hLogChartBallPresentation hSA hCF hGC hBA H z.2
  obtain ⟨S, hSfin, hScov⟩ := hVar.subcover (fun z : C.X => Desingularization.LogRegularModels.spec (A' z)) C.var
    (fun z => ⟨hA'X z, fun R hR => ⟨A' z, hA'c z, hR, subset_rfl⟩⟩)
  have := hSfin.to_subtype
  let eqv := Finite.equivFin S
  let idx : Fin (Nat.card S) → C.X := fun l => (eqv.symm l).1
  have hcompat : ∀ l l', ∀ R ∈ Desingularization.LogRegularModels.spec (A' (idx l)) ∩ Desingularization.LogRegularModels.spec (A' (idx l')), (p (idx l)).T = (p (idx l')).T ∧
      ∃ cc, IsReparametrization R cc ∧ ∀ f, (p (idx l')).τ f = subst cc ((p (idx l)).τ f) := by
    intro l l' R ⟨hRl, hRl'⟩
    refine ⟨(hT _).trans (hT _).symm, ?_⟩
    have hRX := hA'X _ hRl
    obtain ⟨y', hy', hdom'⟩ := h.ov R hRX
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ R hRl y' hy' hdom'
    obtain ⟨σ', _, x', ε', τ₀', e', hL', hb'⟩ := hP _ R hRl' y' hy' hdom'
    exact hLogChartBallPresentation.rel i T A.uniformizerIdeal y' R x ε τ₀ x' ε' τ₀' _ _ e e' hv hL hL' hb hb' hdom'.1 (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.adjoinedVar_mem h hCF hRX)
  let m : PresentationFamily C.X :=
    { ι := Fin (Nat.card S), fin := inferInstance, A := fun l => A' (idx l), p := fun l => p (idx l),
      chart := fun l => ⟨hA'c _, hA'X _, hAlg _, hGrp _⟩,
      cover := by
        intro R hR
        have hR' : R ∈ ⋃ z, Desingularization.LogRegularModels.spec (A' z) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hzA' _⟩
        rw [hScov] at hR'
        obtain ⟨z, hzS, hRz⟩ := Set.mem_iUnion₂.1 hR'
        refine ⟨eqv ⟨z, hzS⟩, ?_⟩
        show R ∈ Desingularization.LogRegularModels.spec (A' (eqv.symm (eqv ⟨z, hzS⟩)).1)
        rw [eqv.symm_apply_apply]; exact hRz,
      compat := hcompat }
  refine ⟨m, fun l => hT _, ?_⟩
  intro z hz q hq
  obtain ⟨l, rfl, R₀, hR₀, hdomz⟩ := hq
  have hzl : z ∈ Desingularization.LogRegularModels.spec (A' (idx l)) := by
    have := hVar.dom_eq C.var hz (hA'X _ hR₀) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isLocalSubalgebra_of_mem_space hB hVar hz) ⟨le_rfl, subset_rfl⟩ hdomz
    rw [this]; exact hR₀
  refine ⟨⟨hR₁ _, ?_⟩, fun y hy hdom => hP _ z hzl y hy hdom⟩
  obtain ⟨y', hy', hdom'⟩ := h.ov z hz
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ z hzl y' hy' hdom'
  obtain ⟨hPt, hπ, hne⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPoint_uniformizerIdeal_le_and_ne_zero h hCoherentIdealProperties hy'
  obtain ⟨p'', hbp, cc, hcc, heq⟩ := exists_isReparametrization_isBallPresentation hLogChartBallPresentation i hv A.uniformizerIdeal (h.good y' hy') hPt hπ hne hdom'.1
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.adjoinedVar_mem h hCF hz) hL hb
  exact ⟨y', hy', hdom', p'', hbp, cc, hcc, heq⟩
end Desingularization.SemistableReduction.BallFamilies

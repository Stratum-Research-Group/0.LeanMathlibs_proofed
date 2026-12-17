import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AffineChartBalls
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_family_of_balls (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hBallTranslationProperties : BallTranslationProperties k) (hSA : PowerSeriesMapProperties k)
    (hCF : CubeProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hBA : BallCarrier k) : ExistsBallFamily k := by
  intro A B i T N s V C c J' h H
  have hv := isAlgIndepGenerators_of_cube h.cube
  choose A' p hzA' hA'c hA'X hT hAlg hGrp hR₁ hP using
    fun (z : C.X) => exists_affineChart_isBallInLogCoords h hB hVar hIdealSheafProperties hNormalizedBlowupProperties hBallTranslationProperties hSA hCF hGC hBA H z.2
  obtain ⟨S, hSfin, hScov⟩ := hVar.subcover (fun z : C.X => spec (A' z)) C.var
    (fun z => ⟨hA'X z, fun R hR => ⟨A' z, hA'c z, hR, subset_rfl⟩⟩)
  have := hSfin.to_subtype
  let eqv := Finite.equivFin S
  let idx : Fin (Nat.card S) → C.X := fun l => (eqv.symm l).1
  have hcompat : ∀ l l', ∀ R ∈ spec (A' (idx l)) ∩ spec (A' (idx l')), (p (idx l)).T = (p (idx l')).T ∧
      ∃ cc, IsReparametrization R cc ∧ ∀ f, (p (idx l')).τ f = subst cc ((p (idx l)).τ f) := by
    intro l l' R ⟨hRl, hRl'⟩
    refine ⟨(hT _).trans (hT _).symm, ?_⟩
    have hRX := hA'X _ hRl
    obtain ⟨y', hy', hdom'⟩ := h.ov R hRX
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ R hRl y' hy' hdom'
    obtain ⟨σ', _, x', ε', τ₀', e', hL', hb'⟩ := hP _ R hRl' y' hy' hdom'
    exact hBallTranslationProperties.rel i T A.boundaryIdeal y' R x ε τ₀ x' ε' τ₀' _ _ e e' hv hL hL' hb hb' hdom'.1 (T_mem_of_mem_space h hCF hRX)
  let m : PresentationFamily C.X :=
    { ι := Fin (Nat.card S), fin := inferInstance, A := fun l => A' (idx l), p := fun l => p (idx l),
      chart := fun l => ⟨hA'c _, hA'X _, hAlg _, hGrp _⟩,
      cover := by
        intro R hR
        have hR' : R ∈ ⋃ z, spec (A' z) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hzA' _⟩
        rw [hScov] at hR'
        obtain ⟨z, hzS, hRz⟩ := Set.mem_iUnion₂.1 hR'
        refine ⟨eqv ⟨z, hzS⟩, ?_⟩
        show R ∈ spec (A' (eqv.symm (eqv ⟨z, hzS⟩)).1)
        rw [eqv.symm_apply_apply]; exact hRz,
      compat := hcompat }
  refine ⟨m, fun l => hT _, ?_⟩
  intro z hz q hq
  obtain ⟨l, rfl, R₀, hR₀, hdomz⟩ := hq
  have hzl : z ∈ spec (A' (idx l)) := by
    have := hVar.dom_eq C.var hz (hA'X _ hR₀) (isLocalSubalgebra_of_mem_space hB hVar hz) ⟨le_rfl, subset_rfl⟩ hdomz
    rw [this]; exact hR₀
  refine ⟨⟨hR₁ _, ?_⟩, fun y hy hdom => hP _ z hzl y hy hdom⟩
  obtain ⟨y', hy', hdom'⟩ := h.ov z hz
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ z hzl y' hy' hdom'
  obtain ⟨hPt, hπ, hne⟩ := isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hy'
  obtain ⟨p'', hbp, cc, hcc, heq⟩ := exists_isBallPresentation_isReparametrization hBallTranslationProperties i hv A.boundaryIdeal (h.good y' hy') hPt hπ hne hdom'.1
    (T_mem_of_mem_space h hCF hz) hL hb
  exact ⟨y', hy', hdom', p'', hbp, cc, hcc, heq⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

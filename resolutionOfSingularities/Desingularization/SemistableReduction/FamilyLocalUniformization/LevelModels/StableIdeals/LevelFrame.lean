import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelModel
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LevelFrame {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) where
  F : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField A.j
  hπ : F.π = Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer
  gr : ∀ (l : Fin A.j → ℤ) (x : L.formField), x ∈ F.G.pc l ↔ L.incl x ∈ A.F.G.pc l
  t : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField
  isTor : Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F.G t
  tor : _root_.Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L A.c.tor t
  spr : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L A.variety
  𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField
  sp : spr.IsLogRegularOffSpecialFiber ∧ Desingularization.LogRegularModels.IsCoherentIdeal spr.𝒳 𝔰 ∧ Desingularization.LogRegularModels.IsCosupportedIn spr.𝒳 𝔰 L.uniformizerIdeal ∧
    _root_.Desingularization.SemistableReduction.LevelSubrings.IsIdealForm spr (fun R => (R : Set A.K)) 𝔰 ∧ F.X = Desingularization.LogRegularModels.normalizedBlowup spr.𝒳 𝔰

def ExistsLevelFrame {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    A.IsStableIdeal (fun R => (R : Set A.K)) ∧ Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L)

def ExistsLevelChain {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) →
      ∃ (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain D.F D.F.X) (_ : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer D.F),
        c.tor = D.t ∧
        (c.tor.τ L.formUniformizer = C L.formUniformizer ∧ ∀ m ∈ c.M, ∀ i, (m.p i).τ L.formUniformizer = C L.formUniformizer) ∧
        (∀ m ∈ c.M, ∀ R ∈ D.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits R → ∀ q ∈ m.presAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
          Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive (Desingularization.LogRegularModels.pullback D.F.X D.F.π) R L.formUniformizer (Desingularization.SemistableReduction.BallPresentations.composeList [c.tor, q])) ∧
        List.Forall₂ (fun (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.variety) (m' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily D.F.X) => ∀ S ∈ D.F.X, ∀ R₀ ∈ A.variety,
          Desingularization.LogRegularModels.Dominates S (L.comapSubalgebra R₀) → (∀ p' ∈ m'.presAt S, ∃ p ∈ m.presentationsAt R₀, _root_.Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') ∧ ∀ p ∈ m.presentationsAt R₀, ∃ p' ∈ m'.presAt S, _root_.Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p')
          A.c.M c.M

theorem existsLevelModel_of_existsLevelFrame_existsLevelChain {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelFrame g) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChain g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelModel g := by
  intro A hne
  obtain ⟨hst, hev⟩ := hF A hne
  obtain ⟨L₀, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1 hev (hC A hne)
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hD, hch⟩ := h L hL
  obtain ⟨D, c, pp, htor, fx, uv, lf⟩ := hch hD
  refine ⟨⟨A.j, D.F, c, pp, D.hπ, fx, uv⟩, ?_⟩
  exact { j_eq := rfl, st := hst, gr := fun l x => D.gr l x, tor := htor ▸ D.tor, sp := ⟨D.spr, D.𝔰, D.sp⟩, lifts := lf }

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

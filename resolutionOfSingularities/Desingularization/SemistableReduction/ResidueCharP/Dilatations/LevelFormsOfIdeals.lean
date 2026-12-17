import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

def NoMembersOfHorizontalPoint {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K), ξ ∈ A.variety → ξ ≠ ⊤ → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) → A.c.M = []

structure NormalizedClosureFrame {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) where
  K' : Type u
  [instFieldResidueField : Field K']
  [instAlgebraResidueField : Algebra g.Eb K']
  ρ : ξ →ₐ[g.vE.integer] K'
  F' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K' A.j
  c' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationChain F' F'.X
  pp : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F'
  y : Fin c → A.K
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsClosureRestriction A.F F' A.c c' ρ A.F.π
  ff : IsFunctionField g K'
  gen : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y
attribute [instance] NormalizedClosureFrame.instFieldResidueField NormalizedClosureFrame.instAlgebraResidueField

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

noncomputable def uniformizerIdeal (L₀ : DiscreteSubfieldOver g B) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation Ks :=
  fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap L₀.E Ks L₀.subfieldUniformizer}

def IsLogSmoothPoint (L₀ : DiscreteSubfieldOver g B) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks) (S : Subalgebra L₀.valuation.integer Ks) : Prop :=
  ∃ A', (∃ (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (z : Fin s → Ks),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ (m = 0 → r = 0) ∧
      (∃ h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks) ≤ A',
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)) A' h) ∧
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L₀.E) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)) ∧
    S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ X'

noncomputable def preimageUniformizerPowMulIntegralClosure (L₀ : DiscreteSubfieldOver g B) {Ks KT : Type u} [Field Ks] [Algebra L₀.E Ks] [Field KT] [Algebra L₀.E KT] (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks)
    {ξ : Subalgebra L₀.valuation.integer Ks} (ρ : ξ →ₐ[L₀.valuation.integer] KT) (𝔞 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation KT) (s₀ d : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L₀.valuation Ks :=
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.preimageIdeal Y ρ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (uniformizerIdeal L₀ KT) s₀) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow 𝔞 d)))
end

structure LevelData {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (L : FunctionFieldForm g A.K) where
  ok : IsAdmissibleLevel A L
  KT : Type u
  [instField : Field KT]
  [instAlgebra : Algebra L.E KT]
  ρs : L.restrictSubalgebra ξ →ₐ[L.valuation.integer] KT
  ys : Fin c → L.FormField
  as : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation KT
  ne : L.restrictSubalgebra ξ ≠ ⊤
  hor : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra ξ) L.uniformizerForm
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (L.restrictSubalgebra ξ) ρs
  gen : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys
  cut : ∀ R ∈ L.formSpace A.variety, R ≤ L.restrictSubalgebra ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R L.uniformizerForm → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates L.uniformizerIdeal (L.restrictSubalgebra ξ) R 0 c
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as
  pow : ∃ n : ℕ, ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs, algebraMap L.E KT L.subfieldUniformizer ^ n ∈ as T
  exists_eq_span_singleton_of_isGenericTranslate : ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as,
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) ρs ys)) T
  lg : ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as, algebraMap L.E KT L.subfieldUniformizer ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn T →
    IsLogSmoothPoint L.toDiscreteSubfieldOver (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) ρs) as) T
  keepCl : IsStrictlyStable A L (L.formSpace A.variety) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ))
  keepJ0 : ∀ s₀ d : ℕ, IsStrictlyStable A L (L.formSpace A.variety) (preimageUniformizerPowMulIntegralClosure L.toDiscreteSubfieldOver (L.formSpace A.variety) ρs as s₀ d)
attribute [instance] LevelData.instField LevelData.instAlgebra

structure LevelResidueField {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (L : FunctionFieldForm g A.K) where
  KT : Type u
  [instField : Field KT]
  [instAlgebra : Algebra L.E KT]
  ρs : L.restrictSubalgebra ξ →ₐ[L.valuation.integer] KT
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (L.restrictSubalgebra ξ) ρs
attribute [instance] LevelResidueField.instField LevelResidueField.instAlgebra

structure ResidueFieldForm {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedClosureFrame A ξ c) (L : FunctionFieldForm g A.K)
    (Rd : LevelResidueField A ξ L) where
  ι : Rd.KT →+* D.K'
  tie : ∀ x : L.restrictSubalgebra ξ, ι (Rd.ρs x) = D.ρ (L.restrictSubalgebraHom ξ x)
  compat : ∀ e : L.E, ι (algebraMap L.E Rd.KT e) = algebraMap g.Eb D.K' (e : g.Eb)
  fg : ∃ s : Finset Rd.KT, IntermediateField.adjoin L.E (s : Set Rd.KT) = ⊤
  ld : ∀ (n : ℕ) (f : Fin n → Rd.KT) (e : Fin n → g.Eb),
    ∑ i, algebraMap g.Eb D.K' (e i) * ι (f i) = 0 → (∃ i, e i ≠ 0) →
    ∃ e' : Fin n → g.Eb, (∀ i, e' i ∈ L.E) ∧ (∃ i, e' i ≠ 0) ∧ ∑ i, algebraMap g.Eb D.K' (e' i) * ι (f i) = 0
  gen : ∀ x : D.K', ∃ (n : ℕ) (e : Fin n → g.Eb) (f : Fin n → Rd.KT), x = ∑ i, algebraMap g.Eb D.K' (e i) * ι (f i)

@[reducible] def ResidueFieldForm.level {kk : Type u} [Field kk] {g : RankOneBase kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} {D : NormalizedClosureFrame A ξ c} {L : FunctionFieldForm g A.K}
    {Rd : LevelResidueField A ξ L} (Fm : ResidueFieldForm D L Rd) : FunctionFieldForm g D.K' :=
  { L.toDiscreteSubfieldOver with FormField := Rd.KT, instFieldFormField := Rd.instField, instAlgebraSubfieldFormField := Rd.instAlgebra, incl := Fm.ι, compat := Fm.compat, fg := Fm.fg, ld := Fm.ld, gen := Fm.gen }

end Desingularization.SemistableReduction.LevelIdeals

import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

def IsLogSmoothChartWith (L₀ : DiscreteSubfieldOver g B) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (A' : Subalgebra L₀.valuation.integer Ks) {r s m : ℕ}
    (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (z : Fin s → Ks) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ (m = 0 → r = 0) ∧
    (∃ h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks) ≤ A',
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)) A' h) ∧
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L₀.E) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)

def IsLogSmoothChart (L₀ : DiscreteSubfieldOver g B) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (A' : Subalgebra L₀.valuation.integer Ks) : Prop :=
  ∃ (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (z : Fin s → Ks), IsLogSmoothChartWith L₀ A' t e z

theorem isLogSmoothAt_iff_exists_isLogSmoothChart (L₀ : DiscreteSubfieldOver g B) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks) (S : Subalgebra L₀.valuation.integer Ks) :
    IsLogSmoothAt L₀ X' S ↔ ∃ A', IsLogSmoothChart L₀ A' ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ X' := Iff.rfl

abbrev uniformizerInField (L₀ : DiscreteSubfieldOver g B) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] : Ks := algebraMap L₀.E Ks L₀.subfieldUniformizer
end

def PolytopeMonoidFG {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (r m : ℕ) (t : Fin m → Fin r → g.Ebˣ), 0 < m →
    ∃ G : Finset (L₀.E × (Fin r → ℤ)), (∀ s ∈ G, s ∈ polytopeMonoid L₀ t ∧ s.1 ≠ 0) ∧ ∀ q ∈ polytopeMonoid L₀ t, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByIntegralConstantsAnd L₀.valuation G q

def LogSmoothChartIntegrallyClosed {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (z : Fin s → Ks), (m = 0 → r = 0) →
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L₀.E) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks) →
    IsIntegrallyClosed (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks))

def LogSmoothChartInGenericFiber {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L₀.valuation Ks) (S : Subalgebra L₀.valuation.integer Ks),
    IsLogSmoothAt L₀ X' S → IsUnitIn S (uniformizerInField L₀ Ks) → ∃ A', IsLogSmoothChart L₀ A' ∧ S ∈ spec A' ∧ spec A' ⊆ X' ∧ (uniformizerInField L₀ Ks)⁻¹ ∈ A'

def ExistsLiftOfPolytopeMonoid {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (r m : ℕ) (t : Fin m → Fin r → g.Ebˣ), 0 < m → ∃ N : ℕ,
    ∀ (Ks TargetResidueField : Type u) [Field Ks] [Algebra L₀.E Ks] [Field TargetResidueField] [Algebra L₀.E TargetResidueField] (eb : Fin r → TargetResidueFieldˣ) (ξ B A' : Subalgebra L₀.valuation.integer Ks) (ρ : ξ →ₐ[L₀.valuation.integer] TargetResidueField),
      IsLocalSubalgebra ξ → IsLocalSubalgebra B → B ≤ ξ → A' ≤ B → IsResidueMap ξ ρ → IsUnitIn ξ (uniformizerInField L₀ Ks) →
      (∀ q ∈ polytopeMonoid L₀ t, monomialTerm eb q ∈ residueImage ρ B) → residueImage ρ B ≤ residueImage ρ A' →
      (∀ z ∈ A', z ∈ nonunitsIn ξ → z / uniformizerInField L₀ Ks ^ N ∈ closureIdeal ξ B) →
      ∃ e : Fin r → Ksˣ, (∀ i, ∃ h : (e i : Ks) ∈ ξ, ρ ⟨e i, h⟩ = eb i) ∧ ∀ q ∈ polytopeMonoid L₀ t, monomialTerm e q ∈ B

def EtaleLiftOfLogSmoothChart {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (Ks TargetResidueField : Type u) [Field Ks] [Algebra L₀.E Ks] [Field TargetResidueField] [Algebra L₀.E TargetResidueField] (A'' : Subalgebra L₀.valuation.integer TargetResidueField) (r s m : ℕ)
    (t : Fin m → Fin r → g.Ebˣ) (eb : Fin r → TargetResidueFieldˣ) (zb : Fin s → TargetResidueField), IsLogSmoothChartWith L₀ A'' t eb zb → 0 < m →
    ∀ (ξ B C : Subalgebra L₀.valuation.integer Ks) (ρ : ξ →ₐ[L₀.valuation.integer] TargetResidueField) (c : ℕ) (y : Fin c → Ks) (e : Fin r → Ksˣ) (z : Fin s → Ks),
      IsLocalSubalgebra ξ → IsLocalSubalgebra B → B ≤ ξ → IsResidueMap ξ ρ → residueImage ρ B ∈ spec A'' → closureIdeal ξ B = span B (Set.range y) →
      Algebra.trdeg L₀.E Ks = (c : Cardinal.{u}) + Algebra.trdeg L₀.E TargetResidueField →
      (∀ i, ∃ h : (e i : Ks) ∈ ξ, ρ ⟨e i, h⟩ = eb i) → (∀ q ∈ polytopeMonoid L₀ t, monomialTerm e q ∈ B) →
      (∀ i, z i ∈ B ∧ ∃ h : z i ∈ ξ, ρ ⟨z i, h⟩ = zb i) → C.FG → IsFractionSubalgebra C → B ∈ spec C →
      Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation Ks → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc Ks) →
      Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation TargetResidueField → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc TargetResidueField) →
      ∃ A₁, IsLogSmoothChartWith L₀ A₁ t e (Fin.append z y) ∧ B ∈ spec A₁ ∧ spec A₁ ⊆ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization C)

def ExistsLiftOfLogSmoothChart {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (TargetResidueField : Type u) [Field TargetResidueField] [Algebra L₀.E TargetResidueField] (A'' : Subalgebra L₀.valuation.integer TargetResidueField), IsLogSmoothChart L₀ A'' →
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation TargetResidueField → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc TargetResidueField) → ∃ N : ℕ,
    ∀ (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] (ξ B A' C : Subalgebra L₀.valuation.integer Ks) (ρ : ξ →ₐ[L₀.valuation.integer] TargetResidueField) (c : ℕ) (y : Fin c → Ks),
      IsLocalSubalgebra ξ → IsLocalSubalgebra B → B ≤ ξ → A' ≤ B → IsResidueMap ξ ρ → IsUnitIn ξ (uniformizerInField L₀ Ks) → uniformizerInField L₀ Ks ∈ nonunitsIn B →
      residueImage ρ B ∈ spec A'' → residueImage ρ B ≤ residueImage ρ A' → closureIdeal ξ B = span B (Set.range y) →
      Algebra.trdeg L₀.E Ks = (c : Cardinal.{u}) + Algebra.trdeg L₀.E TargetResidueField →
      (∀ z ∈ A', z ∈ nonunitsIn ξ → z / uniformizerInField L₀ Ks ^ N ∈ closureIdeal ξ B) → C.FG → IsFractionSubalgebra C → B ∈ spec C →
      Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation Ks → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc Ks) →
      ∃ A₁, IsLogSmoothChart L₀ A₁ ∧ B ∈ spec A₁ ∧ spec A₁ ⊆ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization C)

def LogSmoothBlowupOnAffineChart {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (Ks TargetResidueField : Type u) [Field Ks] [Algebra L₀.E Ks] [Field TargetResidueField] [Algebra L₀.E TargetResidueField] (O ξ : Subalgebra L₀.valuation.integer Ks) (ρ : ξ →ₐ[L₀.valuation.integer] TargetResidueField)
    (c : ℕ) (y : Fin c → Ks) (φ : ξ) (S : Set TargetResidueField) (𝒜 : Set (Subalgebra L₀.valuation.integer TargetResidueField)),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O → ξ ∈ spec O → IsResidueMap ξ ρ → (φ : Ks) = uniformizerInField L₀ Ks → IsUnitIn ξ (φ : Ks) →
    (∀ R ∈ spec O, R ≤ ξ → IsUnitIn R (φ : Ks) → Desingularization.SemistableReduction.LevelIdeals.IsEtaleCutAt (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ Ks) Set.univ ξ R c) →
    S.Finite → S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) → ρ φ ∈ radical (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S →
    𝒜.Finite → (∀ A'' ∈ 𝒜, IsLogSmoothChart L₀ A'') →
    (∀ a ∈ S, a ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S a), ρ φ ∈ nonunitsIn T → ∃ A'' ∈ 𝒜, T ∈ spec A'') →
    IsMinimalGeneratingSystem ξ y → (∀ a ∈ S, a ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S a),
      ∃ g', g' ≠ 0 ∧ span T (mulInvSpan (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = span T {g'}) →
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation Ks → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc Ks) →
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation TargetResidueField → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc TargetResidueField) →
    ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ g' ≠ 0, ∀ R',
      let Js := weightedCenterIdeal (fun _ => preimageChartIntegralClosure O ρ φ S s d) (fun _ => Set.range (Fin.elim0 : Fin 0 → Ks)) (closureIdeal ξ) e (2 * e) O
      g' ∈ Js → R' ∈ spec (normalizedBlowupChart O Js g') → R' ≤ ξ → (φ : Ks) ∈ nonunitsIn R' → IsLogSmoothAt L₀ (spec (normalizedBlowupChart O Js g')) R'

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.GenericFiberExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.DiscreteAlgebraicBase
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.SectionsSubalgebraClosure
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

namespace NormalizedClosureChart

open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

noncomputable def chart {kk : Type u} [Field kk] (g : RankOneBase kk) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
    (φ : G.functionField →+* K) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) : Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (Set.range (sectionToField ψ φ U hU))

def normalizedClosure {kk : Type u} [Field kk] (g : RankOneBase kk) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
    (φ : G.functionField →+* K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K :=
  {R | ∃ (U : X₀.affineOpens) (hU : ψ (genericPoint G) ∈ (U : X₀.Opens)), R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (chart g ψ φ U hU))}

end NormalizedClosureChart

def HasComponentModelsFromCharts {kk : Type u} [Field kk] {O : Type u} [CommRing O] (g : RankOneBase kk)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (𝒜 : ∀ i, Set (Subalgebra g.vE.integer (K i))) (L : ∀ i, FunctionFieldFormOverFracField g (K i)) : Prop :=
  IsLocallyNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
  ∃ (q : Fin h → (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData)
    (_ : ∀ i, IsIntegral (q i).subscheme) (M : ∀ i, ValuedFunctionFieldModel (q i).subscheme (L i).valuation (L i).FormField)
    (κ : ∀ i, O' ≃+* (L i).valuation.integer),
    (⨅ i, q i) = ⊥ ∧
    (∀ i (y : O'), (((κ i y : (L i).valuation.integer) : (L i).E) : g.Eb) = j y) ∧
    (∀ i (y : O'), (M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y = algebraMap (L i).E (L i).FormField (κ i y : (L i).E)) ∧
    (∃ ϖ' : O', Irreducible ϖ' ∧ ∀ i, (M i).baseFunction ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ϖ' = (L i).uniformizerForm) ∧
    (∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), q l).comap (q i).subschemeι).support,
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((q i).subschemeι y) =
        IsLocalRing.closedPoint O') ∧
    (∀ i, ∀ x : (q i).subscheme, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      ((q i).subschemeι x) ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed ((M i).stalkSubalgebra x)) ∧
    ∀ i, ∀ x : (q i).subscheme, ∃ A ∈ 𝒜 i, (M i).stalkSubalgebra x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec ((L i).restrictSubalgebra A)

theorem isComponentDecomposition_of_hasComponentModels {kk : Type u} [Field kk] {O : Type u} [CommRing O] (g : RankOneBase kk)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (O' : Type u) [CommRing O'] [IsLocalRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (𝒜 : ∀ i, Set (Subalgebra g.vE.integer (K i))) (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L : ∀ i, FunctionFieldFormOverFracField g (K i))
    (hD : HasComponentModelsFromCharts g f O' j h K 𝒜 L)
    (hN : ∀ i, ∀ A ∈ 𝒜 i, ∀ T ∈ normalizationSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec ((L i).restrictSubalgebra A)), ∃ R ∈ X i, T = (L i).restrictSubalgebra R) :
    IsComponentDecompositionOfBaseChange g f O' j h K X L := by
  obtain ⟨hno, q, hint, M, κ, h1, h2, h3, h5, h6, h7, h8⟩ := hD
  refine ⟨hno, q, hint, M, κ, h1, h2, h3, h5, h6, h7, fun i T hT => ?_⟩
  obtain ⟨R, ⟨x, rfl⟩, hT1, hT2⟩ := hT
  obtain ⟨A, hA, hx⟩ := h8 i x
  obtain ⟨R, hR, rfl⟩ := hN i A hA T ⟨_, hx, hT1, hT2⟩
  exact ⟨R, hR, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals

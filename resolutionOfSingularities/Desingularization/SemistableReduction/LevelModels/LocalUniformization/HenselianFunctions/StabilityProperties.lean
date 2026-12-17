import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianLetterExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsProductChart : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∃ C' : ValuationChart (normValuation Ω) (adjoinParams K a), C'.R = productChartRing C a ∧ C'.HasParameters C.x C.y ∧ ∃ e : Fin C'.s ≃ Fin C.s ⊕ Fin N,
    ∀ l, C'.W l = Sum.elim C.W a (e l)

def ChartPointsExtendToHenselization : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : C.R ≤ S),
  (S : Set Ω) = localHenselization (normValuation Ω) C.R →
  (∀ π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint C.R ![] π → ∃! π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S ![] π' ∧ π'.comp (Subalgebra.inclusion h) = π) ∧
  (∀ π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S ![] π' → ∀ ρ' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S ![] ρ' → (∀ f : C.R, ‖ρ' ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ < 1) →
    ∀ f, ‖ρ' f - π' f‖ < 1) ∧
  ∀ z : S, ∃ (F : (C.R →+* Ω) → Ω) (z₀ : C.R), ‖(z : Ω) - z₀‖ < 1 ∧
    IsHenselianFunctionWithResidue (Ideal.span {f : C.R | ‖(f : Ω)‖ < 1}) F z₀ ∧ ∀ π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S ![] π' →
      F (π'.comp (Subalgebra.inclusion h) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) = π' z

def HenselianFunctionValuesMemHenselization : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (A : Type u) [CommRing A] (I : Ideal A)
  (F : (A →+* Ω) → Ω) (a₀ : A) (π : A →+* Ω), IsHenselianFunctionWithResidue I F a₀ → (∀ z, π z ∈ localHenselization (normValuation Ω) C.R) → (∀ z ∈ I, ‖π z‖ < 1) →
  F π ∈ localHenselization (normValuation Ω) C.R ∧ ∀ μ : Ω, μ ≠ 0 → (∀ z ∈ I, π z / μ ∈ localHenselization (normValuation Ω) C.R) → (F π - π a₀) / μ ∈ localHenselization (normValuation Ω) C.R

def PointsExtendToToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C C' : ValuationChart (normValuation Ω) K) (h : C.R ≤ C'.R), IsToricRefinement C C' →
  ∀ π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint C.R C.x π → ∃ π' : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π ∧
    (IsInUnitBall (normValuation Ω) C.R C.x π → IsInUnitBall (normValuation Ω) C'.R C'.x π')

def StabilityProperties : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) →
  (IsStable C a g ↔ IsStableUnder C a g) ∧ (∀ C', IsToricRefinement C C' → IsStable C a g → IsStable C' a g) ∧
  ∀ (M : ℕ) (c : Fin M → Ω) (g' : Ω ≃ₐ[k] Ω), 0 < N → IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 →
    (∀ f ∈ K, g' f = g f ∧ g'.symm f = g.symm f ∧ g f ∈ henselization (normValuation Ω) (adjoinParams K a) ∧ g.symm f ∈ henselization (normValuation Ω) (adjoinParams K a)) →
    (IsStable C (Fin.append a c) g' ↔ IsStable C a g)

def FamiliesExtendToGaussExtensions : Prop := IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) K.val a 1 →
  (∀ (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i) → IsGaussTuple (normValuation Ω) (adjoinParams K a).val b r →
    IsGaussTuple (normValuation Ω) (adjoinParams K b).val a 1 ∧
    (∀ Φ : ParameterFamily K a, ∃ Φ' : ParameterFamily (adjoinParams K b) a, (∀ f ∈ henselization (normValuation Ω) (adjoinParams K a), Φ'.g f = Φ.g f) ∧ (∀ i, Φ'.g (b i) = b i) ∧
      (Φ.HasGroupLaw → Φ'.HasGroupLaw) ∧ (Φ.ActsTriviallyOnGraded → Φ'.ActsTriviallyOnGraded)) ∧
    ∀ i, 0 < N → ∃ τ : ParameterFamily (adjoinParams K b) a, τ.IsTorusAction K b i ∧ τ.HasGroupLaw) ∧
  ∀ (M : ℕ) (c : Fin M → Ω), IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 → ∀ Φ : ParameterFamily K a,
    ∃ Φ' : ParameterFamily K (Fin.append a c), (∀ f ∈ henselization (normValuation Ω) (adjoinParams K a), Φ'.g f = Φ.g f) ∧ (Φ.HasGroupLaw → Φ'.HasGroupLaw) ∧
      (Φ.ActsTriviallyOnGraded → Φ'.ActsTriviallyOnGraded)

def LettersExtendToGaussExtension : Prop := IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (e : ℕ) (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e),
  (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖) →
  ∃ ℓ' : EntireLetter k (restrictValuation (normValuation Ω) (adjoinParams K a)) Ω e, ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, ℓ'.act P s (inclusion le_sup_left f) = ℓ.act (P.comp (inclusion le_sup_left)) s f) ∧
    ∀ i (f : adjoinParams K a), (f : Ω) = a i → ℓ'.act P s f = P f

def FamilyActsByLetters : Prop := IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Algebra.EssFiniteType k K →
  ∀ (Φ : ParameterFamily K a) (e : ℕ) (b : Bool), ∃ ℓ : EntireLetter k (restrictValuation (normValuation Ω) (adjoinParams K a)) Ω e,
    ∀ P s (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ f : adjoinParams K a, j f = P f) →
      ∀ f : adjoinParams K a, ℓ.act P s f = j ((if b then Φ.g else Φ.g.symm) f)

def TorusInvariantValuationIsGauss : Prop := ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω),
  Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 →
  (∀ i, ∃ Φ : ParameterFamily (adjoinParams K₀ T) a, Φ.IsTorusAction K₀ T i) →
  IsGaussTuple (normValuation Ω) K₀.val T (fun i => ‖T i‖₊) ∧ (HasMonomialLocalUniformization (normValuation Ω) K₀ → HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T))

def ExistsAtlasOfAllCharts : Prop := ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K →
  ∃ (𝒜 : ValuationAtlas k K (restrictValuation (normValuation Ω) K)) (e : 𝒜.ι ≃ ValuationChart (normValuation Ω) K), (∀ i, 𝒜.R i = chartSubring (e i)) ∧
    (∀ i x, x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (e i).x) ∧ ∀ i j, 𝒜.le i j ↔ (e i).IsRefinedBy (e j)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

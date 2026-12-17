import Desingularization.LogResolution.StableChartRefinement.ChartTower
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ExistsProductChart : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∃ C' : ValuationChart (normValuation Ω) (adjoinTuple K a), C'.R = centerSubalgebraSupAdjoin C a ∧ C'.HasParams C.x C.y ∧ (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧ ∃ e : Fin C'.s ≃ Fin C.s ⊕ Fin N,
    ∀ l, C'.W l = Sum.elim C.W a (e l)

def PointsExtendToHenselization : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κg → IsFull (normValuation Ω) K → ∀ (S : Subalgebra k Ω) (h : C.R ≤ S),
  (S : Set Ω) = localHenselization κg (normValuation Ω) C.R →
  (∀ π : C.R →ₐ[k] Ω, IsCentredPoint C.R ![] π → ∃! π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' ∧ π'.comp (Subalgebra.inclusion h) = π) ∧
  (∀ π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' → ∀ ρ' : S →ₐ[k] Ω, IsCentredPoint S ![] ρ' →
    ((∀ f : C.R, ‖ρ' ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ < 1) → ∀ f, ‖ρ' f - π' f‖ < 1) ∧
    ∀ θ : ℝ, (∀ f : C.R, ‖ρ' ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ ≤ θ) → ∀ f, ‖ρ' f - π' f‖ ≤ θ) ∧
  ∀ z : S, ∃ (F : (C.R →+* Ω) → Ω) (z₀ : C.R), ‖(z : Ω) - z₀‖ < 1 ∧
    IsPresentedFunctionWithResidue (groundSubalgebra κg C.R) (Ideal.span {f : C.R | ‖(f : Ω)‖ < 1}) F z₀ ∧ ∀ π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' →
      F (π'.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) = π' z

def HenselianFunctionValuesMemHenselization : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κg →
  ∀ (A : Type u) [CommRing A] (gA : Subring A) (I : Ideal A)
  (F : (A →+* Ω) → Ω) (a₀ : A) (π : A →+* Ω), IsPresentedFunctionWithResidue gA I F a₀ → (∀ z, π z ∈ localHenselization κg (normValuation Ω) C.R) → (∀ z ∈ I, ‖π z‖ < 1) →
  (IsGround gA → ∃ ι : gA →+* κg, Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : gA, ‖π c - (ι c : Ω)‖ ≤ ρ) →
  F π ∈ localHenselization κg (normValuation Ω) C.R ∧ ∀ μ : Ω, μ ≠ 0 → (∀ z ∈ I, π z / μ ∈ localHenselization κg (normValuation Ω) C.R) → (F π - π a₀) / μ ∈ localHenselization κg (normValuation Ω) C.R

def PointsExtendToToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C C' : ValuationChart (normValuation Ω) K) (h : C.R ≤ C'.R), IsToricRefinement C C' →
  ∀ π : C.R →ₐ[k] Ω, IsCentredPoint C.R C.x π → ∃ π' : C'.R →ₐ[k] Ω, IsCentredPoint C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π ∧
    (IsInUnitBall (normValuation Ω) C.R C.x π → IsInUnitBall (normValuation Ω) C'.R C'.x π')

def StabilityProperties : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κg → ∀ (N : ℕ) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → IsUniformlyNearId κg g →
  (MapsCenterToHenselization κg C a g ↔ IsStableAt κg C a g) ∧ (∀ C', IsToricRefinement C C' → MapsCenterToHenselization κg C a g → MapsCenterToHenselization κg C' a g) ∧
  ∀ (M : ℕ) (c : Fin M → Ω) (g' : Ω ≃ₐ[k] Ω), 0 < N → IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 →
    (∀ f ∈ K, g' f = g f ∧ g'.symm f = g.symm f ∧ g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) ∧ g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a)) →
    (MapsCenterToHenselization κg C (Fin.append a c) g' ↔ MapsCenterToHenselization κg C a g)

def FamiliesExtend : Prop := ∀ κg : Subfield Ω, IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), IsSmallFiniteTypeOverGround κg K →
  IsGaussTuple (normValuation Ω) K.val a 1 →
  (∀ (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i) → IsGaussTuple (normValuation Ω) (adjoinTuple K a).val b r →
    IsGaussTuple (normValuation Ω) (adjoinTuple K b).val a 1 ∧
    (∀ Φ : AutomorphismFamily κg K a, ∃ Φ' : AutomorphismFamily κg (adjoinTuple K b) a, (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) ∧ (∀ i, Φ'.g (b i) = b i) ∧
      (Φ.HasGroupLaw → Φ'.HasGroupLaw) ∧ (Φ.IsResiduallyTrivial → Φ'.IsResiduallyTrivial)) ∧
    ∀ i, 0 < N → ∃ τ : AutomorphismFamily κg (adjoinTuple K b) a, τ.IsTorusAction K b i ∧ τ.HasGroupLaw) ∧
  ∀ (M : ℕ) (c : Fin M → Ω), IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 → ∀ Φ : AutomorphismFamily κg K a,
    ∃ Φ' : AutomorphismFamily κg K (Fin.append a c), (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) ∧ (Φ.HasGroupLaw → Φ'.HasGroupLaw) ∧
      (Φ.IsResiduallyTrivial → Φ'.IsResiduallyTrivial)

def LetterExtendsToAdjoin : Prop := ∀ κg : Subfield Ω, IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), IsSmallFiniteTypeOverGround κg K →
  IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (e : ℕ) (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e),
  (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖) → ℓ.gr = groundComapSubfield κg K →
  ∃ ℓ' : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) Ω e, ℓ'.gr = groundComapSubfield κg (adjoinTuple K a) ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, ℓ'.act P s (inclusion le_sup_left f) = ℓ.act (P.comp (inclusion le_sup_left)) s f) ∧
    ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f

def FamilyDefinesLetter : Prop := ∀ κg : Subfield Ω, IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (Φ : AutomorphismFamily κg K a) (e : ℕ) (b : Bool), ∃ ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) Ω e, ℓ.gr = groundComapSubfield κg (adjoinTuple K a) ∧
    ∀ P s (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ f : adjoinTuple K a, j f = P f) →
      ∀ f : adjoinTuple K a, ℓ.act P s f = j ((if b then Φ.g else Φ.g.symm) f)

def TorusInvariantIsGaussExtension : Prop := ∀ κg : Subfield Ω, ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω),
  IsSmallFiniteTypeOverGround κg K₀ → AlgebraicIndependent K₀ T → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 →
  (∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple K₀ T) a, Φ.IsTorusAction K₀ T i) →
  IsGaussTuple (normValuation Ω) K₀.val T (fun i => ‖T i‖₊) ∧ (HasLocalMonomialization κg (normValuation Ω) K₀ → HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T))

def ExistsAtlasOfAllCharts : Prop := ∀ κg : Subfield Ω, ∀ (K : IntermediateField k Ω), IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K → IsFull (normValuation Ω) K →
  ∃ (𝒜 : ChartAtlas k K (Desingularization.restrict (normValuation Ω) K)) (e : 𝒜.ι ≃ {C : ValuationChart (normValuation Ω) K // C.IsCenterOfFiniteType κg}), 𝒜.gr = groundComapSubfield κg K ∧ (∀ i, 𝒜.R i = centerSubring (e i).1) ∧
    (∀ i x, x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (e i).1.x) ∧ ∀ i j, 𝒜.le i j ↔ (e i).1.IsDominatedBy (e j).1

end Desingularization.LogResolution.PushedBall

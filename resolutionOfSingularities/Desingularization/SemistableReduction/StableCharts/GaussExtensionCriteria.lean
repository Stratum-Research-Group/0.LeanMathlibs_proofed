import Desingularization.SemistableReduction.StableCharts.MonomialActionExtensions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsProductChart : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∃ C' : MonomialChart (normValuation Ω) (adjoinTuple K a), C'.R = productChartRing C a ∧ C'.HasParameters C.x C.y ∧ ∃ e : Fin C'.s ≃ Fin C.s ⊕ Fin N,
    ∀ l, C'.W l = Sum.elim C.W a (e l)

def PointsExtendToHenselization : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) (S : Subalgebra k Ω) (h : C.R ≤ S),
  (S : Set Ω) = localHenselization (normValuation Ω) C.R →
  (∀ π : C.R →ₐ[k] Ω, IsCentredPoint C.R ![] π → ∃! π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' ∧ π'.comp (Subalgebra.inclusion h) = π) ∧
  (∀ π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' → ∀ ρ' : S →ₐ[k] Ω, IsCentredPoint S ![] ρ' → (∀ f : C.R, ‖ρ' ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ < 1) →
    ∀ f, ‖ρ' f - π' f‖ < 1) ∧
  ∀ z : S, ∃ (F : (C.R →+* Ω) → Ω) (z₀ : C.R), ‖(z : Ω) - z₀‖ < 1 ∧
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Ideal.span {f : C.R | ‖(f : Ω)‖ < 1}) F z₀ ∧ ∀ π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' →
      F (π'.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω) = π' z

def HenselianValuesMemHenselization : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) (A : Type u) [CommRing A] (I : Ideal A)
  (F : (A →+* Ω) → Ω) (a₀ : A) (π : A →+* Ω), Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I F a₀ → (∀ z, π z ∈ localHenselization (normValuation Ω) C.R) → (∀ z ∈ I, ‖π z‖ < 1) →
  F π ∈ localHenselization (normValuation Ω) C.R ∧ ∀ μ : Ω, μ ≠ 0 → (∀ z ∈ I, π z / μ ∈ localHenselization (normValuation Ω) C.R) → (F π - π a₀) / μ ∈ localHenselization (normValuation Ω) C.R

def PointsExtendToToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C C' : MonomialChart (normValuation Ω) K) (h : C.R ≤ C'.R), IsToricRefinement C C' →
  ∀ π : C.R →ₐ[k] Ω, IsCentredPoint C.R C.x π → ∃ π' : C'.R →ₐ[k] Ω, IsCentredPoint C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π ∧
    (InUnitBall (normValuation Ω) C.R C.x π → InUnitBall (normValuation Ω) C'.R C'.x π')

def StabilityCriteriaHold : Prop := ∀ (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) →
  (IsStableInHenselization C a g ↔ StableAt C a g) ∧ (∀ C', IsToricRefinement C C' → IsStableInHenselization C a g → IsStableInHenselization C' a g) ∧
  ∀ (M : ℕ) (c : Fin M → Ω) (g' : Ω ≃ₐ[k] Ω), 0 < N → IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 →
    (∀ f ∈ K, g' f = g f ∧ g'.symm f = g.symm f ∧ g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) ∧ g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a)) →
    (IsStableInHenselization C (Fin.append a c) g' ↔ IsStableInHenselization C a g)

def FamiliesExtendToGaussExtensions : Prop := LargeField k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) K.val a 1 →
  (∀ (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i) → IsGaussTuple (normValuation Ω) (adjoinTuple K a).val b r →
    IsGaussTuple (normValuation Ω) (adjoinTuple K b).val a 1 ∧
    (∀ Φ : IsometricFamily K a, ∃ Φ' : IsometricFamily (adjoinTuple K b) a, (∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) ∧ (∀ i, Φ'.g (b i) = b i) ∧
      (Φ.IsGroupLaw → Φ'.IsGroupLaw) ∧ (Φ.IsGradedTrivial → Φ'.IsGradedTrivial)) ∧
    ∀ i, 0 < N → ∃ τ : IsometricFamily (adjoinTuple K b) a, τ.IsTorus K b i ∧ τ.IsGroupLaw) ∧
  ∀ (M : ℕ) (c : Fin M → Ω), IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 → ∀ Φ : IsometricFamily K a,
    ∃ Φ' : IsometricFamily K (Fin.append a c), (∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) ∧ (Φ.IsGroupLaw → Φ'.IsGroupLaw) ∧
      (Φ.IsGradedTrivial → Φ'.IsGradedTrivial)

def ActionsExtendToGaussExtension : Prop := LargeField k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Algebra.EssFiniteType k K →
  IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (e : ℕ) (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e),
  (∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖) →
  ∃ ℓ' : HenselianPointAction k (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) Ω e, ∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, ℓ'.act P s (inclusion le_sup_left f) = ℓ.act (P.comp (inclusion le_sup_left)) s f) ∧
    ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f

def ExistsActionOfFamily : Prop := LargeField k Ω → ∀ (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Algebra.EssFiniteType k K →
  ∀ (Φ : IsometricFamily K a) (e : ℕ) (b : Bool), ∃ ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) Ω e,
    ∀ P s (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ f : adjoinTuple K a, j f = P f) →
      ∀ f : adjoinTuple K a, ℓ.act P s f = j ((if b then Φ.g else Φ.g.symm) f)

def TorusInvariantGaussAndLocalMonomialization : Prop := ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω),
  Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 →
  (∀ i, ∃ Φ : IsometricFamily (adjoinTuple K₀ T) a, Φ.IsTorus K₀ T i) →
  IsGaussTuple (normValuation Ω) K₀.val T (fun i => ‖T i‖₊) ∧ (HasLocalMonomialization (normValuation Ω) K₀ → HasLocalMonomialization (normValuation Ω) (adjoinTuple K₀ T))

def ExistsAtlasOfAllCharts : Prop := ∀ (K : IntermediateField k Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) → HasLocalMonomialization (normValuation Ω) K →
  ∃ (𝒜 : Atlas k K (Desingularization.restrict (normValuation Ω) K)) (e : 𝒜.ι ≃ MonomialChart (normValuation Ω) K), (∀ i, 𝒜.R i = chartSubring (e i)) ∧
    (∀ i x, x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (e i).x) ∧ ∀ i j, 𝒜.le i j ↔ (e i).IsDominatedBy (e j)

end Desingularization.SemistableReduction.FormalFlows

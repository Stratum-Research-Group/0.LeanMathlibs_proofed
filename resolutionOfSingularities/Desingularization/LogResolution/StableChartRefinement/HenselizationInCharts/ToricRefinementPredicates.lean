import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω}

def IsInUnitBall (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (π : S →ₐ[k] Ω) : Prop :=
  (∃ θ : ℝ, θ < 1 ∧ ∀ f : S, ‖π f - f‖ ≤ θ) ∧ ∀ i (f : S), (f : Ω) = x i → ‖π f - f‖ < ‖x i‖
def IsValuationPoint (B : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (π : B →ₐ[k] Ω) : Prop :=
  (∀ f : B, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) ∧ ∀ i (f : B), (f : Ω) = x i → ‖π f‖ = ‖x i‖
def IsToricRefinement (C C' : ValuationChart (normValuation Ω) K) : Prop :=
  C.IsDominatedBy C' ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧
    C'.R = centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range C'.x))
noncomputable abbrev centerRingAdjoin (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) : Subalgebra k Ω :=
  centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a))
noncomputable abbrev localHenselization (κ : Subfield Ω) (B : Subalgebra k Ω) : Set Ω := localHenselizationOver κ (normValuation Ω) B
def IsStableOnHenselization (κ : Subfield Ω) (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) = localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a))
def IsStableOnGenerators (κ : Subfield Ω) (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f ∈ C.R, g f ∈ localHenselization κ (centerRingAdjoin C a) ∧ g.symm f ∈ localHenselization κ (centerRingAdjoin C a)) ∧ ∀ i, g (C.x i) / C.x i ∈ localHenselization κ (centerRingAdjoin C a)
def IsUniformlyNearIdOn (κ : Subfield Ω) (g : Ω → Ω) : Prop := ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ
def IsNormSurjective (Ω : Type u) [NormedField Ω] : Prop := ∀ ρ : ℝ, 0 ≤ ρ → ∃ b : Ω, ‖b‖ = ρ
end

variable (k : Type u) [Field k] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def HenselizationClosureProperties : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ →
  (∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κ C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, ‖f‖ ≤ 1) ∧ ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) ∧
  (∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization κ C.R → localHenselization κ B ⊆ localHenselization κ C.R) ∧
  ∀ (lam : κ →+* Ω), (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖lam c - c‖ ≤ ρ) → (∀ c, lam c ∈ localHenselization κ C.R) →
    ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization κ C.R → localHenselization lam.fieldRange B ⊆ localHenselization κ C.R

def HenselizationPointExtension : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ → Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K →
  ∀ (S : Subalgebra k Ω) (h : C.R ≤ S), (S : Set Ω) = localHenselization κ C.R →
  (∀ π : C.R →ₐ[k] Ω, IsValuationPoint C.R ![] π → ∃! π' : S →ₐ[k] Ω, IsValuationPoint S ![] π' ∧ π'.comp (Subalgebra.inclusion h) = π) ∧
  (∀ π' : S →ₐ[k] Ω, IsValuationPoint S ![] π' → ∀ ρ' : S →ₐ[k] Ω, IsValuationPoint S ![] ρ' →
    ((∀ f : C.R, ‖ρ' ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ < 1) → ∀ f, ‖ρ' f - π' f‖ < 1) ∧
    ∀ θ : ℝ, (∀ f : C.R, ‖ρ' ⟨f, h f.2⟩ - π' ⟨f, h f.2⟩‖ ≤ θ) → ∀ f, ‖ρ' f - π' f‖ ≤ θ) ∧
  ∀ z : S, ∃ hκ : κ.toSubring ≤ C.R.toSubring, letI := algebraOfLE hκ
    ∃ (F : (C.R.toSubring →+* Ω) → Ω) (z₀ : C.R.toSubring), ‖(z : Ω) - z₀‖ < 1 ∧ HenselianFunctions.IsPresentedFunctionWithResidue κ (normLtOneIdeal C.R.toSubring) F z₀ ∧
      ∀ π' : S →ₐ[k] Ω, IsValuationPoint S ![] π' → F (π'.comp (Subalgebra.inclusion h) : C.R →ₐ[k] Ω).toRingHom = π' z

def PresentedFunctionMemHenselization : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ →
  ∀ (A : Type u) [CommRing A] [Algebra κ A] (I : Ideal A) (F : (A →+* Ω) → Ω) (a₀ : A) (π : A →+* Ω), HenselianFunctions.IsPresentedFunctionWithResidue κ I F a₀ →
  (∀ z, π z ∈ localHenselization κ C.R) → (∀ z ∈ I, ‖π z‖ < 1) → (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖π (algebraMap κ A c) - c‖ ≤ ρ) →
  F π ∈ localHenselization κ C.R ∧ ∀ μ : Ω, μ ≠ 0 → (∀ z ∈ I, π z / μ ∈ localHenselization κ C.R) → (F π - π a₀) / μ ∈ localHenselization κ C.R

def PointsLiftAlongToricRefinement : Prop := ∀ (K : IntermediateField k Ω) (C C' : ValuationChart (normValuation Ω) K) (h : C.R ≤ C'.R), IsToricRefinement C C' →
  ∀ π : C.R →ₐ[k] Ω, IsValuationPoint C.R C.x π → ∃ π' : C'.R →ₐ[k] Ω, IsValuationPoint C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π ∧
    (IsInUnitBall C.R C.x π → IsInUnitBall C'.R C'.x π')

def HenselizationEventuallyInChart : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω), (∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1) → HasLocalMonomialization κ (normValuation Ω) K →
  ∀ (N : ℕ) (b : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val b 1 → ∀ z ∈ henselizationOver κ (normValuation Ω) (adjoinTuple K b), ‖z‖ ≤ 1 →
  ∀ C : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κ → ∃ C₀ : ValuationChart (normValuation Ω) K, C.IsDominatedBy C₀ ∧ ∀ C' : ValuationChart (normValuation Ω) K, C₀.IsDominatedBy C' → z ∈ localHenselization κ (centerRingAdjoin C' b)

def ToricMonomializationOnBall : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (s₁ : Finset C.R)
  (s₂ : Finset (C.R × (Fin C.r → ℤ))),
  (∀ g ∈ s₁, (g : Ω) ≠ 0 ∧ ∀ π, IsInUnitBall C.R C.x π → ‖π g‖ = ‖(g : Ω)‖) →
  (∀ p ∈ s₂, ∀ π, IsInUnitBall C.R C.x π → ‖π p.1‖ ≤ ‖laurentMonomial C.x p.2‖) →
  ∃ C' : ValuationChart (normValuation Ω) K, IsToricRefinement C C' ∧ (∀ g ∈ s₁, C'.IsAdaptedMonomial (g : Ω)) ∧ ∀ p ∈ s₂, (p.1 : Ω) / laurentMonomial C.x p.2 ∈ C'.R

def ExistsStableToricRefinementOfBounds : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ → Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K →
  ∀ (A : Subalgebra k Ω) (N : ℕ) (a : Fin N → Ω) (S : Subalgebra k Ω) (n : ℕ) (g : Fin n → Ω ≃ₐ[k] Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → C.HasMonomialDenominators A → (S : Set Ω) = localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) →
  (∀ t, (∀ z, ‖g t z‖ = ‖z‖) ∧ (∀ i, g t (a i) = a i) ∧ IsUniformlyNearIdOn κ (g t)) →
  (∀ t, ∀ h ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ A, h f ∈ S) ∧
    ∀ π, IsInUnitBall S C.x π → ∀ m ∈ A, ∀ μ ∈ A, C.IsMonomial μ → m / μ ∈ C.R → ∀ m' μ' : S,
      (m' : Ω) = h m → (μ' : Ω) = h μ → ‖π μ'‖ = ‖μ‖ ∧ ‖π m'‖ ≤ ‖μ‖) →
  ∃ C' : ValuationChart (normValuation Ω) K, IsToricRefinement C C' ∧
    ∀ C'' : ValuationChart (normValuation Ω) K, (C'' = C' ∨ IsToricRefinement C' C'') → ∀ t, IsStableOnHenselization κ C'' a (g t)

def ExistsToricRefinementStableAt : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ → (∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1) →
  ∀ (N : ℕ) (a : Fin N → Ω) (n : ℕ) (g : Fin n → Ω ≃ₐ[k] Ω), C.c = 0 → IsGaussTuple (normValuation Ω) K.val a 1 →
  (∀ t, (∀ z, ‖g t z‖ = ‖z‖) ∧ (∀ i, g t (a i) = a i) ∧ IsUniformlyNearIdOn κ (g t) ∧
    g t '' henselizationOver κ (normValuation Ω) (adjoinTuple K a) = henselizationOver κ (normValuation Ω) (adjoinTuple K a)) →
  ∃ C' : ValuationChart (normValuation Ω) K, IsToricRefinement C C' ∧ ∀ t, IsStableOnHenselization κ C' a (g t)

def StabilityCriteria : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType κ →
  ∀ (N : ℕ) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω), IsGaussTuple (normValuation Ω) K.val a 1 → (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) →
  IsUniformlyNearIdOn κ g → (IsStableOnGenerators κ C a g ↔ IsStableOnHenselization κ C a g) ∧ (∀ C', IsToricRefinement C C' → IsStableOnGenerators κ C a g → IsStableOnGenerators κ C' a g) ∧
  ∀ (M : ℕ) (c : Fin M → Ω) (g' : Ω ≃ₐ[k] Ω), 0 < N → IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 →
    (∀ f ∈ K, g' f = g f ∧ g'.symm f = g.symm f ∧ g f ∈ closure (adjoinTuple K a : Set Ω) ∧ g.symm f ∈ closure (adjoinTuple K a : Set Ω)) →
    (IsStableOnGenerators κ C (Fin.append a c) g' ↔ IsStableOnGenerators κ C a g)

def ExistsChartDescent : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (A₁ A₂ : Subalgebra k Ω) (C₂ : ValuationChart (normValuation Ω) K)
  (ϑ : K →ₐ[k] Ω) (hκ : ∀ c : κ, (c : Ω) ∈ K) (κ' : Subfield Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange),
  (∀ z, z ∈ κ' ↔ ∃ c : κ, ϑ ⟨c, hκ c⟩ = z) → (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖ϑ ⟨c, hκ c⟩ - c‖ ≤ ρ) →
  Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K → Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) ϑ.fieldRange → 0 < C'.r →
  IsAffineModel κ (normValuation Ω) K A₁ → IsAffineModel κ (normValuation Ω) K A₂ → (C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ → C'.IsCenterOfFiniteType κ' →
  (∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization κ C₂.R) →
  (∀ f ∈ A₂, f ∈ localHenselization κ' C'.R) → (∀ f ∈ C₂.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization κ' C'.R) →
  C'.HasMonomialDenominators ((A₁.comap K.val).map ϑ) →
  (∀ i, ∃ a : Fin C'.r → ℤ, C₂.x i / ∏ l, C'.x l ^ a l ∈ localHenselization κ' C'.R ∧ ‖C₂.x i / ∏ l, C'.x l ^ a l‖ = 1) →
  ∃ C₀ : ValuationChart (normValuation Ω) K, C₀.IsCenterOfFiniteType κ ∧ C₀.HasMonomialDenominators A₂ ∧ C₂.IsDominatedBy C₀ ∧ localHenselization κ C₀.R = localHenselization κ' C'.R ∧
    ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization κ C₀.R ∧ ‖C'.x i / C₀.x (Fin.cast hr i)‖ = 1

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def IsLeadingTermTrivial {K : IntermediateField k Ω} {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) : Prop :=
  ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖

def LeadingTermTrivialLetterExtends : Prop := ∀ κg : Subfield Ω, IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω), IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K →
  ∀ (e : ℕ) (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e), IsLeadingTermTrivial k Ω ℓ → ℓ.gr = groundComapSubfield κg K → IsFull (normValuation Ω) K →
  ∀ C : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κg → ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < ‖(ν : Ω)‖₊ → ‖(ν : Ω)‖₊ < 1 →
    ∃ C₀ : ValuationChart (normValuation Ω) K, C.IsDominatedBy C₀ ∧ ∀ C' : ValuationChart (normValuation Ω) K, C₀.IsDominatedBy C' → C'.IsAdaptedMonomial (ν : Ω) →
      ∃ (hν : ν ∈ centerSubring C') (T : (MvPolynomial (Fin e) (centerSubring C') →+* Ω) → (centerSubring C →+* Ω)), IsHenselianLetterExtension ℓ C C' ⟨ν, hν⟩ T

def HenselizationInProductCharts : Prop := ∀ κg : Subfield Ω, ∀ (K : IntermediateField k Ω), IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K →
  ∀ (N : ℕ) (b : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val b 1 → ∀ z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K b), ‖z‖ ≤ 1 →
  ∀ C : ValuationChart (normValuation Ω) K, C.IsCenterOfFiniteType κg → ∃ C₀ : ValuationChart (normValuation Ω) K, C.IsDominatedBy C₀ ∧ ∀ C' : ValuationChart (normValuation Ω) K, C₀.IsDominatedBy C' →
    z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C' b)

def ValueGroupDense : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω),
  IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K → IsFull (normValuation Ω) K → CorankPos κg K →
  ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r ∈ K, a < ‖r‖₊ ∧ ‖r‖₊ < b

structure ChartPointTower (p : ℕ) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a)
    {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (C₁ : ValuationChart (normValuation Ω) K) where
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  θ : ℝ≥0
  Ctop : ValuationChart (normValuation Ω) K
  top_le : C₁.IsDominatedBy Ctop
  Lev : ℕ → Set (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  lev_anti : ∀ l, Lev (l+1) ⊆ Lev l
  lev_pt : ∀ Q ∈ Lev 0, IsCentredPoint (centerSubalgebraSupAdjoin C₁ a) C₁.x Q
  lev_top : ∀ C : ValuationChart (normValuation Ω) K, Ctop.IsDominatedBy C → ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
    π.comp (Subalgebra.inclusion h) ∈ Lev 6
  mΘ : Bool → (Fin e → Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  mφ : Bool → Fin n → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  mA : Fin nA → Ω → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  m_lev : ∀ l < 6, ∀ Q ∈ Lev (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q ∈ Lev l) ∧ (∀ b t, mφ b t Q ∈ Lev l) ∧
    ∀ l' c, ‖c‖₊ ≤ ρ → mA l' c Q ∈ Lev l
  moves_apply_generator_eq : ∀ Q ∈ Lev 1, ∀ i (f : centerSubalgebraSupAdjoin C₁ a), (f : Ω) = a i → (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q f = Q f) ∧
    (∀ b t, mφ b t Q f = Q f) ∧ ∀ l' c, ‖c‖₊ ≤ ρ → mA l' c Q f = Q f
  m_inv : ∀ Q ∈ Lev 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ (!b) s (mΘ b s Q) = Q) ∧ ∀ t, mφ (!b) t (mφ b t Q) = Q
  mΘ_eq : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, Ctop.IsDominatedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ (hν : ν ∈ centerSubring C) (T : Bool → (MvPolynomial (Fin e) (centerSubring C) →+* Ω) → (centerSubring C₁ →+* Ω)),
    (∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₁ C ⟨ν, hν⟩ (T b)) →
    ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C a) (h₁ : C₁.R ≤ centerSubalgebraSupAdjoin C₁ a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
      ∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) →
        restrictToCenterSubring C₁ h₁ (mΘ b s (π.comp (Subalgebra.inclusion h))) =
        T b (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun i => restrictToCenterSubring C h₂ π ⟨ν, hν⟩ * s i)
  mA_eq : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, Ctop.IsDominatedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ (hν : ν ∈ centerSubring C) (T : Fin nA → (MvPolynomial (Fin 1) (centerSubring C) →+* Ω) → (centerSubring C₁ →+* Ω)),
    (∀ l, IsHenselianLetterExtension (ℓA l) C₁ C ⟨ν, hν⟩ (T l)) →
    ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C a) (h₁ : C₁.R ≤ centerSubalgebraSupAdjoin C₁ a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
      ∀ l c, ‖c‖₊ ≤ ρ → ‖c‖₊ * ‖(ν : Ω)‖₊ ≤ 1 → restrictToCenterSubring C₁ h₁ (mA l c (π.comp (Subalgebra.inclusion h))) =
        T l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun _ => restrictToCenterSubring C h₂ π ⟨ν, hν⟩ * c)
  g_mem : ∀ t, ∀ f ∈ C₁.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a) ∧ (FF t).g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)
  mφ_eq : ∀ C : ValuationChart (normValuation Ω) K, Ctop.IsDominatedBy C → ∀ (S : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin C₁ a ≤ S), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) →
    ∀ π, IsCentredPoint S C.x π → ∀ b t (f : centerSubalgebraSupAdjoin C₁ a) (f' : S), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      mφ b t (π.comp (Subalgebra.inclusion h)) f = π f'
  D : ℕ
  ψ : Fin n → Fin e → Fin e ⊕ Fin e → Polynomial Ω
  ψ_mem : ∀ t l j i, (ψ t l j).coeff i ∈ centerSubalgebraSupAdjoin Ctop a ∧ (FF t).g.symm ((ψ t l j).coeff i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin Ctop a)
  ψ_deg : ∀ t l j, (ψ t l j).natDegree ≤ D
  ψ_lead : ∀ t, (∀ l j, (ψ t l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
    ‖(Matrix.of fun l j => (ψ t l (Sum.inl j)).coeff D).det‖ = 1
  Psi : Fin n → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (Fin e → Ω) → (Fin e → Ω) → Prop
  psi_def : ∀ C : ValuationChart (normValuation Ω) K, Ctop.IsDominatedBy C → ∀ (S : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin C₁ a ≤ S),
    (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) → ∀ π, IsCentredPoint S C.x π →
    ∀ t s s' (c : Ω → Ω), (∀ f : S, c f = π f) →
      ((∀ l, additiveSystemValue p (ψ t l) c s s' = 0) → Psi t (π.comp (Subalgebra.inclusion h)) s s') ∧
      ((∀ l, additiveSystemValue p (ψ t l) (fun z => c ((FF t).g.symm z)) s s' = 0) →
        Psi t (mφ false t (π.comp (Subalgebra.inclusion h))) s s')
  Close : (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → Prop
  close_def : ∀ Q Q', Close Q Q' ↔ (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖Q' f - Q f‖ ≤ θu) ∧
    (∀ i (f : centerSubalgebraSupAdjoin C₁ a), (f : Ω) = C₁.coords i → ‖Q' f - Q f‖₊ ≤ θ * ‖C₁.logNormalizer i‖₊) ∧
    ∀ i (f : centerSubalgebraSupAdjoin C₁ a), (f : Ω) = a i → Q' f = Q f
  close_add : ∀ Q ∈ Lev 3, ∀ s c, (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖c i‖₊ ≤ ρ) →
    Close (mΘ true c (mΘ true s Q)) (mΘ true (s + c) Q)
  close_φ : ∀ Q ∈ Lev 3, ∀ t s s', (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖s' i‖₊ ≤ ρ) → Psi t Q s s' →
    Close (mΘ true s (mφ true t Q)) (mφ true t (mΘ true s' Q))
  close_k : ∀ Q ∈ Lev 5, ∀ t s s', (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖s' i‖₊ ≤ ρ) → Psi t Q s s' →
    Close Q (mΘ false s' (mφ false t (mΘ true s (mφ true t Q))))
  close_A : ∀ Q ∈ Lev 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ ρ) → ‖c‖₊ ≤ ρ →
    Close (mΘ true s (mA l c Q)) (mA l c (mΘ true s Q))

structure ShiftLetterData (p : ℕ) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a)
    {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) where
  e_pos : 1 ≤ e
  grΘ : Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K
  gr : IsLeadingTermTrivial k Ω Θ ∧ IsLeadingTermTrivial k Ω Θi
  inv : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → Θi.act (Θ.act P s) s = P ∧ Θ.act (Θi.act P s) s = P
  cont : ∀ P Q s s', PreservesValuation (normValuation Ω) P → IsNear P Q → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ < 1) →
    IsNear (Θ.act P s) (Θ.act Q s') ∧ IsNear (Θi.act P s) (Θi.act Q s')
  add : ∀ P s c, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
    IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c))
  notNull : ∀ P, PreservesValuation (normValuation Ω) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsNear P (Θ.act P s)
  comm : ∀ t, (FF t).IsResiduallyTrivial → ∀ Q a' s Q₁ Q₂, PreservesValuation (normValuation Ω) Q → (∀ i, ‖s i‖ ≤ 1) →
    (FF t).MovesTo true a' Q Q₁ → (FF t).MovesTo true a' (Θ.act Q s) Q₂ → IsNear (Θ.act Q₁ s) Q₂
  D : ℕ
  ψ : Fin n → Fin e → Fin e ⊕ Fin e → Polynomial Ω
  ψ_mem : ∀ t l j i, (ψ t l j).coeff i ∈ adjoinTuple K a ∧ ‖(ψ t l j).coeff i‖ ≤ 1
  ψ_deg : ∀ t l j, (ψ t l j).natDegree ≤ D
  ψ_lead : ∀ t, (∀ l j, (ψ t l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
    ‖(Matrix.of fun l j => (ψ t l (Sum.inl j)).coeff D).det‖ = 1
  ψ_near : ∀ t (z : Fin e ⊕ Fin e → Ω), (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖additiveSystemValue p (ψ t l) id (z ∘ Sum.inl) (z ∘ Sum.inr)‖ < 1) →
    ∀ Q₁ Q₂, (FF t).MovesTo true a K.val Q₁ → (FF t).MovesTo true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
      IsNear (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂

def ExistsChartPointTower : Prop := ∀ κg : Subfield Ω, ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω), IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K → IsFull (normValuation Ω) K →
  CorankPos κg K → ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ)
  (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (e : ℕ) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e), Nonempty (ShiftLetterData k Ω p K a FF Θ Θi) →
  ∀ (A : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) K A → ∀ S₁ : Finset Ω, (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) → ∀ θ₀ : ℝ≥0, θ₀ < 1 →
  ∃ (C₁ : ValuationChart (normValuation Ω) K) (X : ChartPointTower k Ω p K a FF ℓA Θ Θi C₁), C₁.HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧
    θ₀ < X.θ ∧ X.θ < C₁.infLogJacobianNorm ^ 4

end Desingularization.LogResolution.PushedBall

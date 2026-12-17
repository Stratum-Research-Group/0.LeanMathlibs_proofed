import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsGradedTrivialLetter {K : IntermediateField k Ω} {e : ℕ} (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e) : Prop :=
  ∀ P s, IsIsometricPoint (restrictValuation (normValuation Ω) K) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖

def ExistsGradedTrivialExtension : Prop := IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K →
  ∀ (e : ℕ) (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e), IsGradedTrivialLetter k Ω ℓ →
  ∀ C : ValuationChart (normValuation Ω) K, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < ‖(ν : Ω)‖₊ → ‖(ν : Ω)‖₊ < 1 →
    ∃ C₀ : ValuationChart (normValuation Ω) K, C.IsRefinedBy C₀ ∧ ∀ C' : ValuationChart (normValuation Ω) K, C₀.IsRefinedBy C' → C'.IsAdaptedMonomial (ν : Ω) →
      ∃ (hν : ν ∈ chartSubring C') (T : (MvPolynomial (Fin e) (chartSubring C') →+* Ω) → (chartSubring C →+* Ω)), HenselianLetterExtension ℓ C C' ⟨ν, hν⟩ T

def MemLocalHenselizationEventually : Prop := ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K →
  ∀ (N : ℕ) (b : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val b 1 → ∀ z ∈ henselization (normValuation Ω) (adjoinParams K b), ‖z‖ ≤ 1 →
  ∀ C : ValuationChart (normValuation Ω) K, ∃ C₀ : ValuationChart (normValuation Ω) K, C.IsRefinedBy C₀ ∧ ∀ C' : ValuationChart (normValuation Ω) K, C₀.IsRefinedBy C' →
    z ∈ localHenselization (normValuation Ω) (productChartRing C' b)

def DenseValueGroupOfPositiveCorank : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω),
  IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K → IsFull (normValuation Ω) K → HasPositiveCorank (normValuation Ω) K →
  ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r ∈ K, a < ‖r‖₊ ∧ ‖r‖₊ < b

structure PushTowerOverChart (p : ℕ) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → ParameterFamily K a)
    {nA : ℕ} (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) {e : ℕ} (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
    (C₁ : ValuationChart (normValuation Ω) K) where
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  θ : ℝ≥0
  Ctop : ValuationChart (normValuation Ω) K
  top_le : C₁.IsRefinedBy Ctop
  Lev : ℕ → Set (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  lev_anti : ∀ l, Lev (l+1) ⊆ Lev l
  lev_pt : ∀ Q ∈ Lev 0, IsCentredPoint (productChartRing C₁ a) C₁.x Q
  lev_top : ∀ C : ValuationChart (normValuation Ω) K, Ctop.IsRefinedBy C → ∀ (h : productChartRing C₁ a ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
    π.comp (Subalgebra.inclusion h) ∈ Lev 6
  mΘ : Bool → (Fin e → Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  mφ : Bool → Fin n → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  mA : Fin nA → Ω → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  m_lev : ∀ l < 6, ∀ Q ∈ Lev (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q ∈ Lev l) ∧ (∀ b t, mφ b t Q ∈ Lev l) ∧
    ∀ l' c, ‖c‖₊ ≤ ρ → mA l' c Q ∈ Lev l
  acts_apply_param_eq : ∀ Q ∈ Lev 1, ∀ i (f : productChartRing C₁ a), (f : Ω) = a i → (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q f = Q f) ∧
    (∀ b t, mφ b t Q f = Q f) ∧ ∀ l' c, ‖c‖₊ ≤ ρ → mA l' c Q f = Q f
  m_inv : ∀ Q ∈ Lev 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ (!b) s (mΘ b s Q) = Q) ∧ ∀ t, mφ (!b) t (mφ b t Q) = Q
  mΘ_eq : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, Ctop.IsRefinedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsRefinedBy C →
    ∀ (hν : ν ∈ chartSubring C) (T : Bool → (MvPolynomial (Fin e) (chartSubring C) →+* Ω) → (chartSubring C₁ →+* Ω)),
    (∀ b, HenselianLetterExtension (if b then Θ else Θi) C₁ C ⟨ν, hν⟩ (T b)) →
    ∀ (h : productChartRing C₁ a ≤ productChartRing C a) (h₁ : C₁.R ≤ productChartRing C₁ a) (h₂ : C.R ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
      ∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) →
        restrictToChartRing C₁ h₁ (mΘ b s (π.comp (Subalgebra.inclusion h))) =
        T b (evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ⟨ν, hν⟩ * s i)
  mA_eq : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → ∃ Cν : ValuationChart (normValuation Ω) K, Ctop.IsRefinedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsRefinedBy C →
    ∀ (hν : ν ∈ chartSubring C) (T : Fin nA → (MvPolynomial (Fin 1) (chartSubring C) →+* Ω) → (chartSubring C₁ →+* Ω)),
    (∀ l, HenselianLetterExtension (ℓA l) C₁ C ⟨ν, hν⟩ (T l)) →
    ∀ (h : productChartRing C₁ a ≤ productChartRing C a) (h₁ : C₁.R ≤ productChartRing C₁ a) (h₂ : C.R ≤ productChartRing C a) π, IsCentredPoint (productChartRing C a) C.x π →
      ∀ l c, ‖c‖₊ ≤ ρ → ‖c‖₊ * ‖(ν : Ω)‖₊ ≤ 1 → restrictToChartRing C₁ h₁ (mA l c (π.comp (Subalgebra.inclusion h))) =
        T l (evalPoint (restrictToChartRing C h₂ π) fun _ => restrictToChartRing C h₂ π ⟨ν, hν⟩ * c)
  g_mem : ∀ t, ∀ f ∈ C₁.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) ∧ (FF t).g.symm f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)
  mφ_eq : ∀ C : ValuationChart (normValuation Ω) K, Ctop.IsRefinedBy C → ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing C₁ a ≤ S), (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a) →
    ∀ π, IsCentredPoint S C.x π → ∀ b t (f : productChartRing C₁ a) (f' : S), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      mφ b t (π.comp (Subalgebra.inclusion h)) f = π f'
  D : ℕ
  ψ : Fin n → Fin e → Fin e ⊕ Fin e → Polynomial Ω
  ψ_mem : ∀ t l j i, (ψ t l j).coeff i ∈ productChartRing Ctop a ∧ (FF t).g.symm ((ψ t l j).coeff i) ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)
  ψ_deg : ∀ t l j, (ψ t l j).natDegree ≤ D
  ψ_lead : ∀ t, (∀ l j, (ψ t l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
    ‖(Matrix.of fun l j => (ψ t l (Sum.inl j)).coeff D).det‖ = 1
  Psi : Fin n → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (Fin e → Ω) → (Fin e → Ω) → Prop
  psi_def : ∀ C : ValuationChart (normValuation Ω) K, Ctop.IsRefinedBy C → ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing C₁ a ≤ S),
    (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a) → ∀ π, IsCentredPoint S C.x π →
    ∀ t s s' (c : Ω → Ω), (∀ f : S, c f = π f) →
      ((∀ l, additiveSystemValue p (ψ t l) c s s' = 0) → Psi t (π.comp (Subalgebra.inclusion h)) s s') ∧
      ((∀ l, additiveSystemValue p (ψ t l) (fun z => c ((FF t).g.symm z)) s s' = 0) →
        Psi t (mφ false t (π.comp (Subalgebra.inclusion h))) s s')
  Close : (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → Prop
  close_def : ∀ Q Q', Close Q Q' ↔ (∀ f, ‖Q' f - Q f‖ < 1) ∧
    (∀ i (f : productChartRing C₁ a), (f : Ω) = C₁.coord i → ‖Q' f - Q f‖₊ ≤ θ * ‖C₁.logScale i‖₊) ∧
    ∀ i (f : productChartRing C₁ a), (f : Ω) = a i → Q' f = Q f
  close_add : ∀ Q ∈ Lev 3, ∀ s c, (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖c i‖₊ ≤ ρ) →
    Close (mΘ true c (mΘ true s Q)) (mΘ true (s + c) Q)
  close_φ : ∀ Q ∈ Lev 3, ∀ t s s', (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖s' i‖₊ ≤ ρ) → Psi t Q s s' →
    Close (mΘ true s (mφ true t Q)) (mφ true t (mΘ true s' Q))
  close_k : ∀ Q ∈ Lev 5, ∀ t s s', (∀ i, ‖s i‖₊ ≤ ρ) → (∀ i, ‖s' i‖₊ ≤ ρ) → Psi t Q s s' →
    Close Q (mΘ false s' (mφ false t (mΘ true s (mφ true t Q))))
  close_A : ∀ Q ∈ Lev 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ ρ) → ‖c‖₊ ≤ ρ →
    Close (mΘ true s (mA l c Q)) (mA l c (mΘ true s Q))

structure ThetaPushProperties (p : ℕ) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → ParameterFamily K a)
    {e : ℕ} (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e) where
  e_pos : 1 ≤ e
  gr : IsGradedTrivialLetter k Ω Θ ∧ IsGradedTrivialLetter k Ω Θi
  inv : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → Θi.act (Θ.act P s) s = P ∧ Θ.act (Θi.act P s) s = P
  cont : ∀ P Q s s', PreservesValuation (normValuation Ω) P → IsClose P Q → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ < 1) →
    IsClose (Θ.act P s) (Θ.act Q s') ∧ IsClose (Θi.act P s) (Θi.act Q s')
  add : ∀ P s c, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
    IsClose (Θ.act (Θ.act P s) c) (Θ.act P (s + c))
  notNull : ∀ P, PreservesValuation (normValuation Ω) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsClose P (Θ.act P s)
  comm : ∀ t, (FF t).ActsTriviallyOnGraded → ∀ Q a' s Q₁ Q₂, PreservesValuation (normValuation Ω) Q → (∀ i, ‖s i‖ ≤ 1) →
    (FF t).IsTranslate true a' Q Q₁ → (FF t).IsTranslate true a' (Θ.act Q s) Q₂ → IsClose (Θ.act Q₁ s) Q₂
  D : ℕ
  ψ : Fin n → Fin e → Fin e ⊕ Fin e → Polynomial Ω
  ψ_mem : ∀ t l j i, (ψ t l j).coeff i ∈ adjoinParams K a ∧ ‖(ψ t l j).coeff i‖ ≤ 1
  ψ_deg : ∀ t l j, (ψ t l j).natDegree ≤ D
  ψ_lead : ∀ t, (∀ l j, (ψ t l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
    ‖(Matrix.of fun l j => (ψ t l (Sum.inl j)).coeff D).det‖ = 1
  ψ_near : ∀ t (z : Fin e ⊕ Fin e → Ω), (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖additiveSystemValue p (ψ t l) id (z ∘ Sum.inl) (z ∘ Sum.inr)‖ < 1) →
    ∀ Q₁ Q₂, (FF t).IsTranslate true a K.val Q₁ → (FF t).IsTranslate true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
      IsClose (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂

def ExistsPushTowerOverChart : Prop := ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K → IsFull (normValuation Ω) K →
  HasPositiveCorank (normValuation Ω) K → ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ)
  (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1), (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) →
  ∀ (e : ℕ) (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e), Nonempty (ThetaPushProperties k Ω p K a FF Θ Θi) →
  ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) K A → ∀ S₁ : Finset Ω, (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) → ∀ θ₀ : ℝ≥0, θ₀ < 1 →
  ∃ (C₁ : ValuationChart (normValuation Ω) K) (X : PushTowerOverChart k Ω p K a FF ℓA Θ Θi C₁), C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧
    θ₀ < X.θ ∧ X.θ < C₁.expNegEps ^ 4

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

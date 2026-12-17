import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.WordRelations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def chartSubring (C : ValuationChart (normValuation Ω) K) : Subring K := C.R.toSubring.comap K.toSubfield.subtype

def IsCentredPoint (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {r : ℕ} (x : Fin r → Ω) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  (∀ f : B, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) ∧ ∀ i (f : B), (f : Ω) = x i → ‖π f‖ = ‖x i‖

noncomputable abbrev productChartRing (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
  localizationAtCenterSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))

def IsStable (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f ∈ C.R, g f ∈ localHenselization (normValuation Ω) (productChartRing C a) ∧ g.symm f ∈ localHenselization (normValuation Ω) (productChartRing C a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization (normValuation Ω) (productChartRing C a)

structure HenselianLetterExtension {e : ℕ} (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e) (C C' : ValuationChart (normValuation Ω) K) (ν : chartSubring C')
    (T : (MvPolynomial (Fin e) (chartSubring C') →+* Ω) → (chartSubring C →+* Ω)) : Prop where
  le : C.IsRefinedBy C'
  mono : C'.IsMonomial ((ν : K) : Ω)
  hf : ∀ (b : chartSubring C) (b' : chartSubring C'), (b : K) = b' → IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C') e) (fun π => T π b) (MvPolynomial.C b')
  const : ∀ π, IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C') e) π → ∀ (c : k) (b : chartSubring C) (b' : chartSubring C'),
    (b : K) = algebraMap k K c → (b : K) = b' → T π b = π (MvPolynomial.C b')
  unit : ∀ (b : chartSubring C) (b' : chartSubring C'), (b : K) = b' → C.IsMonomial ((b : K) : Ω) → ∃ y, IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C') e) y 1 ∧
    ∀ π, IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C') e) π → T π b = π (MvPolynomial.C b') * y π
  act : ∀ P s, IsIsometricPoint (restrictValuation (normValuation Ω) K) P → (∀ l, ‖s l‖ ≤ 1) →
    T (evalPoint (restrictPoint P (chartSubring C')) fun l => P (ν : K) * s l) = restrictPoint (ℓ.act P s) (chartSubring C)

def restrictToChartRing (C : ValuationChart (normValuation Ω) K) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : C.R ≤ B) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : chartSubring C →+* Ω :=
  (π : B →+* Ω).comp
    { toFun := fun f => ⟨((f : K) : Ω), h f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }

noncomputable def additiveSystemValue (p : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω) (s s' : Fin e → Ω) : Ω :=
  ∑ j, (ψ j).sum fun i z => c z * Sum.elim s s' j ^ p ^ i

structure ChartTower (p : ℕ) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → ParameterFamily K a)
    {nA : ℕ} (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) where
  e : ℕ
  Θ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e
  Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e
  C₁ : ValuationChart (normValuation Ω) K
  C₂ : ValuationChart (normValuation Ω) K
  C₃ : ValuationChart (normValuation Ω) K
  C₄ : ValuationChart (normValuation Ω) K
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  ρA : ℝ≥0
  νA : chartSubring C₂
  νA_le : ρA * ‖((νA : K) : Ω)‖₊ ≤ 1
  ν₂ : chartSubring C₂
  ν₃ : chartSubring C₃
  ν₄ : chartSubring C₄
  ν_le : ρ * ‖((ν₂ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₃ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₄ : K) : Ω)‖₊ ≤ 1
  T₂ : Bool → (MvPolynomial (Fin e) (chartSubring C₂) →+* Ω) → (chartSubring C₁ →+* Ω)
  T₃ : Bool → (MvPolynomial (Fin e) (chartSubring C₃) →+* Ω) → (chartSubring C₂ →+* Ω)
  T₄ : (MvPolynomial (Fin e) (chartSubring C₄) →+* Ω) → (chartSubring C₃ →+* Ω)
  TA : Fin nA → (MvPolynomial (Fin 1) (chartSubring C₂) →+* Ω) → (chartSubring C₁ →+* Ω)
  h₂ : ∀ b, HenselianLetterExtension (if b then Θ else Θi) C₁ C₂ ν₂ (T₂ b)
  h₃ : ∀ b, HenselianLetterExtension (if b then Θ else Θi) C₂ C₃ ν₃ (T₃ b)
  h₄ : HenselianLetterExtension Θ C₃ C₄ ν₄ T₄
  hA : ∀ l, HenselianLetterExtension (ℓA l) C₁ C₂ νA (TA l)
  ratio : ((ν₂ : K) : Ω) / ((ν₃ : K) : Ω) ∈ C₃.R ∧ ((ν₃ : K) : Ω) / ((ν₄ : K) : Ω) ∈ C₄.R
  notNull : ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsClose K.val (Θ.act K.val s)
  zero : ∀ P, PreservesValuation (normValuation Ω) P → IsClose P (Θ.act P 0)
  g_mem : ∀ t, ∀ f ∈ C₁.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing C₂ a) ∧ (FF t).g.symm f ∈ localHenselization (normValuation Ω) (productChartRing C₂ a)
  θ : ℝ≥0
  θ_lt : θ < C₁.expNegEps ^ 4
  Lev : ℕ → Set (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  lev_anti : ∀ l, Lev (l+1) ⊆ Lev l
  lev_pt : ∀ Q ∈ Lev 0, IsCentredPoint (productChartRing C₁ a) C₁.x Q
  lev_top : ∀ (h : productChartRing C₁ a ≤ productChartRing C₂ a) π, IsCentredPoint (productChartRing C₂ a) C₂.x π → π.comp (Subalgebra.inclusion h) ∈ Lev 6
  mΘ : Bool → (Fin e → Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  mφ : Bool → Fin n → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  mA : Fin nA → Ω → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
  m_lev : ∀ l < 6, ∀ Q ∈ Lev (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q ∈ Lev l) ∧ (∀ b t, mφ b t Q ∈ Lev l) ∧
    ∀ l' c, ‖c‖₊ ≤ ρA → mA l' c Q ∈ Lev l
  map_apply_eq_of_eq_param : ∀ Q ∈ Lev 1, ∀ i (f : productChartRing C₁ a), (f : Ω) = a i → (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q f = Q f) ∧
    (∀ b t, mφ b t Q f = Q f) ∧ ∀ l' c, ‖c‖₊ ≤ ρA → mA l' c Q f = Q f
  m_inv : ∀ Q ∈ Lev 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ (!b) s (mΘ b s Q) = Q) ∧ ∀ t, mφ (!b) t (mφ b t Q) = Q
  mΘ_eq : ∀ (h : productChartRing C₁ a ≤ productChartRing C₂ a) (h₁ : C₁.R ≤ productChartRing C₁ a) (h₂ : C₂.R ≤ productChartRing C₂ a) π, IsCentredPoint (productChartRing C₂ a) C₂.x π →
    (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → restrictToChartRing C₁ h₁ (mΘ b s (π.comp (Subalgebra.inclusion h))) =
      T₂ b (evalPoint (restrictToChartRing C₂ h₂ π) fun i => restrictToChartRing C₂ h₂ π ν₂ * s i)) ∧
    ∀ l c, ‖c‖₊ ≤ ρA → restrictToChartRing C₁ h₁ (mA l c (π.comp (Subalgebra.inclusion h))) =
      TA l (evalPoint (restrictToChartRing C₂ h₂ π) fun _ => restrictToChartRing C₂ h₂ π νA * c)
  mφ_eq : ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing C₁ a ≤ S), (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing C₂ a) → ∀ π, IsCentredPoint S C₂.x π →
    ∀ b t (f : productChartRing C₁ a) (f' : S), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      mφ b t (π.comp (Subalgebra.inclusion h)) f = π f'
  D : ℕ
  ψ : Fin n → Fin e → Fin e ⊕ Fin e → Polynomial Ω
  ψ_mem : ∀ t l j i, (ψ t l j).coeff i ∈ productChartRing C₂ a ∧ (FF t).g.symm ((ψ t l j).coeff i) ∈ localHenselization (normValuation Ω) (productChartRing C₂ a)
  ψ_deg : ∀ t l j, (ψ t l j).natDegree ≤ D
  ψ_lead : ∀ t, (∀ l j, (ψ t l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
    ‖(Matrix.of fun l j => (ψ t l (Sum.inl j)).coeff D).det‖ = 1
  Psi : Fin n → (productChartRing C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) → (Fin e → Ω) → (Fin e → Ω) → Prop
  psi_def : ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing C₁ a ≤ S), (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing C₂ a) → ∀ π, IsCentredPoint S C₂.x π →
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
  close_A : ∀ Q ∈ Lev 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ ρ) → ‖c‖₊ ≤ ρA →
    Close (mΘ true s (mA l c Q)) (mA l c (mΘ true s Q))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

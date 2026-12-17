import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.LetterWordRelations
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω}

def centerSubring (C : ValuationChart (normValuation Ω) K) : Subring K := C.R.toSubring.comap K.toSubfield.subtype

def IsCentredPoint (B : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (π : B →ₐ[k] Ω) : Prop :=
  (∀ f : B, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) ∧ ∀ i (f : B), (f : Ω) = x i → ‖π f‖ = ‖x i‖

noncomputable abbrev centerSubalgebraSupAdjoin (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) : Subalgebra k Ω :=
  centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a))

def MapsCenterToHenselization (κg : Subfield Ω) (C : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ f ∈ C.R, g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) ∧ g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a)

structure IsHenselianLetterExtension {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) (C C' : ValuationChart (normValuation Ω) K) (ν : centerSubring C')
    (T : (MvPolynomial (Fin e) (centerSubring C') →+* Ω) → (centerSubring C →+* Ω)) : Prop where
  le : C.IsDominatedBy C'
  mono : C'.IsMonomial ((ν : K) : Ω)
  hf : ∀ (b : centerSubring C) (b' : centerSubring C'), (b : K) = b' → IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr (centerSubring C') e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) (fun π => T π b) (MvPolynomial.C b')
  const : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) π → ∀ (c : k) (b : centerSubring C) (b' : centerSubring C'),
    (b : K) = algebraMap k K c → (b : K) = b' → T π b = π (MvPolynomial.C b')
  unit : ∀ (b : centerSubring C) (b' : centerSubring C'), (b : K) = b' → C.IsMonomial ((b : K) : Ω) → ∃ y, IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr (centerSubring C') e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) y 1 ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) π → T π b = π (MvPolynomial.C b') * y π
  act : ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P → (∀ l, ‖s l‖ ≤ 1) →
    T (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring C')) fun l => P (ν : K) * s l) = restrictPoint (ℓ.act P s) (centerSubring C)
  gr_le : ∀ c ∈ ℓ.gr, c ∈ centerSubring C
  lnk : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) π → ∃ θ : ℝ, θ < 1 ∧ ∀ (b : centerSubring C) (b' : centerSubring C'), (b : K) ∈ ℓ.gr →
    (b : K) = b' → ‖T π b - π (MvPolynomial.C b')‖ ≤ θ

def restrictToCenterSubring (C : ValuationChart (normValuation Ω) K) {B : Subalgebra k Ω} (h : C.R ≤ B) (π : B →ₐ[k] Ω) : centerSubring C →+* Ω :=
  (π : B →+* Ω).comp
    { toFun := fun f => ⟨((f : K) : Ω), h f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }

noncomputable def additiveSystemValue (p : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω) (s s' : Fin e → Ω) : Ω :=
  ∑ j, (ψ j).sum fun i z => c z * Sum.elim s s' j ^ p ^ i

structure ChartTower (p : ℕ) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a)
    {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) where
  e : ℕ
  Θ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e
  Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e
  C₁ : ValuationChart (normValuation Ω) K
  C₂ : ValuationChart (normValuation Ω) K
  C₃ : ValuationChart (normValuation Ω) K
  C₄ : ValuationChart (normValuation Ω) K
  ρ : ℝ≥0
  ρ_gt : 1 < ρ
  ρA : ℝ≥0
  νA : centerSubring C₂
  νA_le : ρA * ‖((νA : K) : Ω)‖₊ ≤ 1
  ν₂ : centerSubring C₂
  ν₃ : centerSubring C₃
  ν₄ : centerSubring C₄
  ν_le : ρ * ‖((ν₂ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₃ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₄ : K) : Ω)‖₊ ≤ 1
  T₂ : Bool → (MvPolynomial (Fin e) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω)
  T₃ : Bool → (MvPolynomial (Fin e) (centerSubring C₃) →+* Ω) → (centerSubring C₂ →+* Ω)
  T₄ : (MvPolynomial (Fin e) (centerSubring C₄) →+* Ω) → (centerSubring C₃ →+* Ω)
  TA : Fin nA → (MvPolynomial (Fin 1) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω)
  h₂ : ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₁ C₂ ν₂ (T₂ b)
  h₃ : ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₂ C₃ ν₃ (T₃ b)
  h₄ : IsHenselianLetterExtension Θ C₃ C₄ ν₄ T₄
  hA : ∀ l, IsHenselianLetterExtension (ℓA l) C₁ C₂ νA (TA l)
  ratio : ((ν₂ : K) : Ω) / ((ν₃ : K) : Ω) ∈ C₃.R ∧ ((ν₃ : K) : Ω) / ((ν₄ : K) : Ω) ∈ C₄.R
  notNull : ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsNear K.val (Θ.act K.val s)
  zero : ∀ P, PreservesValuation (normValuation Ω) P → IsNear P (Θ.act P 0)
  g_mem : ∀ t, ∀ f ∈ C₁.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C₂ a) ∧ (FF t).g.symm f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C₂ a)
  θ : ℝ≥0
  θ_lt : θ < C₁.infLogJacobianNorm ^ 4
  Lev : ℕ → Set (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  lev_anti : ∀ l, Lev (l+1) ⊆ Lev l
  lev_pt : ∀ Q ∈ Lev 0, IsCentredPoint (centerSubalgebraSupAdjoin C₁ a) C₁.x Q
  lev_top : ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C₂ a) π, IsCentredPoint (centerSubalgebraSupAdjoin C₂ a) C₂.x π → π.comp (Subalgebra.inclusion h) ∈ Lev 6
  mΘ : Bool → (Fin e → Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  mφ : Bool → Fin n → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  mA : Fin nA → Ω → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω)
  m_lev : ∀ l < 6, ∀ Q ∈ Lev (l+1), (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q ∈ Lev l) ∧ (∀ b t, mφ b t Q ∈ Lev l) ∧
    ∀ l' c, ‖c‖₊ ≤ ρA → mA l' c Q ∈ Lev l
  moves_apply_eq_of_mem_pointLevel_one : ∀ Q ∈ Lev 1, ∀ i (f : centerSubalgebraSupAdjoin C₁ a), (f : Ω) = a i → (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ b s Q f = Q f) ∧
    (∀ b t, mφ b t Q f = Q f) ∧ ∀ l' c, ‖c‖₊ ≤ ρA → mA l' c Q f = Q f
  m_inv : ∀ Q ∈ Lev 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ ρ) → mΘ (!b) s (mΘ b s Q) = Q) ∧ ∀ t, mφ (!b) t (mφ b t Q) = Q
  mΘ_eq : ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C₂ a) (h₁ : C₁.R ≤ centerSubalgebraSupAdjoin C₁ a) (h₂ : C₂.R ≤ centerSubalgebraSupAdjoin C₂ a) π, IsCentredPoint (centerSubalgebraSupAdjoin C₂ a) C₂.x π →
    (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → restrictToCenterSubring C₁ h₁ (mΘ b s (π.comp (Subalgebra.inclusion h))) =
      T₂ b (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C₂ h₂ π) fun i => restrictToCenterSubring C₂ h₂ π ν₂ * s i)) ∧
    ∀ l c, ‖c‖₊ ≤ ρA → restrictToCenterSubring C₁ h₁ (mA l c (π.comp (Subalgebra.inclusion h))) =
      TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C₂ h₂ π) fun _ => restrictToCenterSubring C₂ h₂ π νA * c)
  mφ_eq : ∀ (S : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin C₁ a ≤ S), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C₂ a) → ∀ π, IsCentredPoint S C₂.x π →
    ∀ b t (f : centerSubalgebraSupAdjoin C₁ a) (f' : S), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      mφ b t (π.comp (Subalgebra.inclusion h)) f = π f'
  D : ℕ
  ψ : Fin n → Fin e → Fin e ⊕ Fin e → Polynomial Ω
  ψ_mem : ∀ t l j i, (ψ t l j).coeff i ∈ centerSubalgebraSupAdjoin C₂ a ∧ (FF t).g.symm ((ψ t l j).coeff i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C₂ a)
  ψ_deg : ∀ t l j, (ψ t l j).natDegree ≤ D
  ψ_lead : ∀ t, (∀ l j, (ψ t l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
    ‖(Matrix.of fun l j => (ψ t l (Sum.inl j)).coeff D).det‖ = 1
  Psi : Fin n → (centerSubalgebraSupAdjoin C₁ a →ₐ[k] Ω) → (Fin e → Ω) → (Fin e → Ω) → Prop
  psi_def : ∀ (S : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin C₁ a ≤ S), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C₂ a) → ∀ π, IsCentredPoint S C₂.x π →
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
  close_A : ∀ Q ∈ Lev 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ ρ) → ‖c‖₊ ≤ ρA →
    Close (mΘ true s (mA l c Q)) (mA l c (mΘ true s Q))
  vff : IsValuedFunctionFieldOverGround κg K
  full : IsFull (normValuation Ω) K
  G₁ : C₁.IsCenterOfFiniteType κg
  grΘ : Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K ∧ ∀ l, (ℓA l).gr = groundComapSubfield κg K

end Desingularization.LogResolution.PushedBall

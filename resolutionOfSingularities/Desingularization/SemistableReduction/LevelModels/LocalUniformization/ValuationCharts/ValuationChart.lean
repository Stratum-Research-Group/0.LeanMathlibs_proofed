import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def localizationAtCenter (B : Subalgebra (groundValuationRing k w) Ω) : Set Ω := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}

def IsAffineModel (K : IntermediateField k Ω) (A : Subalgebra (groundValuationRing k w) Ω) : Prop :=
  A.FG ∧ (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

structure ValuationChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  π : k
  x0 : Ω
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra (groundValuationRing k w) Ω
  aff : ∃ B : Subalgebra (groundValuationRing k w) Ω, IsAffineModel w K B ∧ (R : Set Ω) = localizationAtCenter w B
  pi_ne : π ≠ 0
  pi_lt : w (algebraMap k Ω π) < 1
  prod_eq : x0 * ∏ i, x i = algebraMap k Ω π
  x0_mem : x0 ∈ R ∧ w x0 < 1
  x_mem : ∀ i, x i ∈ R ∧ w (x i) < 1
  y_mem : ∀ j, y j ∈ R ∧ w (y j) < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, w f < 1 → ∃ (ϖ : k) (a₀ a' : Ω) (a : Fin r → Ω) (b : Fin c → Ω),
    w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ R ∧ a' ∈ R ∧ (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
    f = algebraMap k Ω ϖ * a₀ + a' * x0 + ∑ i, a i * x i + ∑ j, b j * y j
  valIndep : ValuesMulIndependent k w x
  resIndep : ResiduesAlgebraicIndependent k w W
  res_sep : ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) (groundValuationRing k w))[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1
  r_eq : r = rationalRank k (restrictValuation w K)
  s_eq : s = residueTrdeg k (restrictValuation w K)
  dim_eq : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

namespace ValuationChart
variable {w} {K K' : IntermediateField k Ω} (C : ValuationChart w K)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.s

def coord : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim C.y C.W)

def logScale : C.CoordinateIndex → Ω := Sum.elim C.x (fun _ => 1)

def IsMonomial (ψ : Ω) : Prop :=
  ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i

def IsGroundMaximalIdealMultiple (ψ : Ω) : Prop := ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ C.R, ψ = algebraMap k Ω ϖ * g

def HasMonomialDenominatorsOver (A : Subalgebra (groundValuationRing k w) Ω) : Prop :=
  A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def IsAdaptedMonomial (ψ : Ω) : Prop := C.IsMonomial ψ ∧ (w ψ ≤ 1 → ψ ∈ C.R) ∧ (w ψ < 1 → C.IsGroundMaximalIdealMultiple ψ)

def IsRefinedBy (C' : ValuationChart w K) : Prop := C'.HasMonomialDenominatorsOver C.R ∧ ∀ i, C'.IsMonomial (C.x i)

def IsDualDerivationBasis (d : C.CoordinateIndex → Derivation k K Ω) : Prop :=
  ∀ i j (f : K), (f : Ω) = C.coord j → d i f = if i = j then C.logScale j else 0

def IsLogJacobian (C' : ValuationChart w K) (J : Ω) : Prop :=
  ∃ (e : C.CoordinateIndex ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k K Ω) (τ : C.CoordinateIndex → K), C'.IsDualDerivationBasis d ∧
    (∀ i, (τ i : Ω) = C.coord i) ∧ J = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / C.logScale i)

noncomputable def expNegEps : ℝ≥0 := sInf {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsRefinedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}
end ValuationChart

def HasMonomialLocalUniformization (K : IntermediateField k Ω) : Prop :=
  ∀ A, IsAffineModel w K A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) →
    ∃ C : ValuationChart w K, C.HasMonomialDenominatorsOver A ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def IsFull (K : IntermediateField k Ω) : Prop := ∃ C : ValuationChart w K, 0 < C.expNegEps

def IsHenselRoot (A : Subalgebra (groundValuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ A) ∧ θ₀ ∈ A ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    w (θ - θ₀) < 1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ValuationInvariants
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def valuationCenter (B : Subalgebra (valuationRing k w) Ω) : Set Ω := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}

def IsAffine (K : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) : Prop :=
  A.FG ∧ (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

structure MonomialChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  π : k
  x0 : Ω
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra (valuationRing k w) Ω
  aff : ∃ B : Subalgebra (valuationRing k w) Ω, IsAffine w K B ∧ (R : Set Ω) = valuationCenter w B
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
  valIndep : IsValueIndependent k w x
  resIndep : IsResidueAlgIndependent k w W
  res_sep : ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) (valuationRing k w))[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1
  r_eq : r = rationalRank k (restrict w K)
  s_eq : s = residueTranscendenceDegree k (restrict w K)
  dim_eq : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

namespace MonomialChart
variable {w} {K : IntermediateField k Ω} (C : MonomialChart w K)

abbrev Index : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.s

def parameter : C.Index → Ω := Sum.elim C.x (Sum.elim C.y C.W)

def valuation : C.Index → Ω := Sum.elim C.x (fun _ => 1)

def monomial (ψ : Ω) : Prop :=
  ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i

def IsContainedInFull (ψ : Ω) : Prop := ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ C.R, ψ = algebraMap k Ω ϖ * g

def HasDenominatorsOver (A : Subalgebra (valuationRing k w) Ω) : Prop :=
  A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.monomial b ∧ f * b ∈ A

def HasCenterOn (ψ : Ω) : Prop := C.monomial ψ ∧ (w ψ ≤ 1 → ψ ∈ C.R) ∧ (w ψ < 1 → C.IsContainedInFull ψ)

def Dominates (C' : MonomialChart w K) : Prop := C'.HasDenominatorsOver C.R ∧ ∀ i, C'.monomial (C.x i)

def IsDual (d : C.Index → Derivation k K Ω) : Prop :=
  ∀ i j (f : K), (f : Ω) = C.parameter j → d i f = if i = j then C.valuation j else 0

def IsLogJacobian (C' : MonomialChart w K) (J : Ω) : Prop :=
  ∃ (e : C.Index ≃ C'.Index) (d : C'.Index → Derivation k K Ω) (τ : C.Index → K), C'.IsDual d ∧
    (∀ i, (τ i : Ω) = C.parameter i) ∧ J = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / C.valuation i)

noncomputable def expNegEpsilon : ℝ≥0 := sInf {a | ∃ (C' : MonomialChart w K) (J : Ω), C.Dominates C' ∧ C.IsLogJacobian C' J ∧ a = w J}
end MonomialChart

def LocalUniformizationAbove (K : IntermediateField k Ω) : Prop :=
  ∀ A, IsAffine w K A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) →
    ∃ C : MonomialChart w K, C.HasDenominatorsOver A ∧ ∀ ψ ∈ Ψ, C.HasCenterOn ψ

def henselRoot (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ A) ∧ θ₀ ∈ A ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    w (θ - θ₀) < 1

end Desingularization.SemistableReduction.RegularModels.LocalUniformization

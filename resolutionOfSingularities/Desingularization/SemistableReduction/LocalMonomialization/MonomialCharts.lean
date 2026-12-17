import Desingularization.LocalUniformization.ResolutionAndUniformization

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def localizationSetAtCenter (B : Subalgebra k Ω) : Set Ω := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}

def IsAffineModel (K : IntermediateField k Ω) (A : Subalgebra k Ω) : Prop :=
  A.FG ∧ (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

structure MonomialChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ B : Subalgebra k Ω, IsAffineModel w K B ∧ (R : Set Ω) = localizationSetAtCenter w B
  x_mem : ∀ i, x i ∈ R ∧ w (x i) < 1
  y_mem : ∀ j, y j ∈ R ∧ w (y j) < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, w f < 1 → ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
    f = ∑ i, a i * x i + ∑ j, b j * y j
  valIndep : Desingularization.MultiplicativelyIndependentValues w x
  resIndep : Desingularization.AlgebraicIndependentResidues k w W
  res_sep : ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) k)[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1
  r_eq : r = Desingularization.rationalRank (Desingularization.restrict w K)
  s_eq : s = Desingularization.residueTrdeg k (Desingularization.restrict w K)
  dim_eq : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

namespace MonomialChart
variable {w} {K : IntermediateField k Ω} (C : MonomialChart w K)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.s

def coordinates : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim C.y C.W)

def logNormalizer : C.CoordinateIndex → Ω := Sum.elim C.x (fun _ => 1)

def IsMonomial (ψ : Ω) : Prop := ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, ψ = e * ∏ i, C.x i ^ a i

def IsMultipleOfFullMonomial (ψ : Ω) : Prop := ψ / ∏ i, C.x i ∈ C.R

def HasMonomialDenominatorsOver (A : Subalgebra k Ω) : Prop :=
  A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def IsAdaptedMonomial (ψ : Ω) : Prop := C.IsMonomial ψ ∧ (w ψ ≤ 1 → ψ ∈ C.R) ∧ (w ψ < 1 → C.IsMultipleOfFullMonomial ψ)

def IsDominatedBy (C' : MonomialChart w K) : Prop := C'.HasMonomialDenominatorsOver C.R ∧ ∀ i, C'.IsMonomial (C.x i)

def IsDualDerivationBasis (d : C.CoordinateIndex → Derivation k K Ω) : Prop :=
  ∀ i j (f : K), (f : Ω) = C.coordinates j → d i f = if i = j then C.logNormalizer j else 0

def IsLogJacobian (C' : MonomialChart w K) (J : Ω) : Prop :=
  ∃ (e : C.CoordinateIndex ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k K Ω) (τ : C.CoordinateIndex → K), C'.IsDualDerivationBasis d ∧
    (∀ i, (τ i : Ω) = C.coordinates i) ∧ J = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / C.logNormalizer i)

noncomputable def infLogJacobianValuation : ℝ≥0 := sInf {a | ∃ (C' : MonomialChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}
end MonomialChart

def HasLocalMonomialization (K : IntermediateField k Ω) : Prop :=
  ∀ A, IsAffineModel w K A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) →
    ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver A ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def IsFullValuation (K : IntermediateField k Ω) : Prop := ∃ C : MonomialChart w K, 0 < C.infLogJacobianValuation

def IsConjugateIsometric (F : IntermediateField k Ω) : Prop :=
  ∀ a b : Ω, IsIntegral F a → aeval b (minpoly F a) = 0 → w b = w a

noncomputable def infDist (T : Ω) (E : IntermediateField k Ω) : ℝ≥0 := ⨅ c : E, w (T - c)

def IsHenselianRoot (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ A) ∧ θ₀ ∈ A ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    w (θ - θ₀) < 1

def SameRatRankResTrdeg (l K : IntermediateField k Ω) : Prop :=
  Desingularization.rationalRank (Desingularization.restrict w l) = Desingularization.rationalRank (Desingularization.restrict w K) ∧ Desingularization.residueTrdeg k (Desingularization.restrict w l) = Desingularization.residueTrdeg k (Desingularization.restrict w K)

def HasPosCorank (K : IntermediateField k Ω) : Prop :=
  ((Desingularization.rationalRank (Desingularization.restrict w K) + Desingularization.residueTrdeg k (Desingularization.restrict w K) : ℕ) : Cardinal.{u}) < Algebra.trdeg k K

def IsGaussVariable (K : IntermediateField k Ω) (a : Ω) : Prop :=
  a ≠ 0 ∧ ∀ G : Polynomial Ω, (∀ i, G.coeff i ∈ K) → ∀ i, w (G.coeff i) * w a ^ i ≤ w (G.eval a)

def IsImmediate (F L : IntermediateField k Ω) : Prop :=
  ∀ a ∈ L, a ≠ 0 → ∃ c ∈ F, w (a - c) < w a

noncomputable def potential (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) : ℕ := by
  classical exact Multiset.card (ψ.roots.filter fun τ => ∀ c ∈ l, w (U - τ) < w (U - c))

end Desingularization.SemistableReduction.LocalMonomialization

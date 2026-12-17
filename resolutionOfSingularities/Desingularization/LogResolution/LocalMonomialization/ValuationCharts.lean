import Desingularization.LocalUniformization.ResolutionAndUniformization
namespace Desingularization.LogResolution

class IsPerfectPrimeField (k : Type*) [Field k] : Prop where
  perfect : PerfectField k
  prime : ∀ c : k, c ∈ (⊥ : Subfield k)
  charp : (ringChar k).Prime

instance (priority := 90) IsPerfectPrimeField.instPerfectBaseFieldOfIsPerfectPrimeField (k : Type*) [Field k] [h : IsPerfectPrimeField k] : Desingularization.PerfectBaseField k := ⟨h.perfect⟩

end Desingularization.LogResolution

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def centerLocalization (B : Subalgebra k Ω) : Set Ω := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}

def IsAffineModel (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (A : Subalgebra k Ω) : Prop :=
  ((∀ c ∈ κ, c ∈ A) ∧ (∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) ∧
      ∃ S : Finset Ω, A = Algebra.adjoin k ((κ : Set Ω) ∪ ↑S)) ∧
    (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

structure ValuationChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ w K B ∧ (R : Set Ω) = centerLocalization w B
  x_mem : ∀ i, x i ∈ R ∧ w (x i) < 1
  y_mem : ∀ j, y j ∈ R ∧ w (y j) < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, w f < 1 → ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
    f = ∑ i, a i * x i + ∑ j, b j * y j
  valIndep : Desingularization.MultiplicativelyIndependentValues w x
  r_eq : r = Desingularization.rationalRank (Desingularization.restrict w K)
  res_pb : ∀ f ∈ R, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    w (f - ∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω) < 1
  res_pind : ∀ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) →
    w (∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω) < 1 → ∀ I, w (g I) < 1
  res_int : ∀ f ∈ K, w f ≤ 1 → ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1
  pb : ∀ f ∈ K, ∃! a : (Fin r ⊕ Fin c ⊕ Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
    f = ∑ I, (∏ j, (Sum.elim x (Sum.elim y W) j) ^ (I j : ℕ)) * a I ^ ringExpChar Ω

namespace ValuationChart
variable {w} {K K' : IntermediateField k Ω} (C : ValuationChart w K)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.s

def coords : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim C.y C.W)

def logNormalizer : C.CoordinateIndex → Ω := Sum.elim C.x (fun _ => 1)

def IsMonomial (ψ : Ω) : Prop := ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, ψ = e * ∏ i, C.x i ^ a i

def IsMultipleOfFullMonomial (ψ : Ω) : Prop := ψ / ∏ i, C.x i ∈ C.R

def HasMonomialDenominators (A : Subalgebra k Ω) : Prop :=
  A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def IsAdaptedMonomial (ψ : Ω) : Prop := C.IsMonomial ψ ∧ (w ψ ≤ 1 → ψ ∈ C.R) ∧ (w ψ < 1 → C.IsMultipleOfFullMonomial ψ)

def IsDominatedBy (C' : ValuationChart w K) : Prop := C'.HasMonomialDenominators C.R ∧ ∀ i, C'.IsMonomial (C.x i)

def IsDualDerivations (d : C.CoordinateIndex → Derivation k K Ω) : Prop :=
  ∀ i j (f : K), (f : Ω) = C.coords j → d i f = if i = j then C.logNormalizer j else 0

def IsLogJacobian (C' : ValuationChart w K) (J : Ω) : Prop :=
  ∃ (e : C.CoordinateIndex ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k K Ω) (τ : C.CoordinateIndex → K), C'.IsDualDerivations d ∧
    (∀ i, (τ i : Ω) = C.coords i) ∧ J = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / C.logNormalizer i)

noncomputable def infLogJacobianNorm : ℝ≥0 := sInf {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}

def IsCenterOfFiniteType (κ : Subfield Ω) : Prop := ∃ B : Subalgebra k Ω, IsAffineModel κ w K B ∧ (C.R : Set Ω) = centerLocalization w B
end ValuationChart

def HasLocalMonomialization (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop :=
  ∀ A, IsAffineModel κ w K A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) →
    ∃ C : ValuationChart w K, C.IsCenterOfFiniteType κ ∧ C.HasMonomialDenominators A ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def IsFull (K : IntermediateField k Ω) : Prop :=
  ∀ (m : ℕ) (b : Fin m → K), (∀ a : Fin m → K, ∑ i, b i * a i ^ ringExpChar Ω = 0 → ∀ i, a i = 0) →
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : Fin m → K) (i : Fin m),
      c * Desingularization.restrict w K (a i) ^ ringExpChar Ω ≤ Desingularization.restrict w K (∑ j, b j * a j ^ ringExpChar Ω)

def HasIsometricConjugates (F : IntermediateField k Ω) : Prop :=
  ∀ a b : Ω, IsIntegral F a → aeval b (minpoly F a) = 0 → w b = w a

noncomputable def valDist (T : Ω) (E : IntermediateField k Ω) : ℝ≥0 := ⨅ c : E, w (T - c)

def SameRatRankResTrdeg (l K : IntermediateField k Ω) : Prop :=
  Desingularization.rationalRank (Desingularization.restrict w l) = Desingularization.rationalRank (Desingularization.restrict w K) ∧ Desingularization.residueTrdeg k (Desingularization.restrict w l) = Desingularization.residueTrdeg k (Desingularization.restrict w K)

def HasPosCorank (K : IntermediateField k Ω) : Prop :=
  ((Desingularization.rationalRank (Desingularization.restrict w K) + Desingularization.residueTrdeg k (Desingularization.restrict w K) : ℕ) : Cardinal.{u}) < Algebra.trdeg k K

def IsGaussVariable (K : IntermediateField k Ω) (a : Ω) : Prop :=
  a ≠ 0 ∧ ∀ G : Polynomial Ω, (∀ i, G.coeff i ∈ K) → ∀ i, w (G.coeff i) * w a ^ i ≤ w (G.eval a)

def IsImmediate (F L : IntermediateField k Ω) : Prop :=
  ∀ a ∈ L, a ≠ 0 → ∃ c ∈ F, w (a - c) < w a

end Desingularization.LogResolution.LocalMonomialization

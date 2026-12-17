import Desingularization.LocalUniformization.ResolutionAndUniformization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def centerSet (B : Subalgebra k Ω) : Set Ω := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}

def IsAffineModel (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (A : Subalgebra k Ω) : Prop :=
  ((∀ c ∈ κ, c ∈ A) ∧ (∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) ∧
      ∃ S : Finset Ω, A = Algebra.adjoin k ((κ : Set Ω) ∪ ↑S)) ∧
    (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

structure Chart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ w K B ∧ (R : Set Ω) = centerSet w B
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

namespace Chart
variable {w} {K K' : IntermediateField k Ω} (C : Chart w K)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.s

def coordinates : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim C.y C.W)

end Chart

end Desingularization.LogResolution.ValuationCenters

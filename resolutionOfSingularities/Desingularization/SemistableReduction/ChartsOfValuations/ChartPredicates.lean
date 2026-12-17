import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def localizationAtCenterSubalgebra (B : Subalgebra k Ω) : Subalgebra k Ω where
  carrier := localizationSetAtCenter w B
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by simp [h1, h1'], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    have h0' : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by simp [h1, h1'], by rw [div_add_div _ _ h0 h0']⟩
  algebraMap_mem' c := ⟨algebraMap k Ω c, B.algebraMap_mem c, 1, one_mem _, by simp, by simp⟩

def MemIdealSpan (R : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ a : ι → Ω, (∀ i, a i ∈ R) ∧ f = ∑ i, a i * z i

noncomputable def laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : Ω := ∏ i, u i ^ a i

def ResidueSeparableOver (R : Subalgebra k Ω) {s : ℕ} (W : Fin s → Ω) : Prop :=
  ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) k)[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1

def IsResidueMinpolyLift (R : Subalgebra k Ω) (z : Ω) (h : Polynomial Ω) : Prop :=
  h.Monic ∧ (∀ i, h.coeff i ∈ R) ∧ w (h.eval z) < 1 ∧ ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) →
    H.degree < h.degree → w (H.eval z) < 1 → ∀ i, w (H.coeff i) < 1

namespace MonomialChart
variable {w} {K K' : IntermediateField k Ω} (C : MonomialChart w K)

def HasMonomialDenominator (A : Subalgebra k Ω) (f : Ω) : Prop := ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def params : Fin C.r ⊕ Fin C.c → Ω := Sum.elim C.x C.y

def HasParameters {r c : ℕ} (x : Fin r → Ω) (y : Fin c → Ω) : Prop :=
  ∃ (hr : C.r = r) (hc : C.c = c), (∀ i, C.x i = x (Fin.cast hr i)) ∧ ∀ j, C.y j = y (Fin.cast hc j)

def HasResidueCoords {s : ℕ} (W : Fin s → Ω) : Prop := ∃ hs : C.s = s, ∀ l, C.W l = W (Fin.cast hs l)

def IsStandardEtale (θ : Ω) (G : (MvPolynomial C.CoordinateIndex k)[X]) : Prop :=
  G.Monic ∧ Irreducible G ∧ (G.map (MvPolynomial.aeval C.coordinates).toRingHom).eval θ = 0 ∧
    w ((derivative (G.map (MvPolynomial.aeval C.coordinates).toRingHom)).eval θ) = 1 ∧
    C.R = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range C.coordinates)))

def IsDescentOfAdjoin (C' : MonomialChart w K') (A : Subalgebra k Ω) (θ : Ω) : Prop :=
  C.HasMonomialDenominatorsOver A ∧
  (∀ f ∈ K, (f ∈ C.R ↔ f ∈ C'.R) ∧ (C.IsMonomial f ↔ C'.IsMonomial f) ∧ (C.IsMultipleOfFullMonomial f ↔ C'.IsMultipleOfFullMonomial f)) ∧
  (∃ hr : C'.r = C.r, ∀ i, ∃ e ∈ C'.R, w e = 1 ∧ C'.x i = e * C.x (Fin.cast hr i)) ∧
  (∀ β, C'.IsMonomial β → ∃ β₀ ∈ K, C.IsMonomial β₀ ∧ w β₀ = w β ∧ β / β₀ ∈ C'.R) ∧
  C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ})

def MinimalDegreeOrNormalDenominators (C' : MonomialChart w K') (K : IntermediateField k Ω) (A : Subalgebra k Ω) (N : ℕ) (θ : Ω) : Prop :=
  N ≤ (minpoly K θ).natDegree ∨ ∀ g ∈ K, IsIntegral A g → C'.HasMonomialDenominator A g

end MonomialChart
end Desingularization.SemistableReduction.LocalMonomialization

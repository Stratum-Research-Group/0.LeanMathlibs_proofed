import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def center (B : Subalgebra (valuationRing k w) Ω) : Subalgebra (valuationRing k w) Ω where
  carrier := valuationCenter w B
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by simp [h1, h1'], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    have h0' : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by simp [h1, h1'], by rw [div_add_div _ _ h0 h0']⟩
  algebraMap_mem' c := ⟨algebraMap (valuationRing k w) Ω c, B.algebraMap_mem c, 1, one_mem _, by simp, by simp⟩

variable {w} in
def initialIdeal (R : Subalgebra (valuationRing k w) Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ a : ι → Ω, (∀ i, a i ∈ R) ∧ f = ∑ i, a i * z i

variable {w} in
def initialIdealCenter (R : Subalgebra (valuationRing k w) Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ (ϖ : k) (a₀ : Ω) (a : ι → Ω), w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ R ∧ (∀ i, a i ∈ R) ∧
    f = algebraMap k Ω ϖ * a₀ + ∑ i, a i * z i

noncomputable def monomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : Ω := ∏ i, u i ^ a i

def IsResidueFieldSeparableOver (R : Subalgebra (valuationRing k w) Ω) {s : ℕ} (W : Fin s → Ω) : Prop :=
  ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) (valuationRing k w))[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1

def IsMinimalOverResidueField (R : Subalgebra (valuationRing k w) Ω) (z : Ω) (h : Polynomial Ω) : Prop :=
  h.Monic ∧ (∀ i, h.coeff i ∈ R) ∧ w (h.eval z) < 1 ∧ ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) →
    H.degree < h.degree → w (H.eval z) < 1 → ∀ i, w (H.coeff i) < 1

namespace MonomialChart
variable {w} {K K' : IntermediateField k Ω} (C : MonomialChart w K)

def HasDenominatorsIn (A : Subalgebra (valuationRing k w) Ω) (f : Ω) : Prop := ∃ b ∈ A, C.monomial b ∧ f * b ∈ A

def coordinatesXY : Fin C.r ⊕ Fin C.c → Ω := Sum.elim C.x C.y

def baseCoordinatesXY : Unit ⊕ Fin C.r ⊕ Fin C.c → Ω := Sum.elim (fun _ => C.x0) C.coordinatesXY

def HasUniformizer (π : k) (x0 : Ω) : Prop := C.π = π ∧ C.x0 = x0

def HasCoordinatesXY {r c : ℕ} (x : Fin r → Ω) (y : Fin c → Ω) : Prop :=
  ∃ (hr : C.r = r) (hc : C.c = c), (∀ i, C.x i = x (Fin.cast hr i)) ∧ ∀ j, C.y j = y (Fin.cast hc j)

def HasCoordinateW {s : ℕ} (W : Fin s → Ω) : Prop := ∃ hs : C.s = s, ∀ l, C.W l = W (Fin.cast hs l)

def IsStandard (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ C.base) ∧
    (∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ C.base) → F.eval θ = 0 →
      ∃ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ C.base) ∧ F = G * Q) ∧
    G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    C.R = center w (C.base ⊔ Algebra.adjoin (valuationRing k w) {θ})

def DescendsFrom (C' : MonomialChart w K') (A : Subalgebra (valuationRing k w) Ω) (θ : Ω) : Prop :=
  C.HasDenominatorsOver A ∧
  (∀ f ∈ K, (f ∈ C.R ↔ f ∈ C'.R) ∧ (C.monomial f ↔ C'.monomial f) ∧ (C.IsContainedInFull f ↔ C'.IsContainedInFull f)) ∧
  (∃ hr : C'.r = C.r, ∀ i, ∃ e ∈ C'.R, w e = 1 ∧ C'.x i = e * C.x (Fin.cast hr i)) ∧
  C'.π = C.π ∧ (∃ e ∈ C'.R, w e = 1 ∧ C'.x0 = e * C.x0) ∧
  (∀ β, C'.monomial β → ∃ β₀ ∈ K, C.monomial β₀ ∧ w β₀ = w β ∧ β / β₀ ∈ C'.R) ∧
  C'.R = center w (C.R ⊔ Algebra.adjoin (valuationRing k w) {θ})

def IsMinimalOrNormal (C' : MonomialChart w K') (K : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (N : ℕ) (θ : Ω) : Prop :=
  N ≤ (minpoly K θ).natDegree ∨ ∀ g ∈ K, IsIntegral A g → C'.HasDenominatorsIn A g

end MonomialChart
end Desingularization.SemistableReduction.RegularModels.LocalUniformization

import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def localizationAtCenterSubalgebra (B : Subalgebra (groundValuationRing k w) Ω) : Subalgebra (groundValuationRing k w) Ω where
  carrier := localizationAtCenter w B
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by simp [h1, h1'], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    have h0' : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by simp [h1, h1'], by rw [div_add_div _ _ h0 h0']⟩
  algebraMap_mem' c := ⟨algebraMap (groundValuationRing k w) Ω c, B.algebraMap_mem c, 1, one_mem _, by simp, by simp⟩

variable {w} in
def MemIdealSpan (R : Subalgebra (groundValuationRing k w) Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ a : ι → Ω, (∀ i, a i ∈ R) ∧ f = ∑ i, a i * z i

variable {w} in
def MemIdealSpanSupMaximalIdealOfBase (R : Subalgebra (groundValuationRing k w) Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ (ϖ : k) (a₀ : Ω) (a : ι → Ω), w (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ R ∧ (∀ i, a i ∈ R) ∧
    f = algebraMap k Ω ϖ * a₀ + ∑ i, a i * z i

noncomputable def laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : Ω := ∏ i, u i ^ a i

def ResidueSeparableOver (R : Subalgebra (groundValuationRing k w) Ω) {s : ℕ} (W : Fin s → Ω) : Prop :=
  ∀ f ∈ R, ∃ G : (MvPolynomial (Fin s) (groundValuationRing k w))[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1

def IsResidueMinpolyLift (R : Subalgebra (groundValuationRing k w) Ω) (z : Ω) (h : Polynomial Ω) : Prop :=
  h.Monic ∧ (∀ i, h.coeff i ∈ R) ∧ w (h.eval z) < 1 ∧ ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) →
    H.degree < h.degree → w (H.eval z) < 1 → ∀ i, w (H.coeff i) < 1

namespace ValuationChart
variable {w} {K K' : IntermediateField k Ω} (C : ValuationChart w K)

def HasMonomialDenominator (A : Subalgebra (groundValuationRing k w) Ω) (f : Ω) : Prop := ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def parameters : Fin C.r ⊕ Fin C.c → Ω := Sum.elim C.x C.y

def maxIdealGenerators : Unit ⊕ Fin C.r ⊕ Fin C.c → Ω := Sum.elim (fun _ => C.x0) C.parameters

def HasPiAndComplementaryParameter (π : k) (x0 : Ω) : Prop := C.π = π ∧ C.x0 = x0

def HasParameters {r c : ℕ} (x : Fin r → Ω) (y : Fin c → Ω) : Prop :=
  ∃ (hr : C.r = r) (hc : C.c = c), (∀ i, C.x i = x (Fin.cast hr i)) ∧ ∀ j, C.y j = y (Fin.cast hc j)

def HasResidueCoordinates {s : ℕ} (W : Fin s → Ω) : Prop := ∃ hs : C.s = s, ∀ l, C.W l = W (Fin.cast hs l)

def IsStandardEtalePresentation (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ i, G.coeff i ∈ C.baseAlgebra) ∧
    (∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ C.baseAlgebra) → F.eval θ = 0 →
      ∃ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ C.baseAlgebra) ∧ F = G * Q) ∧
    G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    C.R = localizationAtCenterSubalgebra w (C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ})

def IsDescentOf (C' : ValuationChart w K') (A : Subalgebra (groundValuationRing k w) Ω) (θ : Ω) : Prop :=
  C.HasMonomialDenominatorsOver A ∧
  (∀ f ∈ K, (f ∈ C.R ↔ f ∈ C'.R) ∧ (C.IsMonomial f ↔ C'.IsMonomial f) ∧ (C.IsGroundMaximalIdealMultiple f ↔ C'.IsGroundMaximalIdealMultiple f)) ∧
  (∃ hr : C'.r = C.r, ∀ i, ∃ e ∈ C'.R, w e = 1 ∧ C'.x i = e * C.x (Fin.cast hr i)) ∧
  C'.π = C.π ∧ (∃ e ∈ C'.R, w e = 1 ∧ C'.x0 = e * C.x0) ∧
  (∀ β, C'.IsMonomial β → ∃ β₀ ∈ K, C.IsMonomial β₀ ∧ w β₀ = w β ∧ β / β₀ ∈ C'.R) ∧
  C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ})

end ValuationChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

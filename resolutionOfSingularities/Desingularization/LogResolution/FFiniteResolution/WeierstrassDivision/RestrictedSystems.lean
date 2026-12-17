import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesDefs
import Desingularization.LogResolution.UniformizationStates.ClopenDiagonalNeighborhood
universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open Filter Topology

variable {Ω : Type u} [NontriviallyNormedField Ω] (F₁ : Subfield Ω)

def IsIntegralRestricted {e : ℕ} (φ : MvPowerSeries (Fin e) Ω) : Prop :=
  (∀ m, ‖MvPowerSeries.coeff m φ‖ ≤ 1) ∧ Tendsto (fun m => ‖MvPowerSeries.coeff m φ‖) cofinite (𝓝 0)

def ReducesToPolynomial {e : ℕ} (φ : MvPowerSeries (Fin e) Ω) (P : MvPolynomial (Fin e) F₁) : Prop :=
  ∀ m, ‖MvPowerSeries.coeff m φ - ((MvPolynomial.coeff m P : F₁) : Ω)‖ < 1

noncomputable def evalRestricted {e : ℕ} (φ : MvPowerSeries (Fin e) Ω) (Y : Fin e → Ω) : Ω :=
  ∑' m : Fin e →₀ ℕ, MvPowerSeries.coeff m φ * ∏ i, Y i ^ m i

def RestrictedSystemFiberFiniteNonempty : Prop :=
  ∀ (e : ℕ) (Φ : Fin e → MvPowerSeries (Fin e) Ω) (P : Fin e → MvPolynomial (Fin e) F₁) (y : Fin e → Ω)
    (k0 : Subfield F₁),
    (∀ i, IsIntegralRestricted (Φ i)) → (∀ i, ReducesToPolynomial F₁ (Φ i) (P i)) → (∀ i m, MvPolynomial.coeff m (P i) ∈ k0) →
    AlgebraicIndependent F₁ P →
    (∃ ybar : Fin e → F₁, (∀ i, ‖y i - (ybar i : Ω)‖ < 1) ∧ AlgebraicIndependent k0 ybar) →
    {Y : Fin e → Ω | (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ i, evalRestricted (Φ i) Y = y i}.Finite ∧
    {Y : Fin e → Ω | (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ i, evalRestricted (Φ i) Y = y i}.Nonempty

open scoped TensorProduct in
def ClopenNbhdDiagonalFiniteNontrivialBase (p : ℕ) : Prop :=
  ∀ (C N : Type u) [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [NormedAlgebra C N] [CharP C p]
    (U : Set (N ⊗[C] N → ℝ)), (∃ c : C, 1 < ‖c‖) →
    IsClopen ((↑) ⁻¹' U : Set (Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N)) →
    (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ U →
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U

def ClopenNbhdDiagonalFiniteExtendsToNontrivialBase (p : ℕ) : Prop := Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness.ClopenNbhdDiagonalFinite.{u} p → ClopenNbhdDiagonalFiniteNontrivialBase.{u} p

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

import Desingularization.WeakFactorization.Specialization.SmoothProjective
import Desingularization.WeakFactorization.BoundaryChamberChain.BoundaryChamberChains
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Specialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

set_option synthInstance.maxHeartbeats 400000

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def parameterIdeal (t : K) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R => _root_.Desingularization.LogRegularModels.spanIn R {t}

def IsParameterStratum (t : K) (R₀ : Subalgebra k K) (j : ℕ) : Prop :=
  0 < j ∧ ∃ C : _root_.Desingularization.LogRegularModels.LogCoordinates R₀ (_root_.Desingularization.LogRegularModels.spanIn R₀ {t}), (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧ C.c = 0 ∧ C.r = j

def maximalIdealOfPoint (R₀ : Subalgebra k K) : Ideal R₀ := idealAt R₀ (fun R => _root_.Desingularization.LogRegularModels.nonUnits R)

abbrev ResidueFieldOfPoint (R₀ : Subalgebra k K) : Type u := R₀ ⧸ maximalIdealOfPoint R₀

abbrev ResiduePolynomialRing (R₀ : Subalgebra k K) (n : ℕ) : Type u := MvPolynomial (Fin n) (ResidueFieldOfPoint R₀)

abbrev ResidueRationalFunctionField (R₀ : Subalgebra k K) (n : ℕ) : Type u := FractionRing (ResiduePolynomialRing R₀ n)

noncomputable def baseToResidueRationalFunctions (A₀ R₀ : Subalgebra k K) (h : A₀ ≤ R₀) (n : ℕ) : A₀ →+* ResidueRationalFunctionField R₀ n :=
  (algebraMap (ResiduePolynomialRing R₀ n) (ResidueRationalFunctionField R₀ n)).comp
    (MvPolynomial.C.comp ((Ideal.Quotient.mk (maximalIdealOfPoint R₀)).comp (Subalgebra.inclusion h).toRingHom))

def SameResidueClass (A₀ R₀ : Subalgebra k K) (h₀ : A₀ ≤ R₀) (n : ℕ) (R₁ : Subalgebra k K) (h₁ : A₀ ≤ R₁) (m : ℕ) : Prop :=
  ∃ e : ResidueRationalFunctionField R₀ n ≃+* ResidueRationalFunctionField R₁ m, ∀ a : A₀, e (baseToResidueRationalFunctions A₀ R₀ h₀ n a) = baseToResidueRationalFunctions A₀ R₁ h₁ m a

noncomputable def alternatingStratumCount (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (A₀ : Subalgebra k K) (R₁ : Subalgebra k K) (h₁ : A₀ ≤ R₁) (m : ℕ) :
    ℤ :=
  ∑ᶠ j : ℕ, (-1 : ℤ) ^ j *
    (Nat.card {R₀ : Subalgebra k K // R₀ ∈ V ∧ IsParameterStratum t R₀ (j + 1) ∧ ∃ h₀ : A₀ ≤ R₀, SameResidueClass A₀ R₀ h₀ j R₁ h₁ m} : ℤ)

structure ParameterSetting (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (A₀ : Subalgebra k K) : Prop where
  is_variety : _root_.Desingularization.LogRegularModels.IsNormalVariety V
  regular : IsRegularSpace V
  snc_parameter : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (parameterIdeal t) R
  base_le : ∀ R ∈ V, A₀ ≤ R
  parameter_mem_base : t ∈ A₀
  parameter_ne_zero : t ≠ 0

def ParameterSettingBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (A₀ : Subalgebra k K)
  (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K), ParameterSetting V t A₀ → IsPermissibleCenter V (parameterIdeal t) C → ParameterSetting (_root_.Desingularization.LogRegularModels.normalizedBlowup V C) t A₀

def AlternatingCountBlowupInvariant : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V : _root_.Desingularization.LogRegularModels.Model k K) (t : K) (A₀ : Subalgebra k K)
  (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K), ParameterSetting V t A₀ → IsPermissibleCenter V (parameterIdeal t) C →
  ∀ (R₁ : Subalgebra k K) (h₁ : A₀ ≤ R₁) (m : ℕ), alternatingStratumCount (_root_.Desingularization.LogRegularModels.normalizedBlowup V C) t A₀ R₁ h₁ m = alternatingStratumCount V t A₀ R₁ h₁ m

def AlternatingCountBoundaryChangeInvariant : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (t : K)
  (A₀ : Subalgebra k K) (X₁ X₂ : _root_.Desingularization.LogRegularModels.Model k K), ParameterSetting Y t A₀ → ZigzagWithBoundary Y π (parameterIdeal t) X₁ X₂ → ParameterSetting X₁ t A₀ →
  ParameterSetting X₂ t A₀ ∧ ∀ (R₁ : Subalgebra k K) (h₁ : A₀ ≤ R₁) (m : ℕ), alternatingStratumCount X₁ t A₀ R₁ h₁ m = alternatingStratumCount X₂ t A₀ R₁ h₁ m

def AlternatingCountBirationalInvariant : Prop := ∀ [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
  (X X' W : _root_.Desingularization.LogRegularModels.Model k K) (I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (t : K) (A₀ : Subalgebra k K),
  ParameterSetting X t A₀ → ParameterSetting X' t A₀ → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X' I' → W = _root_.Desingularization.LogRegularModels.normalizedBlowup X I → W = _root_.Desingularization.LogRegularModels.normalizedBlowup X' I' → ParameterSetting W t A₀ →
  ∀ (R₁ : Subalgebra k K) (h₁ : A₀ ≤ R₁) (m : ℕ), alternatingStratumCount X t A₀ R₁ h₁ m = alternatingStratumCount X' t A₀ R₁ h₁ m

end Desingularization.WeakFactorization.Specialization

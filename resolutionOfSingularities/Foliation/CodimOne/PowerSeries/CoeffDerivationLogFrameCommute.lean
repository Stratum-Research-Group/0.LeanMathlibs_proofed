import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

section CoeffDerFacts

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A] {σ : Type w}

theorem coeff_coeffwiseDerivation (D : Derivation k A A) (f : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    coeff n (coeffwiseDerivation D f) = D (coeff n f) := rfl

theorem coeffwiseDerivation_C (D : Derivation k A A) (a : A) :
    coeffwiseDerivation D (C a : MvPowerSeries σ A) = C (D a) := by
  classical
  ext n
  rw [coeff_coeffwiseDerivation, coeff_C, coeff_C]
  split_ifs <;> simp

theorem coeffwiseDerivation_X (D : Derivation k A A) (i : σ) : coeffwiseDerivation D (X i : MvPowerSeries σ A) = 0 := by
  classical
  ext n
  rw [coeff_coeffwiseDerivation, coeff_X, map_zero]
  split_ifs <;> simp

theorem coeffwiseDerivation_pderiv (D : Derivation k A A) (i : σ) (f : MvPowerSeries σ A) :
    coeffwiseDerivation D (MvPowerSeries.pderiv (R := A) i f) = MvPowerSeries.pderiv (R := A) i (coeffwiseDerivation D f) := by
  ext n
  rw [coeff_coeffwiseDerivation, coeff_pderiv, coeff_pderiv, coeff_coeffwiseDerivation, D.leibniz, smul_eq_mul, smul_eq_mul]
  have h : D ((n i : A) + 1) = 0 := by
    rw [show ((n i : A) + 1) = ((n i + 1 : ℕ) : A) by push_cast; rfl, D.map_natCast]
  rw [h, MulZeroClass.mul_zero, zero_add, mul_comm]

theorem coeffwiseDerivation_X_mul (D : Derivation k A A) (i : σ) (g : MvPowerSeries σ A) :
    coeffwiseDerivation D (X i * g) = X i * coeffwiseDerivation D g := by
  rw [Derivation.leibniz, coeffwiseDerivation_X, smul_zero, add_zero, smul_eq_mul]

end CoeffDerFacts

section KFrame

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {σ τ : Type w} [DecidableEq σ]

theorem baseFieldLogFrame_inl (B : Finset σ) (cf : TranscendenceFrame k K τ) (j : σ) :
    baseFieldLogFrame k K B cf (Sum.inl j) = (logFrameDerivation K B j).restrictScalars k := rfl

theorem baseFieldLogFrame_inr (B : Finset σ) (cf : TranscendenceFrame k K τ) (s : τ) :
    baseFieldLogFrame k K B cf (Sum.inr s) = coeffwiseDerivation (cf.dualDerivation s) := rfl

theorem coeffwiseDerivation_logFrameDerivation (B : Finset σ) (D : Derivation k K K) (j : σ) (f : MvPowerSeries σ K) :
    coeffwiseDerivation D (logFrameDerivation K B j f) = logFrameDerivation K B j (coeffwiseDerivation D f) := by
  unfold logFrameDerivation
  split_ifs
  · rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, coeffwiseDerivation_X_mul, coeffwiseDerivation_pderiv]
  · exact coeffwiseDerivation_pderiv D j f

theorem baseFieldLogFrame_lie_eq_zero (B : Finset σ) (cf : TranscendenceFrame k K τ) (hcf : ∀ s r, ⁅cf.dualDerivation s, cf.dualDerivation r⁆ = 0)
    (a b : σ ⊕ τ) : ⁅baseFieldLogFrame k K B cf a, baseFieldLogFrame k K B cf b⁆ = 0 := by
  have hmix : ∀ (i : σ) (s : τ), ⁅baseFieldLogFrame k K B cf (Sum.inl i), baseFieldLogFrame k K B cf (Sum.inr s)⁆ = 0 := by
    intro i s
    refine Derivation.ext fun f => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply, baseFieldLogFrame_inl, baseFieldLogFrame_inr,
      Derivation.coe_restrictScalars, coeffwiseDerivation_logFrameDerivation, sub_self]
  rcases a with i | s <;> rcases b with j | r
  · refine Derivation.ext fun f => ?_
    have := congrArg (fun E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) => E f) (logFrameDerivation_lie_eq_zero (K := K) B i j)
    simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
    rw [Derivation.commutator_apply, Derivation.zero_apply, baseFieldLogFrame_inl, baseFieldLogFrame_inl,
      Derivation.coe_restrictScalars, Derivation.coe_restrictScalars]
    exact this
  · exact hmix i r
  · rw [← lie_skew, hmix j s, neg_zero]
  · refine Derivation.ext fun f => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply, baseFieldLogFrame_inr, baseFieldLogFrame_inr]
    ext n
    rw [map_sub, coeff_coeffwiseDerivation, coeff_coeffwiseDerivation, coeff_coeffwiseDerivation, coeff_coeffwiseDerivation, map_zero,
      ← Derivation.commutator_apply, hcf s r, Derivation.zero_apply]

end KFrame

theorem absoluteLogFrameCommutes : AbsoluteLogFrameCommutes.{u, v, w} := by
  intro k _ K _ _ σ τ _ B cf hcf a b
  refine ⟨baseFieldLogFrame_lie_eq_zero B cf hcf a b, ?_⟩
  show ⁅fractionRingDerivation (baseFieldLogFrame k K B cf a), fractionRingDerivation (baseFieldLogFrame k K B cf b)⁆ = 0
  rw [← fractionRingDerivation_lie, baseFieldLogFrame_lie_eq_zero B cf hcf a b, fractionRingDerivation_zero]

end Foliation.CodimOne.PowerSeries

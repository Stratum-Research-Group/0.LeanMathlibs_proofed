import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

open MvPolynomial

variable {B : Type*} {ι : Type*} {R : Type*} [CommRing B] [CommRing R] [Algebra B R]

theorem derivative_mem (I : Ideal (MvPolynomial ι B))
    (D : Derivation B (MvPolynomial ι B) (MvPolynomial ι B)) (h : ∀ i, D (X i) ∈ I)
    (p : MvPolynomial ι B) : D p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact I.add_mem (I.mul_mem_left _ (h i)) (I.mul_mem_left _ hp)

structure NewtonIterationData (I : Ideal (MvPolynomial ι B)) (ϖ : B) (hh : ι → MvPolynomial ι B) : Prop where
  inj : ∀ k ∈ I, (∀ i, pderiv i k ∈ I) → k ∈ I ^ 2
  mem : ∀ i, hh i ∈ I
  diag : ∀ i, pderiv i (hh i) - C ϖ ∈ I
  off : ∀ i j, i ≠ j → pderiv j (hh i) ∈ I

theorem NewtonIterationData.eval_newtonStep_mem_sq {I : Ideal (MvPolynomial ι B)} {ϖ : B} {hh : ι → MvPolynomial ι B}
    (N : NewtonIterationData I ϖ hh) {h : MvPolynomial ι B} (hI : h ∈ I) :
    C ϖ * h - mkDerivation B hh h ∈ I ^ 2 := by
  have hD : ∀ p, mkDerivation B hh p ∈ I := derivative_mem I _ (fun i => by
    rw [mkDerivation_X]
    exact N.mem i)
  refine N.inj _ (I.sub_mem (I.mul_mem_left _ hI) (hD h)) (fun i => ?_)
  have hE := derivative_mem I (⁅pderiv i, mkDerivation B hh⁆ - ϖ • pderiv i) (fun j => by
    rw [Derivation.sub_apply, Derivation.commutator_apply, Derivation.smul_apply, mkDerivation_X]
    by_cases hij : i = j
    · subst hij
      rw [pderiv_X_self, Derivation.map_one_eq_zero, sub_zero, smul_eq_C_mul, mul_one]
      exact N.diag i
    · rw [pderiv_X_of_ne (Ne.symm hij), map_zero, sub_zero, smul_zero, sub_zero]
      exact N.off j i (Ne.symm hij)) h
  rw [Derivation.sub_apply, Derivation.commutator_apply, Derivation.smul_apply,
    smul_eq_C_mul] at hE
  have h2 := hD (pderiv i h)
  have hrw : pderiv i (C ϖ * h - mkDerivation B hh h) =
      -((pderiv i (mkDerivation B hh h) - mkDerivation B hh (pderiv i h) - C ϖ * pderiv i h)
        + mkDerivation B hh (pderiv i h)) := by
    rw [map_sub, pderiv_C_mul]
    ring
  rw [hrw]
  exact I.neg_mem (I.add_mem hE h2)

theorem eval_add_sub_derivative_mul_mem_sq [Algebra (MvPolynomial ι B) R] [IsScalarTower B (MvPolynomial ι B) R]
    (J : Ideal R) (c : ι → R) (hc : ∀ i, c i ∈ J) (g' : MvPolynomial ι B →ₐ[B] R)
    (hg' : ∀ i, g' (X i) = algebraMap (MvPolynomial ι B) R (X i) - c i) (p : MvPolynomial ι B) :
    g' p - algebraMap (MvPolynomial ι B) R p ∈ J ∧
      g' p - algebraMap (MvPolynomial ι B) R p + mkDerivation B c p ∈ J ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hCa : g' (C a) = algebraMap (MvPolynomial ι B) R (C a) := by
      rw [← MvPolynomial.algebraMap_eq, g'.commutes, ← IsScalarTower.algebraMap_apply]
    simp [hCa]
  | add p q hp hq =>
    constructor
    · have hs := J.add_mem hp.1 hq.1
      simp only [map_add]
      convert hs using 1
      ring
    · have hs := (J ^ 2).add_mem hp.2 hq.2
      simp only [map_add]
      convert hs using 1
      ring
  | mul_X p i hp =>
    rw [Derivation.leibniz, mkDerivation_X, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      hg']
    constructor
    · have hs := J.sub_mem (J.mul_mem_right (algebraMap (MvPolynomial ι B) R (X i)) hp.1)
        (J.mul_mem_left (g' p) (hc i))
      convert hs using 1
      ring
    · have hs := (J ^ 2).sub_mem
        ((J ^ 2).mul_mem_right (algebraMap (MvPolynomial ι B) R (X i)) hp.2)
        (by rw [sq]; exact Ideal.mul_mem_mul hp.1 (hc i))
      convert hs using 1
      ring

theorem NewtonIterationData.exists_next_approx {I : Ideal (MvPolynomial ι B)} {ϖ : B} {hh : ι → MvPolynomial ι B}
    (N : NewtonIterationData I ϖ hh) (hϖ : ∀ r : R, algebraMap B R ϖ * r = 0 → r = 0) (e : R)
    (g : MvPolynomial ι B →ₐ[B] R)
    (hg : ∀ h ∈ I, g h ∈ Ideal.span {algebraMap B R ϖ ^ 2 * e}) :
    ∃ g' : MvPolynomial ι B →ₐ[B] R,
      (∀ h ∈ I, g' h ∈ Ideal.span {algebraMap B R ϖ ^ 2 * e ^ 2}) ∧
      ∀ p, g' p - g p ∈ Ideal.span {algebraMap B R ϖ * e} := by
  set w := algebraMap B R ϖ with hw
  let _ : Algebra (MvPolynomial ι B) R := g.toRingHom.toAlgebra
  have : IsScalarTower B (MvPolynomial ι B) R :=
    IsScalarTower.of_algebraMap_eq (fun b => (g.commutes b).symm)
  have halg : ∀ p, algebraMap (MvPolynomial ι B) R p = g p := fun _ => rfl
  have hc : ∀ i, ∃ c : R, g (hh i) = w * c ∧ c ∈ Ideal.span {w * e} := fun i => by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hg _ (N.mem i))
    exact ⟨a * (w * e), by rw [← ha]; ring,
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
  choose c hc1 hc2 using hc
  refine ⟨aeval (fun i => g (X i) - c i), fun h hI => ?_, fun p => ?_⟩
  · have hT := (eval_add_sub_derivative_mul_mem_sq (Ideal.span {w * e}) c hc2 (aeval (fun i => g (X i) - c i))
      (fun i => by rw [aeval_X, halg]) h).2
    rw [halg, Ideal.span_singleton_pow] at hT
    have hder : ϖ • mkDerivation B c =
        (Algebra.linearMap (MvPolynomial ι B) R).compDer (mkDerivation B hh) :=
      derivation_ext (fun i => by
        have h0 : (Algebra.linearMap (MvPolynomial ι B) R).compDer (mkDerivation B hh) (X i) =
            g (mkDerivation B hh (X i)) := rfl
        rw [Derivation.smul_apply, mkDerivation_X, h0, mkDerivation_X, hc1, Algebra.smul_def])
    have hder' : w * mkDerivation B c h = g (mkDerivation B hh h) := by
      have h0 : (Algebra.linearMap (MvPolynomial ι B) R).compDer (mkDerivation B hh) h =
          g (mkDerivation B hh h) := rfl
      rw [← h0, ← hder, Derivation.smul_apply, Algebra.smul_def]
    have hsq : g (C ϖ * h - mkDerivation B hh h) ∈ Ideal.span {(w ^ 2 * e) ^ 2} := by
      rw [← Ideal.span_singleton_pow]
      have h1 : I ≤ (Ideal.span {w ^ 2 * e}).comap g := fun x hx => hg x hx
      exact Ideal.le_comap_pow _ 2 (Ideal.pow_right_mono h1 2 (N.eval_newtonStep_mem_sq hI))
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hsq
    have hgC : g (C ϖ) = w := by rw [← MvPolynomial.algebraMap_eq, g.commutes]
    have hz : g h - mkDerivation B c h = a * (w ^ 3 * e ^ 2) := by
      have hzero := hϖ (g h - mkDerivation B c h - a * (w ^ 3 * e ^ 2)) (by
        rw [map_sub, map_mul, hgC, ← hder'] at ha
        linear_combination -ha)
      exact sub_eq_zero.1 hzero
    have h3 : g h - mkDerivation B c h ∈ Ideal.span {w ^ 2 * e ^ 2} :=
      Ideal.mem_span_singleton'.2 ⟨a * w, by rw [hz]; ring⟩
    have h4 : (w * e) ^ 2 = w ^ 2 * e ^ 2 := by ring
    rw [h4] at hT
    have hsum := Ideal.add_mem _ hT h3
    convert hsum using 1
    ring
  · have hT := (eval_add_sub_derivative_mul_mem_sq (Ideal.span {w * e}) c hc2 (aeval (fun i => g (X i) - c i))
      (fun i => by rw [aeval_X, halg]) p).1
    rwa [halg] at hT

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

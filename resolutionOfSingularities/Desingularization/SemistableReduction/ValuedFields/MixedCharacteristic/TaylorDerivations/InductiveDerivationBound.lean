import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.NewtonIteration
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPolynomial Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

variable {B : Type*} {ι : Type*} {S : Type*} [CommRing B] [CommRing S] [Algebra B S]

theorem derivation_mem [Algebra (MvPolynomial ι B) S] (𝔟 : Ideal S)
    (D : Derivation B (MvPolynomial ι B) S) (h : ∀ i, D (X i) ∈ 𝔟) (p : MvPolynomial ι B) :
    D p ∈ 𝔟 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact 𝔟.add_mem hp hq
  | mul_X p i hp =>
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    exact 𝔟.add_mem (𝔟.mul_mem_left _ (h i)) (𝔟.mul_mem_left _ hp)

theorem isUnit_succ {I : Ideal (MvPolynomial ι B)} {ϖ : B} {hh : ι → MvPolynomial ι B}
    (N : NewtonIterationData I ϖ hh) (u : S) (hu : u * algebraMap B S ϖ = 1) (𝔞 𝔟 : Ideal S)
    (hab : 𝔞 ^ 2 ≤ 𝔟) (g : MvPolynomial ι B →ₐ[B] S) (hg : ∀ h ∈ I, g h ∈ 𝔞) (c : ι → S)
    (hc : ∀ i, c i ∈ 𝔞) (hc' : ∀ i, algebraMap B S ϖ * c i - g (hh i) ∈ 𝔟)
    {h : MvPolynomial ι B} (hI : h ∈ I) :
    (aeval (fun i => g (X i) - c i) : MvPolynomial ι B →ₐ[B] S) h ∈ 𝔟 := by
  let _ : Algebra (MvPolynomial ι B) S := g.toRingHom.toAlgebra
  have : IsScalarTower B (MvPolynomial ι B) S :=
    IsScalarTower.of_algebraMap_eq (fun b => (g.commutes b).symm)
  have halg : ∀ p, algebraMap (MvPolynomial ι B) S p = g p := fun _ => rfl
  have hT := hab (eval_add_sub_derivative_mul_mem_sq 𝔞 c hc (aeval (fun i => g (X i) - c i))
    (fun i => by rw [aeval_X, halg]) h).2
  rw [halg] at hT
  have hcomp : ∀ p, (Algebra.linearMap (MvPolynomial ι B) S).compDer (mkDerivation B hh) p =
      g (mkDerivation B hh p) := fun _ => rfl
  have hE := derivation_mem 𝔟 (ϖ • mkDerivation B c -
      (Algebra.linearMap (MvPolynomial ι B) S).compDer (mkDerivation B hh)) (fun i => by
    rw [Derivation.sub_apply, Derivation.smul_apply, mkDerivation_X, hcomp, mkDerivation_X,
      Algebra.smul_def]
    exact hc' i) h
  rw [Derivation.sub_apply, Derivation.smul_apply, hcomp, Algebra.smul_def] at hE
  have hsq : g (C ϖ * h - mkDerivation B hh h) ∈ 𝔟 := by
    have h1 : I ≤ 𝔞.comap g := fun x hx => hg x hx
    exact hab (Ideal.le_comap_pow _ 2 (Ideal.pow_right_mono h1 2 (N.eval_newtonStep_mem_sq hI)))
  have hgC : g (C ϖ) = algebraMap B S ϖ := by rw [← MvPolynomial.algebraMap_eq, g.commutes]
  rw [map_sub, map_mul, hgC] at hsq
  have h2 : g h - mkDerivation B c h ∈ 𝔟 := by
    have := 𝔟.mul_mem_left u (𝔟.sub_mem hsq hE)
    have e : u * (algebraMap B S ϖ * g h - g (mkDerivation B hh h) -
        (algebraMap B S ϖ * mkDerivation B c h - g (mkDerivation B hh h))) =
        (u * algebraMap B S ϖ) * (g h - mkDerivation B c h) := by ring
    rwa [e, hu, one_mul] at this
  have := 𝔟.add_mem hT h2
  convert this using 1; ring

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

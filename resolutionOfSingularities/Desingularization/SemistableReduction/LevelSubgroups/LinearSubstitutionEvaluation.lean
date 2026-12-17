import Desingularization.SemistableReduction.LevelSubgroups.TriangularExpansion
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

variable {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*}

lemma basisCoeffComponent_monomial (B : Module.Basis ι κ R) (b : ι) {σ : Type*} (u : σ →₀ ℕ) (a : R) :
    basisCoeffComponent B b (monomial u a) = monomial u (B.repr a b) := by
  classical
  ext β
  rw [coeff_basisCoeffComponent, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

lemma basisCoeffComponent_aeval_map (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r) (B : Module.Basis ι κ R)
    (b : ι) {M m : ℕ} (y : Fin m → MvPolynomial (Fin M) κ) (P : MvPolynomial (Fin m) R) :
    basisCoeffComponent B b (aeval (fun i => map φ (y i)) P) = aeval y (basisCoeffComponent B b P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [aeval_monomial, basisCoeffComponent_monomial, aeval_monomial, algebraMap_eq, algebraMap_eq]
    have : (u.prod fun i k => (map φ (y i)) ^ k) = map φ (u.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp only [map_pow]
    rw [this, basisCoeffComponent_C_mul_map φ hs, smul_eq_C_mul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

lemma aeval_sub_aeval_mem_of_sub_mem {m : ℕ} {S : Type*} [CommRing S] [Algebra R S] (𝔞 : Ideal S) (x x' : Fin m → S)
    (h : ∀ i, x i - x' i ∈ 𝔞) (P : MvPolynomial (Fin m) R) : aeval x P - aeval x' P ∈ 𝔞 := by
  rw [← Ideal.Quotient.eq]
  have e1 : ∀ z : Fin m → S, Ideal.Quotient.mk 𝔞 (aeval z P) =
      aeval (fun i => Ideal.Quotient.mkₐ R 𝔞 (z i)) P :=
    fun z => comp_aeval_apply z (Ideal.Quotient.mkₐ R 𝔞) P
  have hx : (fun i => Ideal.Quotient.mkₐ R 𝔞 (x i)) = fun i => Ideal.Quotient.mkₐ R 𝔞 (x' i) := by
    funext i; rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]; exact h i
  rw [e1, e1, hx]

lemma aeval_linearSubst {M m : ℕ} (Θ : Matrix (Fin m) (Fin m) R) (x : Fin m → MvPolynomial (Fin M) R)
    (P : MvPolynomial (Fin m) R) :
    aeval x (linearSubst Θ P) = aeval (fun a => ∑ l, C (Θ a l) * x l) P := by
  rw [linearSubst, comp_aeval_apply]
  refine congrArg (fun f => aeval f P) (funext fun a => ?_)
  simp [map_sum, algebraMap_eq]

lemma aeval_linearSubst_map_map {M m : ℕ} (φ₂ : κ →+* R) (g : Matrix (Fin M) (Fin M) R)
    (y : Fin m → MvPolynomial (Fin M) κ) (Q : MvPolynomial (Fin m) κ) :
    aeval (fun i => linearSubst g (map φ₂ (y i))) (map φ₂ Q) = linearSubst g (map φ₂ (aeval y Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [linearSubst, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

end Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm

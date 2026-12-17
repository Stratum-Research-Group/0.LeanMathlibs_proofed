import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement
import Foliation.Curves.GlobalStep.KummerGaloisTransitive
import Foliation.Curves.GlobalStep.TransportAlongAutomorphism
import Foliation.Curves.GlobalStep.UnitMulDerivationGood
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Curves.GlobalStep.ModelIdealBasics
import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Compat.Families.GenericTranslateExistence

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def conjSymmDerivation (τ : L ≃ₐ[k] L) (δ : Derivation k L L) : Derivation k L L where
  toLinearMap := (τ.symm.toLinearMap.comp δ.toLinearMap).comp τ.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (δ (τ (x * y))) = x • τ.symm (δ (τ y)) + y • τ.symm (δ (τ x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

def conjDerivation (τ : L ≃ₐ[k] L) (δ : Derivation k L L) : Derivation k L L where
  toLinearMap := (τ.toLinearMap.comp δ.toLinearMap).comp τ.symm.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ (δ (τ.symm (x * y))) = x • τ (δ (τ.symm y)) + y • τ (δ (τ.symm x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem conjSymmDerivation_apply (τ : L ≃ₐ[k] L) (δ : Derivation k L L) (x : L) : conjSymmDerivation τ δ x = τ.symm (δ (τ x)) := rfl
theorem conjDerivation_apply (τ : L ≃ₐ[k] L) (δ : Derivation k L L) (x : L) : conjDerivation τ δ x = τ (δ (τ.symm x)) := rfl

theorem derivation_eq_zero_of_pow_eq_one [CharZero L] (δ : Derivation k L L) {m : ℕ} (hm : 0 < m) {ω : L} (hω : ω ^ m = 1) :
    δ ω = 0 := by
  have h := δ.leibniz_pow ω m
  rw [hω, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at h
  have hω0 : ω ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; exact zero_ne_one hω
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact absurd h1 (Nat.cast_ne_zero.2 hm.ne')
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ hω0)
    · exact h2

theorem mem_of_forall_mem_localizationAt_maximal {Ot : Subalgebra k L} {x : L} (h : ∀ M : Ideal Ot, M.IsMaximal → x ∈ localizationAt Ot M) :
    x ∈ Ot := by
  let I : Ideal Ot :=
    { carrier := {b | (b : L) * x ∈ Ot}
      add_mem' := fun {a b} ha hb => by
        show ((a : L) + b) * x ∈ Ot
        rw [add_mul]; exact Ot.add_mem ha hb
      zero_mem' := by show (0 : L) * x ∈ Ot; rw [zero_mul]; exact Ot.zero_mem
      smul_mem' := fun c b hb => by
        show ((c : L) * b) * x ∈ Ot
        rw [mul_assoc]; exact Ot.mul_mem c.2 hb }
  by_cases hI : I = ⊤
  · have h1 : (1 : Ot) ∈ I := hI ▸ Submodule.mem_top
    have h2 : ((1 : Ot) : L) * x ∈ Ot := h1
    simpa using h2
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨b, c, hc, hx⟩ := Desingularization.SemistableReduction.BallFamilies.LiftSeries.exists_eq_div_of_mem_localizationAt hM.isPrime (h M hM)
    have hc0 := Desingularization.SemistableReduction.BallFamilies.LiftSeries.coe_ne_zero_of_not_mem hc
    have hcx : (c : L) * x = b := by rw [hx]; field_simp
    have hcI : c ∈ I := by show (c : L) * x ∈ Ot; rw [hcx]; exact b.2
    exact absurd (hIM hcI) hc

end

section
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem algEquiv_div_self_pow_eq_one (ρ : L ≃ₐ[K] L) {x : L} (hx : x ≠ 0) {m : ℕ} {b : K} (hb : x ^ m = algebraMap K L b) :
    ρ x = (ρ x / x) * x ∧ (ρ x / x) ^ m = 1 := by
  refine ⟨(div_mul_cancel₀ _ hx).symm, ?_⟩
  rw [div_pow, ← map_pow, hb, ρ.commutes, ← hb, div_self (pow_ne_zero _ hx)]

theorem prod_pow_pow_eq_algebraMap_prod {r' m : ℕ} (G : Fin r' → K) (n : Fin r' → L) (hn : ∀ i, n i ^ m = algebraMap K L (G i))
    (e : Fin r' → ℕ) : (∏ i, n i ^ e i) ^ m = algebraMap K L (∏ i, G i ^ e i) := by
  rw [← Finset.prod_pow, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hn i, map_pow]

theorem prod_zpow_pow_eq_algebraMap_prod {r' m : ℕ} (G : Fin r' → K) (n : Fin r' → L) (hn : ∀ i, n i ^ m = algebraMap K L (G i))
    (e : Fin r' → ℤ) : (∏ i, n i ^ e i) ^ m = algebraMap K L (∏ i, G i ^ e i) := by
  rw [← Finset.prod_pow, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn i, map_zpow₀]

end

end Foliation.Curves.GlobalStep

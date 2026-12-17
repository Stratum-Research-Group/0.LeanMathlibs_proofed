import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DerivationPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DerivativeVectors
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section

variable {p n : ℕ} {S : Type u} [CommRing S]

theorem exists_monomial_eq_logFactor_mul (C : StrictLogChart p n S) (k : Fin n) : ∃ u, C.monomial = C.logFactor k * u := by
  classical
  unfold StrictLogChart.logFactor
  split_ifs with hk
  · have h1 : C.coord k ∣ C.coord k ^ C.α k := dvd_pow_self _ (by have := C.α_pos k hk; omega)
    have h2 : C.coord k ^ C.α k ∣ C.monomial := Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i) (Finset.mem_univ k)
    exact h1.trans h2
  · exact ⟨C.monomial, (one_mul _).symm⟩

theorem logDerivation_monomial (C : StrictLogChart p n S) (hp : p.Prime) (k : Fin n) : C.logDerivation hp k C.monomial = C.monomial * (C.α k : S) := by
  classical
  have hsplit : C.monomial = C.coord k ^ C.α k * ∏ i ∈ Finset.univ.erase k, C.coord i ^ C.α i :=
    (Finset.mul_prod_erase Finset.univ (fun i => C.coord i ^ C.α i) (Finset.mem_univ k)).symm
  have hrest : C.logDerivation hp k (∏ i ∈ Finset.univ.erase k, C.coord i ^ C.α i) = 0 := by
    refine map_prod_eq_zero_of_leibniz (RingHom.id S) (C.logDerivation hp k).toLinearMap.toAddMonoidHom
      (fun a b => by simp [Derivation.leibniz]) _ _ fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    show C.logDerivation hp k (C.coord i ^ C.α i) = 0
    rw [Derivation.leibniz_pow, StrictLogChart.logDerivation_coord, if_neg hik, smul_zero, smul_zero]
  rw [hsplit, Derivation.leibniz, hrest, smul_zero, zero_add, Derivation.leibniz_pow, StrictLogChart.logDerivation_coord, if_pos rfl,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  unfold StrictLogChart.logFactor
  split_ifs with hk
  · obtain ⟨a, ha⟩ : ∃ a, C.α k = a + 1 := ⟨C.α k - 1, by have := C.α_pos k hk; omega⟩
    rw [ha, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  · rw [C.α_zero k hk]
    simp

theorem mk_mem_jacobson_bot_of_isAdicComplete {I : Ideal S} (hI : IsAdicComplete I S) {x : S} (hx : x ∈ I) (J : Ideal S) :
    Ideal.Quotient.mk J x ∈ (⊥ : Ideal (S ⧸ J)).jacobson := by
  have hj : x ∈ (⊥ : Ideal S).jacobson := @IsAdicComplete.le_jacobson_bot S _ I hI x hx
  rw [Ideal.mem_jacobson_bot] at hj ⊢
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simpa using (hj y).map (Ideal.Quotient.mk J)

theorem monomial_mem_span_natCast_prod_coordMap_pow (C : StrictLogChart p n S) :
    C.monomial ∈ Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i} :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem natCast_mem_span_natCast_prod_coordMap_pow (C : StrictLogChart p n S) :
    (p : S) ∈ Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i} :=
  Ideal.subset_span (Set.mem_insert _ _)

end

def derivSpanSubmodule {S : Type u} [CommRing S] (FF : S) {n : ℕ} (D : Fin n → Derivation ℤ S S) {r : ℕ} (ct : Fin r → S) :
    Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF}) :=
  Submodule.span _ (insert (derivVector FF D FF) (Set.range fun k => derivVector FF D (ct k)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

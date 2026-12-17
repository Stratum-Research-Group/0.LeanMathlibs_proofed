import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DerivativeVectors
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

section

variable {S : Type u} [CommRing S] {FF : S} {n : ℕ} {D : Fin n → Derivation ℤ S S}
variable {N : Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF})}

theorem iInf_pow_smul_eq_bot_of_mem_jacobson [IsNoetherianRing (S ⧸ Ideal.span {FF})] (x : S ⧸ Ideal.span {FF})
    (hx : x ∈ (⊥ : Ideal (S ⧸ Ideal.span {FF})).jacobson) :
    (⨅ k : ℕ, (Ideal.span {x}) ^ k • (⊤ : Submodule (S ⧸ Ideal.span {FF}) ((Fin n → S ⧸ Ideal.span {FF}) ⧸ N))) = ⊥ :=
  Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ ((Ideal.span_singleton_le_iff_mem _).2 (by simpa only [Ideal.jacobson_bot] using hx))

noncomputable def quotientSurjInv : S ⧸ Ideal.span {FF} → S := Function.surjInv Ideal.Quotient.mk_surjective

theorem mk_quotientSurjInv (q : S ⧸ Ideal.span {FF}) : Ideal.Quotient.mk (Ideal.span {FF}) (quotientSurjInv q) = q :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective q

theorem powSmulDerivMem_zero_of_isPAdicPBasisPair (hFF : derivVector FF D FF ∈ N) (p : ℕ) (hp : 0 < p) {Λ : Type v} [CommRing Λ] {d : ℕ} (c : Fin d → Λ)
    (hF : NilpotentLifting.IsPAdicPBasisPair p c) (ψ : Λ →+* S ⧸ Ideal.span {FF}) (w : S ⧸ Ideal.span {FF})
    (hc : ∀ i, PowSmulDerivMem (D := D) N w 0 (ψ (c i)))
    (hsep : (⨅ k : ℕ, (Ideal.span {((p : ℕ) : S ⧸ Ideal.span {FF})}) ^ k •
      (⊤ : Submodule (S ⧸ Ideal.span {FF}) ((Fin n → S ⧸ Ideal.span {FF}) ⧸ N))) = ⊥)
    (l : Λ) : PowSmulDerivMem (D := D) N w 0 (ψ l) := by
  let δ : Λ →+ (Fin n → S ⧸ Ideal.span {FF}) ⧸ N :=
    { toFun := fun a => N.mkQ (derivVector FF D (quotientSurjInv (ψ a)))
      map_zero' := by
        show N.mkQ _ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have := derivVector_sub_mem_of_mk_eq N hFF (s := quotientSurjInv (ψ 0)) (s' := 0) (by rw [mk_quotientSurjInv, map_zero, map_zero])
        have h0 : derivVector FF D (0 : S) = 0 := by funext k; simp [derivVector]
        rwa [h0, sub_zero] at this
      map_add' := fun a b => by
        show N.mkQ _ = N.mkQ _ + N.mkQ _
        rw [← map_add, ← derivVector_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact derivVector_sub_mem_of_mk_eq N hFF (by rw [mk_quotientSurjInv, map_add, map_add, mk_quotientSurjInv, mk_quotientSurjInv]) }
  have hδ : ∀ a, δ a = N.mkQ (derivVector FF D (quotientSurjInv (ψ a))) := fun a => rfl
  have hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a := by
    intro a b
    rw [hδ, hδ, hδ, ← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    have h := derivVector_sub_mem_of_mk_eq N hFF (s := quotientSurjInv (ψ (a * b))) (s' := quotientSurjInv (ψ a) * quotientSurjInv (ψ b))
      (by rw [mk_quotientSurjInv, map_mul, map_mul, mk_quotientSurjInv, mk_quotientSurjInv])
    rwa [derivVector_mul, mk_quotientSurjInv, mk_quotientSurjInv] at h
  have hc' : ∀ i, δ (c i) = 0 := by
    intro i
    rw [hδ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa using hc i (quotientSurjInv (ψ (c i))) (mk_quotientSurjInv _)
  have h := map_eq_zero_of_map_pBasis_eq_zero p hp ψ δ hmul c (exists_sum_pow_mul_monomial_add_mul_of_isPAdicPBasisPair p c hF) hc' hsep l
  rw [hδ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  rw [← mk_quotientSurjInv (ψ l), powSmulDerivMem_mk_iff hFF, pow_zero, one_smul]
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

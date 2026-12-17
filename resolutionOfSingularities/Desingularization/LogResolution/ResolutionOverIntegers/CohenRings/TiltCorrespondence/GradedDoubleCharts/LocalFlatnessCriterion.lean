import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LinearRelationsSum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

def TorOneVanishes (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M] {r : ℕ}
    (g : Fin r → B) : Prop :=
  ∀ a : Fin r → M, ∑ i, g i • a i = 0 →
    a ∈ Submodule.span B {v : Fin r → M | ∃ (s : Fin r → B) (m : M),
      ∑ i, s i * g i = 0 ∧ v = fun i => s i • m}

section
variable {O : Type u} [CommRing O] {r : ℕ} (x : Fin r → O) (α : Fin r → ℕ) (κ : Type u)
  [Field κ] [Algebra κ (O ⧸ Ideal.span {∏ i, x i ^ α i})]

theorem monomialQuotientAlgHom_X (i : Fin r) :
    monomialQuotientAlgHom κ x α (Ideal.Quotient.mk (Ideal.span {prodXPow κ α}) (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (x i) := by
  change (MvPolynomial.aeval (fun i => Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i}) (x i)))
    (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

end

theorem torOneVanishes_quotient_prod_pow_of_isPartRegularSystemOfParameters {O : Type u} [CommRing O] [IsRegularLocalRing O] {n : ℕ}
    (x : Fin (n + 1) → O) (α : Fin (n + 1) → ℕ) (hx : IsPartRegularSystemOfParameters x) (hα : ∀ i, 1 ≤ α i)
    (κ : Type u) [Field κ] [Algebra κ (O ⧸ Ideal.span {∏ i, x i ^ α i})] :
    letI := (monomialQuotientAlgHom κ x α).toRingHom.toAlgebra
    TorOneVanishes (MvPolynomial (Fin (n + 1)) κ ⧸ Ideal.span {prodXPow κ α})
      (O ⧸ Ideal.span {∏ i, x i ^ α i})
      (fun i => Ideal.Quotient.mk (Ideal.span {prodXPow κ α}) (MvPolynomial.X i)) := by
  letI := (monomialQuotientAlgHom κ x α).toRingHom.toAlgebra
  have hsmul : ∀ (p : MvPolynomial (Fin (n + 1)) κ ⧸ Ideal.span {prodXPow κ α})
      (m : O ⧸ Ideal.span {∏ i, x i ^ α i}), p • m = monomialQuotientAlgHom κ x α p * m := fun _ _ => rfl
  have h0 : α 0 - 1 + 1 = α 0 := by have := hα 0; omega
  have hw : ∏ i, x i ^ α i = x 0 * (x 0 ^ (α 0 - 1) * ∏ i : Fin n, x i.succ ^ α i.succ) := by
    rw [Fin.prod_univ_succ, ← mul_assoc, ← pow_succ', h0]
  have hW : prodXPow κ α = MvPolynomial.X 0 * (MvPolynomial.X 0 ^ (α 0 - 1) *
      ∏ i : Fin n, MvPolynomial.X i.succ ^ α i.succ) := by
    rw [prodXPow, Fin.prod_univ_succ, ← mul_assoc, ← pow_succ', h0]
  have hfW : monomialQuotientAlgHom κ x α (Ideal.Quotient.mk (Ideal.span {prodXPow κ α})
      (MvPolynomial.X 0 ^ (α 0 - 1) * ∏ i : Fin n, MvPolynomial.X i.succ ^ α i.succ)) =
      Ideal.Quotient.mk _ (x 0 ^ (α 0 - 1) * ∏ i : Fin n, x i.succ ^ α i.succ) := by
    simp only [map_mul, map_pow, map_prod, monomialQuotientAlgHom_X]
  intro a ha
  choose a' ha' using fun i => Ideal.Quotient.mk_surjective (a i)
  have hsum : ∑ i, a' i * x i ∈ Ideal.span {∏ i, x i ^ α i} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← ha]
    simp only [map_sum, map_mul, hsmul, monomialQuotientAlgHom_X, ha', mul_comm]
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hsum
  set w := x 0 ^ (α 0 - 1) * ∏ i : Fin n, x i.succ ^ α i.succ with hwdef
  set b : Fin (n + 1) → O := fun i => a' i - if i = 0 then h * w else 0 with hbdef
  have hb : ∑ i, b i * x i = 0 := by
    simp only [b, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← hh, hw]; ring
  obtain ⟨c, hc⟩ := exists_eq_sum_sub_mul_of_sum_mul_eq_zero x hx b hb
  have key : a = (∑ j, ∑ k, fun i => ((if i = j then Ideal.Quotient.mk (Ideal.span {prodXPow κ α})
      (MvPolynomial.X k) else 0) - (if i = k then Ideal.Quotient.mk (Ideal.span {prodXPow κ α})
      (MvPolynomial.X j) else 0)) • Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i}) (c j k)) +
      fun i => (if i = 0 then Ideal.Quotient.mk (Ideal.span {prodXPow κ α})
      (MvPolynomial.X 0 ^ (α 0 - 1) * ∏ i : Fin n, MvPolynomial.X i.succ ^ α i.succ) else 0) •
        Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i}) h := by
    funext i
    simp only [Finset.sum_apply, Pi.add_apply, hsmul, map_sub, apply_ite (monomialQuotientAlgHom κ x α),
      map_zero, monomialQuotientAlgHom_X, hfW, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← ha' i]
    have e : a' i = b i + if i = 0 then h * w else 0 := by simp only [b, sub_add_cancel]
    rw [e, hc i]
    simp only [map_add, map_sum, map_mul, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite
      (Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i})), map_zero]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · split_ifs <;> simp only [mul_comm]
  rw [key]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
    Submodule.subset_span ⟨_, _, ?_, rfl⟩) (Submodule.subset_span ⟨_, _, ?_, rfl⟩)
  · simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← map_mul, mul_comm, ← hW]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

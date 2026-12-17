import LargeCharacteristic.SaturatedField

noncomputable section

namespace LargeCharacteristic

open Cardinal MvPolynomial

theorem isAlgebraic_of_rank_le_aleph0 {k L : Type*} [Field k] [Field L] [Algebra k L]
    (hk : ℵ₀ < #k) (hL : Module.rank k L ≤ ℵ₀) (x : L) : IsAlgebraic k x := by
  by_contra hx
  have h := (Transcendental.linearIndependent_sub_inv (F := k) (E := L) hx).cardinal_lift_le_rank
  have h' : lift #k ≤ ℵ₀ := h.trans (Cardinal.lift_le_aleph0.2 hL)
  exact absurd (Cardinal.lift_le_aleph0.1 h') (not_le.2 hk)

theorem isSaturatedField_of_isAlgClosed (k : Type*) [Field k] [IsAlgClosed k] (hk : ℵ₀ < #k) :
    IsSaturatedField k := by
  classical
  refine ⟨inferInstance, fun S _ hS => ?_⟩
  have hI : Ideal.span S ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial ℕ k) ∈ Submodule.span (MvPolynomial ℕ k) S :=
      (Ideal.eq_top_iff_one _).1 htop
    obtain ⟨T, hTS, hT⟩ := Submodule.mem_span_finite_of_mem_span h1
    obtain ⟨x, hx⟩ := hS T hTS
    have hle : Ideal.span (T : Set (MvPolynomial ℕ k)) ≤ RingHom.ker (eval x) :=
      Ideal.span_le.2 fun f hf => RingHom.mem_ker.2 (hx f hf)
    have h0 : eval x (1 : MvPolynomial ℕ k) = 0 := RingHom.mem_ker.1 (hle hT)
    simp at h0
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field M
  have hrank : Module.rank k (MvPolynomial ℕ k ⧸ M) ≤ ℵ₀ := by
    refine ((Ideal.Quotient.mkₐ k M).toLinearMap.rank_le_of_surjective
      (Ideal.Quotient.mkₐ_surjective k M)).trans ?_
    rw [MvPolynomial.rank_eq_lift, Cardinal.lift_le_aleph0]
    exact Cardinal.mk_le_aleph0
  have : Algebra.IsIntegral k (MvPolynomial ℕ k ⧸ M) :=
    ⟨fun y => (isAlgebraic_of_rank_le_aleph0 hk hrank y).isIntegral⟩
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := MvPolynomial ℕ k ⧸ M)
  choose x hx using fun i : ℕ => hbij.2 (Ideal.Quotient.mk M (X i))
  have hcomp : (algebraMap k (MvPolynomial ℕ k ⧸ M)).comp (eval x) = Ideal.Quotient.mk M := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, eval_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    · simp [hx i]
  refine ⟨x, fun f hf => hbij.1 ?_⟩
  have h := congrArg (fun φ : MvPolynomial ℕ k →+* (MvPolynomial ℕ k ⧸ M) => φ f) hcomp
  simp only [RingHom.coe_comp, Function.comp_apply] at h
  rw [h, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hIM (Ideal.subset_span hf)

end LargeCharacteristic

end

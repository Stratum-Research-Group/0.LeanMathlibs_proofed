import Foliation.Curves.Local.Derivations.AdjoinVars

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {κ : IntermediateField k Ω} {n : ℕ} {z : Fin n → Ω}

noncomputable def evalVars (A : Subalgebra k Ω) (hSA : adjoinVars κ z ≤ A) : MvPolynomial (Fin n) κ →+* A :=
  RingHom.codRestrict (MvPolynomial.aeval z : MvPolynomial (Fin n) κ →ₐ[κ] Ω).toRingHom A
    (fun Q => hSA (aeval_mem_adjoinVars Q))

theorem coe_evalVars (A : Subalgebra k Ω) (hSA : adjoinVars κ z ≤ A) (Q : MvPolynomial (Fin n) κ) :
    ((evalVars A hSA Q : A) : Ω) = MvPolynomial.aeval z Q := rfl

theorem coe_evalVars_C (A : Subalgebra k Ω) (hSA : adjoinVars κ z ≤ A) (c : κ) :
    ((evalVars A hSA (MvPolynomial.C c) : A) : Ω) = c := by
  rw [coe_evalVars, MvPolynomial.aeval_C]; rfl

theorem coe_evalVars_X (A : Subalgebra k Ω) (hSA : adjoinVars κ z ≤ A) (i : Fin n) :
    ((evalVars A hSA (MvPolynomial.X i) : A) : Ω) = z i := by
  rw [coe_evalVars, MvPolynomial.aeval_X]

theorem map_varIdeal_le {A B : Subalgebra k Ω} (hSA : adjoinVars κ z ≤ A) (hAB : A ≤ B) :
    Ideal.map (Subalgebra.inclusion hAB) (varIdeal (evalVars A hSA)) ≤ varIdeal (evalVars B (hSA.trans hAB)) := by
  rw [varIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have : Subalgebra.inclusion hAB (evalVars A hSA (MvPolynomial.X i)) =
      evalVars B (hSA.trans hAB) (MvPolynomial.X i) := Subtype.ext rfl
  rw [SetLike.mem_coe, this]
  exact ev_X_mem_varIdeal _ i

theorem adjoinVars_le_adjoinLocalization (η : Ω) : adjoinVars κ z ≤ adjoinLocalization (adjoinVars κ z) η := fun _ hs => subset_adjoinLocalization _ η hs

section Norm
variable (hκ : ∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1) (hz : ∀ i, ‖z i‖ < 1)
include hκ hz

theorem norm_lt_one_of_mem_varIdeal {A : Subalgebra k Ω} (hSA : adjoinVars κ z ≤ A) (hA : ∀ a ∈ A, ‖a‖ ≤ 1)
    {a : A} (ha : a ∈ varIdeal (evalVars A hSA)) : ‖(a : Ω)‖ < 1 := by
  unfold varIdeal at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [coe_evalVars_X]; exact hz i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul b x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, norm_mul]
    calc ‖(b : Ω)‖ * ‖(x : Ω)‖ ≤ 1 * ‖(x : Ω)‖ :=
          mul_le_mul_of_nonneg_right (hA _ b.2) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem varIdeal_ne_top {A : Subalgebra k Ω} (hSA : adjoinVars κ z ≤ A) (hA : ∀ a ∈ A, ‖a‖ ≤ 1) :
    varIdeal (evalVars A hSA) ≠ ⊤ := by
  intro h
  have := norm_lt_one_of_mem_varIdeal hκ hz hSA hA (h ▸ Submodule.mem_top : (1 : A) ∈ varIdeal (evalVars A hSA))
  simp at this

theorem exists_const_sub_mem_varIdeal_of_mem_adjoinVars {A : Subalgebra k Ω} (hSA : adjoinVars κ z ≤ A) {s : Ω} (hs : s ∈ adjoinVars κ z) :
    ∃ c : κ, (⟨s, hSA hs⟩ : A) - evalVars A hSA (MvPolynomial.C c) ∈ varIdeal (evalVars A hSA) ∧
      (‖s‖ < 1 → c = 0) := by
  obtain ⟨Q, rfl⟩ := hs
  refine ⟨MvPolynomial.constantCoeff Q, ?_, fun h => (norm_aeval_lt_one_iff hκ hz Q).1 h⟩
  have : (⟨_, hSA ⟨Q, rfl⟩⟩ : A) = evalVars A hSA Q := Subtype.ext rfl
  rw [this]; exact ev_sub_constantCoeff_mem_varIdeal _ Q

theorem mem_varIdeal_of_mem_adjoinVars {A : Subalgebra k Ω} (hSA : adjoinVars κ z ≤ A) {s : Ω} (hs : s ∈ adjoinVars κ z)
    (h : ‖s‖ < 1) : (⟨s, hSA hs⟩ : A) ∈ varIdeal (evalVars A hSA) := by
  obtain ⟨c, hc, h0⟩ := exists_const_sub_mem_varIdeal_of_mem_adjoinVars hκ hz hSA hs
  rw [h0 h, _root_.map_zero, _root_.map_zero, sub_zero] at hc
  exact hc

theorem isDominatedLocalSubring_adjoinLocalization {η : Ω} (hη : ‖η‖ < 1) : IsDominatedLocalSubring (adjoinLocalization (adjoinVars κ z) η) :=
  ⟨fun _ hx => norm_le_one_of_mem_adjoinLocalization (norm_le_one_of_mem_adjoinVars hκ hz) hη.le hx,
    fun _ hx h1 => inv_mem_adjoinLocalization hx h1⟩

variable {η : Ω} (hη : IsHenselRoot (adjoinVars κ z) η)
include hη

theorem root_mem_varIdeal : (⟨η, self_mem_adjoinLocalization _ η⟩ : adjoinLocalization (adjoinVars κ z) η) ∈
    varIdeal (evalVars (adjoinLocalization (adjoinVars κ z) η) (adjoinVars_le_adjoinLocalization η)) := by
  obtain ⟨hηs, G, -, hGr, hG1⟩ := hη
  have hS := norm_le_one_of_mem_adjoinVars hκ hz
  set A := adjoinLocalization (adjoinVars κ z) η
  set u := aeval η (divX G) with hu
  have e1 := congrArg (aeval η) (X_mul_divX_add G)
  rw [_root_.map_add, _root_.map_mul, aeval_X, aeval_C, hGr] at e1
  have e2 := congrArg (aeval η) (X_mul_divX_add (divX G))
  rw [_root_.map_add, _root_.map_mul, aeval_X, aeval_C, coeff_divX, zero_add] at e2
  have hw : ‖η * aeval η (divX (divX G))‖ < 1 := by
    rw [norm_mul]
    calc ‖η‖ * ‖aeval η (divX (divX G))‖ ≤ ‖η‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_aeval_le_one_of_bounded hS _ hηs.le) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hηs
  have hu1 : ‖u‖ = 1 := by
    refine norm_eq_one_of_norm_sub_lt_one ?_ hG1
    rw [hu, ← e2]
    simpa using hw
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  have huA : u ∈ A := aeval_mem_adjoinLocalization _ η _
  have huiA : u⁻¹ ∈ A := inv_mem_adjoinLocalization huA hu1
  have hg0eq : ((G.coeff 0 : adjoinVars κ z) : Ω) = -(η * u) := by
    have : algebraMap (adjoinVars κ z) Ω (G.coeff 0) = ((G.coeff 0 : adjoinVars κ z) : Ω) := rfl
    rw [← this]; linear_combination e1
  have hg0 : ‖((G.coeff 0 : adjoinVars κ z) : Ω)‖ < 1 := by
    rw [hg0eq, norm_neg, norm_mul, hu1, mul_one]; exact hηs
  have hJ0 := mem_varIdeal_of_mem_adjoinVars hκ hz (adjoinVars_le_adjoinLocalization η) (G.coeff 0).2 hg0
  have e : (⟨η, self_mem_adjoinLocalization _ η⟩ : A) =
      -(⟨_, adjoinVars_le_adjoinLocalization η (G.coeff 0).2⟩ : A) * ⟨u⁻¹, huiA⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_neg]
    rw [hg0eq, neg_neg, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rw [e]
  exact Ideal.mul_mem_right _ _ ((Ideal.neg_mem_iff _).2 hJ0)

theorem exists_const_sub_aeval_mem_varIdeal (P : Polynomial (adjoinVars κ z)) :
    ∃ c : κ, (⟨aeval η P, aeval_mem_adjoinLocalization _ η P⟩ : adjoinLocalization (adjoinVars κ z) η) -
      evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c) ∈ varIdeal (evalVars _ (adjoinVars_le_adjoinLocalization η)) := by
  obtain ⟨c, hc, -⟩ := exists_const_sub_mem_varIdeal_of_mem_adjoinVars hκ hz (adjoinVars_le_adjoinLocalization η) (P.coeff 0).2
  refine ⟨c, ?_⟩
  have e1 := congrArg (aeval η) (X_mul_divX_add P)
  rw [_root_.map_add, _root_.map_mul, aeval_X, aeval_C] at e1
  have hcoe : algebraMap (adjoinVars κ z) Ω (P.coeff 0) = ((P.coeff 0 : adjoinVars κ z) : Ω) := rfl
  rw [hcoe] at e1
  have e : (⟨aeval η P, aeval_mem_adjoinLocalization _ η P⟩ : adjoinLocalization (adjoinVars κ z) η) -
      evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c) =
      ⟨η, self_mem_adjoinLocalization _ η⟩ * ⟨aeval η (divX P), aeval_mem_adjoinLocalization _ η _⟩ +
      ((⟨_, adjoinVars_le_adjoinLocalization η (P.coeff 0).2⟩ : adjoinLocalization (adjoinVars κ z) η) -
        evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c)) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add]
    rw [← e1]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (root_mem_varIdeal hκ hz hη)) hc

theorem exists_const_sub_mem_varIdeal_adjoinLocalization (a : adjoinLocalization (adjoinVars κ z) η) :
    ∃ c : κ, a - evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c) ∈ varIdeal (evalVars _ (adjoinVars_le_adjoinLocalization η)) := by
  obtain ⟨x, P, Q, hQ, rfl⟩ := a
  obtain ⟨c1, h1⟩ := exists_const_sub_aeval_mem_varIdeal hκ hz hη P
  obtain ⟨c2, h2⟩ := exists_const_sub_aeval_mem_varIdeal hκ hz hη Q
  have hdl := isDominatedLocalSubring_adjoinLocalization hκ hz hη.1
  have hc2 : (c2 : Ω) ≠ 0 := by
    intro h0
    have : (⟨aeval η Q, aeval_mem_adjoinLocalization _ η Q⟩ : adjoinLocalization (adjoinVars κ z) η) -
        evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c2) = ⟨aeval η Q, aeval_mem_adjoinLocalization _ η Q⟩ :=
      Subtype.ext (by simp only [Subalgebra.coe_sub]; rw [coe_evalVars_C, h0, sub_zero])
    have hlt := norm_lt_one_of_mem_varIdeal hκ hz _ hdl.1 h2
    rw [this] at hlt
    change ‖aeval η Q‖ < 1 at hlt
    rw [hQ] at hlt; exact lt_irrefl _ hlt
  have hq0 : aeval η Q ≠ 0 := by intro h; rw [h, norm_zero] at hQ; exact zero_ne_one hQ
  have hqi : (aeval η Q)⁻¹ ∈ adjoinLocalization (adjoinVars κ z) η := inv_mem_adjoinLocalization (aeval_mem_adjoinLocalization _ η Q) hQ
  refine ⟨c1 / c2, ?_⟩
  set J := varIdeal (evalVars (adjoinLocalization (adjoinVars κ z) η) (adjoinVars_le_adjoinLocalization η))
  have e : (⟨aeval η P / aeval η Q, ⟨P, Q, hQ, rfl⟩⟩ : adjoinLocalization (adjoinVars κ z) η) -
      evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C (c1 / c2)) =
      (⟨(aeval η Q)⁻¹, hqi⟩ * evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c2⁻¹)) *
      (evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c2) *
        ((⟨aeval η P, aeval_mem_adjoinLocalization _ η P⟩ : adjoinLocalization (adjoinVars κ z) η) -
          evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c1)) -
        evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c1) *
        ((⟨aeval η Q, aeval_mem_adjoinLocalization _ η Q⟩ : adjoinLocalization (adjoinVars κ z) η) -
          evalVars _ (adjoinVars_le_adjoinLocalization η) (MvPolynomial.C c2))) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, coe_evalVars_C, IntermediateField.coe_div,
      IntermediateField.coe_inv]
    field_simp
    ring
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1)
    (Ideal.mul_mem_left _ _ h2))

end Norm

end Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal

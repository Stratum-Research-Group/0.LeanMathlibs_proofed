import LargeCharacteristic.Stage.GeneralStep

noncomputable section

namespace LargeCharacteristic

namespace MonomialPresentation

open AffineStage AffineStage.StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ}

private def monoT (c : ℤ) : Laurent R (r + 1) :=
  Laurent.monomial (Pi.single (Fin.last r) c) 1

private theorem monoT_add (c d : ℤ) :
    (monoT c : Laurent R (r + 1)) * monoT d = monoT (c + d) := by
  simp only [monoT, Laurent.monomial, AddMonoidAlgebra.single_mul_single, mul_one, Pi.single_add]

private theorem monoT_zero : (monoT 0 : Laurent R (r + 1)) = 1 := by
  simp only [monoT, Laurent.monomial, Pi.single_zero]
  rfl

private theorem monoT_pow (c : ℤ) (n : ℕ) :
    (monoT c : Laurent R (r + 1)) ^ n = monoT ((n : ℤ) * c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, monoT_zero]
  | succ n ih =>
    rw [pow_succ, ih, monoT_add]
    congr 1
    push_cast
    ring

private theorem monoT_prod {ι : Type*} (s : Finset ι) (c : ι → ℤ) :
    ∏ k ∈ s, (monoT (c k) : Laurent R (r + 1)) = monoT (∑ k ∈ s, c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, monoT_zero]
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, monoT_add]

private abbrev phiB : Laurent R r →ₐ[R] Laurent R (r + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (baseDegree (r := r))

private theorem phiB_apply (x : Laurent R r) :
    phiB x = AddMonoidAlgebra.mapDomain baseDegree x := rfl

private theorem baseDegree_add_single (v : Fin (r + 1) → ℤ) :
    (baseDegree (Fin.init v) : Fin (r + 1) → ℤ) + Pi.single (Fin.last r) (v (Fin.last r)) = v := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [baseDegree]
  · simp [baseDegree, Fin.init, Fin.castSucc_ne_last]

theorem exists_notMem {st : AffineStage R r} (D : st.StageFiltration)
    (qp : Ideal D.plus) [qp.IsPrime] {e : ℕ} (t : Fin e → st.algebra) (a : Fin e → ℕ)
    (hFF : ∀ i : ℤ, (D.FF i).map (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (y : D.plus) (v : Fin (r + 1) → ℤ) (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v)
    (hv : v (Fin.last r) < 0) (hyq : y ∉ qp) :
    ∃ k, 0 < a k ∧ ∀ z : D.plus, (z : Laurent R (r + 1)) =
        AddMonoidAlgebra.mapDomain AffineStage.StageFiltration.baseDegree (t k : Laurent R r) *
          Laurent.monomial (Pi.single (Fin.last r) (-(a k : ℤ))) 1 → z ∉ qp := by
  classical
  by_contra hcon
  push Not at hcon
  have hinc : ∀ c : st.algebra, (D.includeBase c : Laurent R (r + 1)) = phiB (c : Laurent R r) :=
    fun c => rfl

  have hZex : ∀ k, ∃ z : D.plus, (z : Laurent R (r + 1)) =
      phiB (t k : Laurent R r) * monoT (-(a k : ℤ)) ∧ (0 < a k → z ∈ qp) := by
    intro k
    by_cases hk : 0 < a k
    · obtain ⟨z, hz, hzq⟩ := hcon k hk
      exact ⟨z, hz, fun _ => hzq⟩
    · have hk0 : a k = 0 := by omega
      refine ⟨D.includeBase (t k), ?_, fun h => absurd h hk⟩
      rw [hk0, Nat.cast_zero, neg_zero, monoT_zero, mul_one, hinc]
  choose Z hZ hZq using hZex

  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = -v (Fin.last r) := ⟨_, rfl⟩
  have hipos : 0 < i := by omega
  have hyc : (y : Laurent R (r + 1)).coeff v ∈ D.plusIdeal v := y.2 v
  obtain ⟨-, hyF⟩ := Ideal.mem_inf.1 hyc
  obtain ⟨g, hgF, hg⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hyF)
  have hg' : (g : Laurent R r) = Laurent.monomial (Fin.init v) ((y : Laurent R (r + 1)).coeff v) := hg
  have hgF' : g ∈ D.FF i := by rw [hi]; exact hgF
  have hymono : (y : Laurent R (r + 1)) =
      Laurent.monomial v ((y : Laurent R (r + 1)).coeff v) := by
    apply AddMonoidAlgebra.coeff_injective
    ext m
    by_cases hm : m = v
    · subst hm
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
    · rw [hy m hm]
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, Ne.symm hm]
  have hyeq : (y : Laurent R (r + 1)) = phiB (g : Laurent R r) * monoT (-i) := by
    rw [hg', hi, neg_neg, phiB_apply]
    conv_lhs => rw [hymono]
    simp only [monoT, Laurent.monomial, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one, baseDegree_add_single]

  have hspan : Ideal.span {y' | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y'} =
      (Ideal.span {x : st.algebra | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, t k ^ b k = x}).map
          (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) := by
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨∏ k, t k ^ b k, ⟨b, hb, rfl⟩, by simp only [map_prod, map_pow]⟩
    · rintro ⟨x', ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, by simp only [map_prod, map_pow]⟩
  have hgq := Ideal.mem_map_of_mem
    (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) hgF'
  rw [hFF i, hspan, IsLocalization.mem_map_algebraMap_iff (qp.comap D.includeBase).primeCompl] at hgq
  obtain ⟨⟨⟨x₁, hx₁⟩, s⟩, hxs⟩ := hgq
  rw [← map_mul, IsLocalization.eq_iff_exists (qp.comap D.includeBase).primeCompl] at hxs
  obtain ⟨c', hc'⟩ := hxs
  have hmem : (c' : st.algebra) * s * g ∈ Ideal.span {x : st.algebra | ∃ b : Fin e →₀ ℕ,
      i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧ ∏ k, t k ^ b k = x} := by
    have he : (c' : st.algebra) * s * g = c' * x₁ := by rw [← hc']; ring
    rw [he]
    exact Ideal.mul_mem_left _ _ hx₁
  have hsq : (c' : st.algebra) * s ∉ qp.comap D.includeBase :=
    (qp.comap D.includeBase).primeCompl.mul_mem c'.2 s.2

  have key : ∀ x ∈ Ideal.span {x : st.algebra | ∃ b : Fin e →₀ ℕ,
      i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧ ∏ k, t k ^ b k = x},
      ∃ w ∈ qp, (w : Laurent R (r + 1)) = phiB (x : Laurent R r) * monoT (-i) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      have hk : ∃ k, 0 < b k ∧ 0 < a k := by
        by_contra hno
        push Not at hno
        have hzero : ∑ k, (b k : ℤ) * (a k : ℤ) = 0 := Finset.sum_eq_zero fun k _ => by
          rcases Nat.eq_zero_or_pos (b k) with h | h
          · simp [h]
          · simp [Nat.eq_zero_of_le_zero (hno k h)]
        omega
      obtain ⟨k, hbk, hak⟩ := hk
      have hN : (((∑ k, (b k : ℤ) * (a k : ℤ) - i).toNat : ℕ) : ℤ) =
          ∑ k, (b k : ℤ) * (a k : ℤ) - i := Int.toNat_of_nonneg (by linarith)
      refine ⟨D.plusT ^ (∑ k, (b k : ℤ) * (a k : ℤ) - i).toNat * ∏ k, Z k ^ b k, ?_, ?_⟩
      · apply qp.mul_mem_left
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => Z k ^ b k) (Finset.mem_univ k)
        rw [hc]
        exact qp.mul_mem_right _ (qp.pow_mem_of_mem (hZq k hak) _ hbk)
      · have hT : (D.plusT : Laurent R (r + 1)) = monoT 1 := rfl
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hT, monoT_pow, SubmonoidClass.coe_finsetProd,
          SubmonoidClass.coe_finsetProd, map_prod]
        simp only [Subalgebra.coe_pow, hZ, mul_pow, Finset.prod_mul_distrib, monoT_pow, map_pow,
          monoT_prod]
        rw [mul_left_comm, monoT_add, hN]
        congr 2
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
    | zero => exact ⟨0, qp.zero_mem, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨w, hw, ew⟩ := hx
      obtain ⟨w', hw', ew'⟩ := hx'
      exact ⟨w + w', qp.add_mem hw hw', by
        rw [Subalgebra.coe_add, ew, ew', Subalgebra.coe_add, map_add, add_mul]⟩
    | smul c x _ hx =>
      obtain ⟨w, hw, ew⟩ := hx
      exact ⟨D.includeBase c * w, qp.mul_mem_left _ hw, by
        rw [Subalgebra.coe_mul, ew, smul_eq_mul, Subalgebra.coe_mul, map_mul, hinc, mul_assoc]⟩
  obtain ⟨w, hwq, hw⟩ := key _ hmem
  have hweq : w = D.includeBase ((c' : st.algebra) * s) * y := by
    apply Subtype.ext
    rw [hw, Subalgebra.coe_mul _ (D.includeBase _) y, hinc, hyeq]
    simp only [Subalgebra.coe_mul, map_mul]
    ring
  rw [hweq] at hwq
  rcases Ideal.IsPrime.mem_or_mem ‹qp.IsPrime› hwq with h | h
  · exact hsq h
  · exact hyq h

end MonomialPresentation

end LargeCharacteristic

end

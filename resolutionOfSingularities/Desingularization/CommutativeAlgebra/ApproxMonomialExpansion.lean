import Desingularization.CommutativeAlgebra.LogHasseDeriv
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u

namespace HasseMonomialData
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ]
  [DecidableEq σ] (S : HasseMonomialData k A σ)

theorem finite_setOf_monomial_not_mem_maximalIdeal_pow (n : ℕ) : {p | S.Valid p ∧ S.mon p ∉ maximalIdeal A ^ n}.Finite := by
  classical
  obtain ⟨G, hG, hrep⟩ := S.gens
  refine (Set.finite_range (fun v : G → Fin n => ∑ g : G, ((v g : ℕ) • (g : σ → ℤ)))).subset ?_
  rintro p ⟨hp, hpn⟩
  obtain ⟨f, rfl⟩ := AddSubmonoid.mem_closure_finset'.1 (hrep p hp)
  have hmon := S.isAdmissible_sum_and_monomial_sum Finset.univ (fun g : G => (g : σ → ℤ)) f (fun g _ => (hG g g.2).1)
  have hmem : S.mon (∑ g : G, f g • (g : σ → ℤ)) ∈ maximalIdeal A ^ (∑ g : G, f g) := by
    rw [hmon.2]
    have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun g : G => maximalIdeal A ^ f g)
      (x := fun g : G => S.mon g ^ f g)
      (fun g _ => Ideal.pow_mem_pow (S.monomial_mem_maximalIdeal (hG g g.2).1 (hG g g.2).2) _)
    rwa [Finset.prod_pow_eq_pow_sum] at this
  have hlt : ∑ g : G, f g < n := by
    by_contra h
    exact hpn (Ideal.pow_le_pow_right (by omega) hmem)
  exact ⟨fun g => ⟨f g, lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)) hlt⟩,
    rfl⟩

variable [IsNoetherianRing A]

theorem mem_of_forall_mem_sup_maximalIdeal_pow (J : Ideal A) {x : A} (h : ∀ n, x ∈ J ⊔ maximalIdeal A ^ n) : x ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := maximalIdeal A) (M := A ⧸ J)
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hx : (Ideal.Quotient.mk J x) ∈ (⨅ i : ℕ, maximalIdeal A ^ i • (⊤ : Submodule A (A ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
    have : Ideal.Quotient.mk J (a + b) = b • (Ideal.Quotient.mk J 1) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, map_one, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

def HasApproxMonomialExpansion (n0 n j : ℕ) (x : A) : Prop :=
  ∃ (F : Finset (σ → ℤ)) (l : (σ → ℤ) → A), (∀ p ∈ F, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ j ∧ S.IsApproxConstant n0 (l p)) ∧
    x - ∑ p ∈ F, l p * S.mon p ∈ maximalIdeal A ^ n

theorem hasApproxMonomialExpansion_zero (n0 n j : ℕ) : S.HasApproxMonomialExpansion n0 n j 0 :=
  ⟨∅, fun _ => 0, by simp, by simp⟩

theorem hasApproxMonomialExpansion_add {n0 n j : ℕ} {x y : A} (hx : S.HasApproxMonomialExpansion n0 n j x) (hy : S.HasApproxMonomialExpansion n0 n j y) : S.HasApproxMonomialExpansion n0 n j (x + y) := by
  classical
  obtain ⟨F1, l1, h1, e1⟩ := hx
  obtain ⟨F2, l2, h2, e2⟩ := hy
  refine ⟨F1 ∪ F2, fun p => (if p ∈ F1 then l1 p else 0) + (if p ∈ F2 then l2 p else 0), ?_, ?_⟩
  · intro p hp
    have hc1 : S.IsApproxConstant n0 (if p ∈ F1 then l1 p else 0) := by
      split_ifs with h
      · exact (h1 p h).2.2
      · exact S.isApproxConstant_zero n0
    have hc2 : S.IsApproxConstant n0 (if p ∈ F2 then l2 p else 0) := by
      split_ifs with h
      · exact (h2 p h).2.2
      · exact S.isApproxConstant_zero n0
    rcases Finset.mem_union.1 hp with h | h
    · exact ⟨(h1 p h).1, (h1 p h).2.1, S.isApproxConstant_add hc1 hc2⟩
    · exact ⟨(h2 p h).1, (h2 p h).2.1, S.isApproxConstant_add hc1 hc2⟩
  · have hs : ∑ p ∈ F1 ∪ F2, ((if p ∈ F1 then l1 p else 0) + (if p ∈ F2 then l2 p else 0)) * S.mon p =
        ∑ p ∈ F1, l1 p * S.mon p + ∑ p ∈ F2, l2 p * S.mon p := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right]
    rw [hs]
    have := Ideal.add_mem _ e1 e2
    convert this using 1
    ring

theorem hasApproxMonomialExpansion_mono {n0 n n' j j' : ℕ} {x : A} (hx : S.HasApproxMonomialExpansion n0 n' j' x) (hn : n ≤ n') (hj : j ≤ j') :
    S.HasApproxMonomialExpansion n0 n j x := by
  obtain ⟨F, l, h, e⟩ := hx
  exact ⟨F, l, fun p hp => ⟨(h p hp).1, Ideal.pow_le_pow_right hj (h p hp).2.1, (h p hp).2.2⟩,
    Ideal.pow_le_pow_right hn e⟩

theorem maximalIdeal_pow_le_span_monomial (i : ℕ) :
    maximalIdeal A ^ i ≤ Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i ∧ x = S.mon p} := by
  induction i with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, S.valid_zero, Submodule.mem_top,
      S.mon_zero.symm⟩
  | succ i ih =>
    rw [pow_succ]
    calc maximalIdeal A ^ i * maximalIdeal A
        ≤ Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i ∧ x = S.mon p} *
          Ideal.span {x | ∃ p, S.Valid p ∧ p ≠ 0 ∧ x = S.mon p} := by
          rw [← S.m_span]; exact Ideal.mul_mono_left ih
      _ ≤ _ := by
          rw [Ideal.span_mul_span', Ideal.span_le]
          rintro x ⟨a, ⟨p, hp, hpm, rfl⟩, b, ⟨q, hq, hq0, rfl⟩, rfl⟩
          refine Ideal.subset_span ⟨p + q, S.valid_add _ _ hp hq, ?_, (S.mon_add _ _ hp hq).symm⟩
          rw [S.mon_add _ _ hp hq]
          exact Ideal.mul_mem_mul hpm (S.monomial_mem_maximalIdeal hq hq0)

theorem hasApproxMonomialExpansion_succ_of_mem_pow (hA : S.ExistsApproxConstantLift) (n0 i : ℕ) {z : A} (hz : z ∈ maximalIdeal A ^ i) : S.HasApproxMonomialExpansion n0 (i + 1) i z := by
  classical
  have hz' := S.maximalIdeal_pow_le_span_monomial i hz
  obtain ⟨N, f, g, rfl⟩ := (Submodule.mem_span_set').1 hz'
  refine Finset.sum_induction _ (S.HasApproxMonomialExpansion n0 (i + 1) i) (fun a b ha hb => S.hasApproxMonomialExpansion_add ha hb) (S.hasApproxMonomialExpansion_zero _ _ _) ?_
  intro t _
  obtain ⟨p, hp, hpm, hg⟩ := (g t).2
  obtain ⟨l, hl, hlc⟩ := hA n0 (f t)
  refine ⟨{p}, fun _ => l, ?_, ?_⟩
  · intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact ⟨hp, hpm, hlc⟩
  · rw [Finset.sum_singleton, smul_eq_mul, hg, ← sub_mul, pow_succ']
    exact Ideal.mul_mem_mul hl hpm

theorem hasApproxMonomialExpansion_of_mem_pow (hA : S.ExistsApproxConstantLift) (n0 j : ℕ) : ∀ t, ∀ x ∈ maximalIdeal A ^ j, S.HasApproxMonomialExpansion n0 (j + t) j x := by
  intro t
  induction t with
  | zero => intro x hx; exact ⟨∅, fun _ => 0, by simp, by simpa using hx⟩
  | succ t ih =>
    intro x hx
    obtain ⟨F, l, h, e⟩ := ih x hx
    have h1 : S.HasApproxMonomialExpansion n0 (j + (t + 1)) j (∑ p ∈ F, l p * S.mon p) :=
      ⟨F, l, h, by rw [sub_self]; exact Ideal.zero_mem _⟩
    have h2 : S.HasApproxMonomialExpansion n0 (j + (t + 1)) j (x - ∑ p ∈ F, l p * S.mon p) :=
      S.hasApproxMonomialExpansion_mono (S.hasApproxMonomialExpansion_succ_of_mem_pow hA n0 (j + t) e) (by omega) (by omega)
    have := S.hasApproxMonomialExpansion_add h1 h2
    rwa [add_sub_cancel] at this

end HasseMonomialData
end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

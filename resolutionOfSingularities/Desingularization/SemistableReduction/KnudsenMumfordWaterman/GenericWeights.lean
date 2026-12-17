import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Polynomial

theorem exists_pos_lt_eval_ne_zero (Q : ℚ[X]) (hQ : Q ≠ 0) (d : ℚ) (hd : 0 < d) :
    ∃ ε : ℚ, 0 < ε ∧ ε < d ∧ Q.eval ε ≠ 0 := by
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact (Set.Ioo_infinite hd).mono (fun x (hx : x ∈ Set.Ioo 0 d) ↦ h x hx.1 hx.2)

theorem C_add_sum_C_mul_X_pow_ne_zero {ι : Type*} (S : Finset ι) (lam : ι → ℚ) (ν : ι → ℕ) (c₀ : ℚ)
    (hν1 : ∀ a ∈ S, 1 ≤ ν a) (hinj : Set.InjOn ν (S : Set ι)) (a₀ : ι) (ha₀ : a₀ ∈ S)
    (hl : lam a₀ ≠ 0) :
    C c₀ + ∑ a ∈ S, C (lam a) * X ^ (ν a) ≠ 0 := by
  intro h
  have h1 := congrArg (fun P : ℚ[X] => P.coeff (ν a₀)) h
  simp only [coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
  have hne : ν a₀ ≠ 0 := by have := hν1 a₀ ha₀; omega
  rw [if_neg hne, zero_add, Finset.sum_eq_single a₀] at h1
  · simp at h1; exact hl h1
  · intro b hb hba
    rw [if_neg]
    intro he
    exact hba (hinj hb ha₀ he.symm)
  · intro h'; exact absurd ha₀ h'

theorem eval_C_add_sum_C_mul_X_pow {ι : Type*} (S : Finset ι) (lam : ι → ℚ) (ν : ι → ℕ) (w : ι → ℚ) (ε : ℚ) :
    (C (∑ a ∈ S, lam a * w a) + ∑ a ∈ S, C (lam a) * X ^ (ν a)).eval ε =
      ∑ a ∈ S, lam a * (w a + ε ^ (ν a)) := by
  simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, mul_add,
    Finset.sum_add_distrib]

theorem exists_nontrivial_relation_of_not_isLinearIndep {r : ℕ} (S : Finset (RatVec r)) (h : ¬ IsLinearIndep S) :
    ∃ lam : RatVec r → ℚ, ∑ a ∈ S, lam a • a = 0 ∧ ∃ a ∈ S, lam a ≠ 0 := by
  unfold IsLinearIndep at h
  rw [linearIndepOn_finset_iff] at h
  push Not at h
  obtain ⟨f, hf, a, ha, hfa⟩ := h
  exact ⟨f, by simpa using hf, a, ha, hfa⟩

theorem exists_pos_le_one_le_forall {n : ℕ} (δ : Fin n → ℚ) (h : ∀ i, 0 < δ i) :
    ∃ d : ℚ, 0 < d ∧ d ≤ 1 ∧ ∀ i, d ≤ δ i := by
  have hs : 0 ≤ ∑ i, 1 / δ i := Finset.sum_nonneg (fun i _ => (one_div_pos.2 (h i)).le)
  refine ⟨1 / (1 + ∑ i, 1 / δ i), by positivity, ?_, fun i => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · have h1 : 1 / δ i ≤ 1 + ∑ i, 1 / δ i := by
      have := Finset.single_le_sum (f := fun i => 1 / δ i)
        (fun i _ => (one_div_pos.2 (h i)).le) (Finset.mem_univ i)
      linarith
    calc 1 / (1 + ∑ i, 1 / δ i) ≤ 1 / (1 / δ i) :=
          one_div_le_one_div_of_le (one_div_pos.2 (h i)) h1
      _ = δ i := one_div_one_div _

theorem exists_pos_isTight_of_abs_sub_le (h22 : ExistsFullContactSetMemCone) (h24 : TightSubsetContactOfPerturbation) {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ)
    (hP : IsPointed B) : ∃ δ : ℚ, 0 < δ ∧ ∀ g' : RatVec r → ℚ, (∀ a ∈ B, |g' a - g a| ≤ δ) →
      ∀ S, IsTight B g' S → IsTight B g S := by
  classical
  obtain ⟨δ, hδ, H⟩ := h24 r B g (B.powerset.filter (fun C => ∃ m, IsContactSet B g m C))
    (fun C hC => (Finset.mem_filter.1 hC).2) (by
      intro p hp
      obtain ⟨C, ⟨⟨m, hm⟩, _⟩, hpC⟩ := h22 r B g p hP hp
      exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (fun a ha => ((hm.2 a).1 ha).1), m, hm⟩,
        hpC⟩)
  refine ⟨δ, hδ, fun g' hg' S hS => ?_⟩
  obtain ⟨C, hC, hSC⟩ := H g' hg' S hS
  obtain ⟨m, hm, hmC⟩ := (Finset.mem_filter.1 hC).2
  exact ⟨hS.1, m, hm, fun a ha => ((hmC a).1 (hSC ha)).2⟩

theorem existsGenericWeights_of_tightSubsetContactOfPerturbation (h22 : ExistsFullContactSetMemCone) (h24 : TightSubsetContactOfPerturbation) (h32 : ExistsCompatibleNumbering) : ExistsGenericWeights := by
  classical
  intro n r X s hX hs
  obtain ⟨N, ν, hν1, hνinj, hνc⟩ := h32 n r X s hX hs
  have hP : ∀ i, IsPointed (s.A i) := fun i => ⟨X.l i, fun a ha => by
    rw [(hs.mem i a ha).2.2]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hs.cpos⟩
  choose δ hδ0 hδ using fun i => exists_pos_isTight_of_abs_sub_le h22 h24 (s.A i) (s.w i) (hP i)
  obtain ⟨d, hd0, hd1, hdδ⟩ := exists_pos_le_one_le_forall δ hδ0
  have hrel : ∀ i (S : Finset (RatVec (r i))), ∃ lam : RatVec (r i) → ℚ,
      ¬ IsLinearIndep S → (∑ a ∈ S, lam a • a = 0 ∧ ∃ a ∈ S, lam a ≠ 0) := by
    intro i S
    by_cases h : IsLinearIndep S
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨lam, h1, h2⟩ := exists_nontrivial_relation_of_not_isLinearIndep S h
      exact ⟨lam, fun _ => ⟨h1, h2⟩⟩
  choose lam hlam using hrel
  have hQ : (∏ i, ∏ S ∈ (s.A i).powerset.filter (fun S => ¬ IsLinearIndep S),
      (C (∑ a ∈ S, lam i S a * s.w i a) + ∑ a ∈ S, C (lam i S a) * Polynomial.X ^ (ν i a))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 (fun i _ => Finset.prod_ne_zero_iff.2 (fun S hS => ?_))
    obtain ⟨hSA, hSi⟩ := Finset.mem_filter.1 hS
    obtain ⟨_, a₀, ha₀, hl⟩ := hlam i S hSi
    have hSA' := Finset.mem_powerset.1 hSA
    exact C_add_sum_C_mul_X_pow_ne_zero S (lam i S) (ν i) _ (fun a ha => (hν1 i a (hSA' ha)).1)
      ((hνinj i).mono (Finset.coe_subset.2 hSA')) a₀ ha₀ hl
  obtain ⟨ε, hε0, hεd, hεQ⟩ := exists_pos_lt_eval_ne_zero _ hQ d hd0
  have hε1 : ε ≤ 1 := (hεd.trans_le hd1).le
  refine ⟨fun i a => s.w i a + ε ^ (ν i a), ⟨hs.cpos, hs.mem, hs.gen, hs.compA, ?_⟩, ?_, ?_⟩
  · intro j i hji a ha
    show s.w i (X.g j i a) + ε ^ (ν i (X.g j i a)) = s.w j a + ε ^ (ν j a)
    rw [hs.compw j i hji a ha, hνc j i hji a ha]
  · intro i S hS
    by_contra hind
    have hS' : IsTight (s.A i) (fun a => s.w i a + ε ^ (ν i a)) S := hS
    obtain ⟨hSA, m, _, hmS⟩ := hS'
    obtain ⟨h1, _⟩ := hlam i S hind
    apply hεQ
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hind⟩) ?_
    rw [eval_C_add_sum_C_mul_X_pow]
    calc ∑ a ∈ S, lam i S a * (s.w i a + ε ^ ν i a) = ∑ a ∈ S, lam i S a * m a :=
          Finset.sum_congr rfl (fun a ha => by rw [hmS a ha])
      _ = m (∑ a ∈ S, lam i S a • a) := by rw [map_sum]; simp [map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  · intro i S hS
    refine hδ i _ (fun a ha => ?_) S hS
    have hν := (hν1 i a ha).1
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact (pow_le_of_le_one hε0.le hε1 (by omega)).trans (hεd.le.trans (hdδ i))

end Desingularization.SemistableReduction.RationalConeComplexes

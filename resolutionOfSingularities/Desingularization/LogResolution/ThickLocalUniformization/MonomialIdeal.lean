import Desingularization.LogResolution.ThickLocalUniformization.AdaptedCoordinateDefs
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall

theorem exists_radius_injective_mul_pow {A : Type} [Countable A] (v : A → ℝ) (hv : ∀ a, 0 < v a) (hi : Function.Injective v) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ < 1) : ∃ ρ, θ < ρ ∧ ρ < 1 ∧ Function.Injective fun q : A × ℕ => v q.1 * ρ ^ q.2 := by
  let B : A × A × ℕ → Set ℝ := fun q => {ρ | 0 < ρ ∧ v q.1 = v q.2.1 * ρ ^ (q.2.2 + 1)}
  have hB : ∀ q, (B q).Countable := fun q => Set.Subsingleton.countable fun a ha b hb => by
    have h : a ^ (q.2.2 + 1) = b ^ (q.2.2 + 1) := mul_left_cancel₀ (hv q.2.1).ne' (ha.2.symm.trans hb.2)
    exact (pow_left_inj₀ ha.1.le hb.1.le (Nat.succ_ne_zero _)).1 h
  have hU : (⋃ q, B q).Countable := Set.countable_iUnion hB
  have hI : ¬ (Set.Ioo θ 1).Countable := fun h => by
    have := Cardinal.le_aleph0_iff_set_countable.2 h
    rw [Cardinal.mk_Ioo_real h1] at this
    exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨ρ, hρ, hn⟩ : ∃ ρ ∈ Set.Ioo θ 1, ρ ∉ ⋃ q, B q := by
    by_contra h
    push Not at h
    exact hI (hU.mono h)
  have hρ0 : 0 < ρ := h0.trans_lt hρ.1
  have key : ∀ a b m n, m < n → v a * ρ ^ m ≠ v b * ρ ^ n := fun a b m n hmn h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    refine hn (Set.mem_iUnion.2 ⟨(a, b, d), hρ0, ?_⟩)
    apply mul_right_cancel₀ (pow_pos hρ0 m).ne'
    rw [h]; ring
  refine ⟨ρ, hρ.1, hρ.2, ?_⟩
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  simp only at h
  rcases lt_trichotomy m n with hl | rfl | hl
  · exact absurd h (key a b m n hl)
  · rw [hi (mul_right_cancel₀ (pow_pos hρ0 m).ne' h)]
  · exact absurd h.symm (key b a n m hl)

theorem exists_radii_injective_mul_prod_pow (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) : ∀ (c : ℕ) (A : Type) [Countable A] (v : A → ℝ), (∀ a, 0 < v a) →
    Function.Injective v → ∃ ρ : Fin c → ℝ, (∀ j, θ < ρ j ∧ ρ j < 1) ∧
      Function.Injective fun q : A × (Fin c → ℕ) => v q.1 * ∏ j, ρ j ^ q.2 j := by
  intro c
  induction c with
  | zero =>
    intro A _ v _ hi
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    rintro ⟨a, m⟩ ⟨b, n⟩ h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    rw [hi h, Subsingleton.elim m n]
  | succ c ih =>
    intro A _ v hv hi
    obtain ⟨ρ₀, ha, hb, hc⟩ := exists_radius_injective_mul_pow v hv hi θ h0 h1
    obtain ⟨ρ, hρ, hinj⟩ := ih (A × ℕ) (fun q => v q.1 * ρ₀ ^ q.2)
      (fun q => mul_pos (hv _) (pow_pos (h0.trans_lt ha) _)) hc
    refine ⟨Fin.cons ρ₀ ρ, fun j => Fin.cases ⟨ha, hb⟩ hρ j, ?_⟩
    rintro ⟨a, m⟩ ⟨b, n⟩ h
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
    have := @hinj ((a, m 0), Fin.tail m) ((b, n 0), Fin.tail n) (by
      simp only [Fin.tail]; rw [mul_assoc, mul_assoc]; exact h)
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    rw [h1, ← Fin.cons_self_tail m, ← Fin.cons_self_tail n, h2, h3]

section
variable {S : Type u} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → S)

def monomial (γ : ι → ℕ) : S := ∏ i, z i ^ γ i

def monomialIdeal (N : ℕ) : Ideal S := Ideal.span (Set.range fun γ : Finset.piAntidiag (Finset.univ : Finset ι) N => monomial z γ.1)

theorem monomial_mem_monomialIdeal {γ : ι → ℕ} {N : ℕ} (h : ∑ i, γ i = N) : monomial z γ ∈ monomialIdeal z N :=
  Ideal.subset_span ⟨⟨γ, by simpa using h⟩, rfl⟩

theorem monomialIdeal_le_span_pow (N : ℕ) : monomialIdeal z N ≤ Ideal.span (Set.range z) ^ N := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  have h : ∑ i, γ i = N := by simpa using hγ
  show monomial z γ ∈ Ideal.span (Set.range z) ^ N
  clear hγ
  rw [← h, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem mul_monomial_mem_monomialIdeal_succ {a : S} (ha : a ∈ Ideal.span (Set.range z)) {γ : ι → ℕ} {N : ℕ} (h : ∑ i, γ i = N) :
    a * monomial z γ ∈ monomialIdeal z (N + 1) := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
  rw [Finset.sum_mul]
  refine Ideal.sum_mem _ fun i _ => ?_
  have e : z i * monomial z γ = monomial z (γ + Pi.single i 1) := by
    simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    have e1 : ∏ j, z j ^ (Pi.single i 1 : ι → ℕ) j = z i := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    rw [e1, mul_comm]
  rw [mul_assoc, e]
  refine Ideal.mul_mem_left _ _ (monomial_mem_monomialIdeal z ?_)
  simp [Finset.sum_add_distrib, h]

def HasUnitExpansion (g : S) (N : ℕ) (T : Finset (ι → ℕ)) : Prop :=
  (∀ γ ∈ T, ∑ i, γ i < N) ∧ ∃ a : (ι → ℕ) → S, (∀ γ ∈ T, IsUnit (a γ)) ∧ g - ∑ γ ∈ T, a γ * monomial z γ ∈ monomialIdeal z N

theorem hasUnitExpansion_zero (g : S) : HasUnitExpansion z g 0 ∅ := by
  refine ⟨by simp, fun _ => 0, by simp, ?_⟩
  have : monomial z 0 ∈ monomialIdeal z 0 := monomial_mem_monomialIdeal z (by simp)
  simpa [monomial] using Ideal.mul_mem_left _ g this

theorem exists_superset_hasUnitExpansion_succ (hm : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range z)) {g : S} {N : ℕ} {T : Finset (ι → ℕ)}
    (h : HasUnitExpansion z g N T) : ∃ T', T ⊆ T' ∧ HasUnitExpansion z g (N + 1) T' := by
  classical
  obtain ⟨hT, a, ha, hg⟩ := h
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
  let A := Finset.piAntidiag (Finset.univ : Finset ι) N
  let b' : (ι → ℕ) → S := fun γ => if h : γ ∈ A then b ⟨γ, h⟩ else 0
  have hA : ∀ γ ∈ A, ∑ i, γ i = N := fun γ hγ => by simpa [A] using hγ
  have hb' : ∑ γ ∈ A, b' γ * monomial z γ = g - ∑ γ ∈ T, a γ * monomial z γ := by
    rw [← hb, ← Finset.sum_attach A]
    exact Finset.sum_congr rfl fun γ _ => by simp [b']
  let U := A.filter fun γ => IsUnit (b' γ)
  have hd : Disjoint T U := Finset.disjoint_left.2 fun γ h1 h2 =>
    absurd (hA γ (Finset.mem_filter.1 h2).1) (hT γ h1).ne
  refine ⟨T ∪ U, Finset.subset_union_left, fun γ hγ => ?_, fun γ => if γ ∈ T then a γ else b' γ, fun γ hγ => ?_, ?_⟩
  · rcases Finset.mem_union.1 hγ with h | h
    · exact (hT γ h).trans (Nat.lt_succ_self N)
    · rw [hA γ (Finset.mem_filter.1 h).1]; exact Nat.lt_succ_self N
  · by_cases h : γ ∈ T
    · simpa [h] using ha γ h
    · simpa [h] using (Finset.mem_filter.1 ((Finset.mem_union.1 hγ).resolve_left h)).2
  · have e1 : ∑ γ ∈ T, (if γ ∈ T then a γ else b' γ) * monomial z γ = ∑ γ ∈ T, a γ * monomial z γ :=
      Finset.sum_congr rfl fun γ h => by rw [if_pos h]
    have e2 : ∑ γ ∈ U, (if γ ∈ T then a γ else b' γ) * monomial z γ = ∑ γ ∈ U, b' γ * monomial z γ :=
      Finset.sum_congr rfl fun γ h => by rw [if_neg (Finset.disjoint_right.1 hd h)]
    simp only []
    rw [Finset.sum_union hd, e1, e2, ← sub_sub, ← hb',
      ← Finset.sum_filter_add_sum_filter_not A (fun γ => IsUnit (b' γ)), add_sub_cancel_left]
    refine Ideal.sum_mem _ fun γ hγ => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hγ
    exact mul_monomial_mem_monomialIdeal_succ z (hm _ h2) (hA γ h1)

theorem exists_superset_hasUnitExpansion_add (hm : ∀ f, ¬ IsUnit f → f ∈ Ideal.span (Set.range z)) {g : S} {N : ℕ} {T : Finset (ι → ℕ)}
    (h : HasUnitExpansion z g N T) (n : ℕ) : ∃ T', T ⊆ T' ∧ HasUnitExpansion z g (N + n) T' := by
  induction n with
  | zero => exact ⟨T, subset_rfl, h⟩
  | succ n ih =>
    obtain ⟨T', h1, h2⟩ := ih
    obtain ⟨T'', h3, h4⟩ := exists_superset_hasUnitExpansion_succ z hm h2
    exact ⟨T'', h1.trans h3, h4⟩
end

theorem mem_of_forall_exists_sub_mem_pow {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (m I : Ideal S) (hm : m ≠ ⊤) (g : S)
    (h : ∀ N, ∃ a ∈ I, g - a ∈ m ^ N) : g ∈ I := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ I) m hm
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot S, ← hb, Submodule.mem_iInf]
  intro N
  obtain ⟨a, ha, hg⟩ := h N
  have e : Ideal.Quotient.mk I g = (g - a) • (1 : S ⧸ I) := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 ha, sub_zero]
  rw [e]
  exact Submodule.smul_mem_smul hg trivial

end Desingularization.LogResolution.ThickLocalUniformization.MonomialBoundsOnBall

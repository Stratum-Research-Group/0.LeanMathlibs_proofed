import Desingularization.WeakFactorization.MonomialIdealMembership.MonomialIdeals
namespace Desingularization.WeakFactorization.MonomialIdealMembership

universe u

variable {A : Type u} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem excessDegree_eq_add_filter (B : Finset (ι → ℕ)) (p : (ι → ℕ) → Prop) [DecidablePred p] :
    excessDegree B = excessDegree (B.filter p) + excessDegree (B.filter (fun b => ¬ p b)) := by
  unfold excessDegree
  rw [Finset.sum_filter_add_sum_filter_not]

theorem excessDegree_insert_le (B : Finset (ι → ℕ)) (x : ι → ℕ) : excessDegree (insert x B) ≤ (degree x - 1) + excessDegree B := by
  by_cases hx : x ∈ B
  · rw [Finset.insert_eq_of_mem hx]
    omega
  · unfold excessDegree
    rw [Finset.sum_insert hx]

theorem excessDegree_union_le (B C : Finset (ι → ℕ)) : excessDegree (B ∪ C) ≤ excessDegree B + excessDegree C := by
  unfold excessDegree
  have h : ∑ b ∈ B ∪ C, (degree b - 1) + ∑ b ∈ B ∩ C, (degree b - 1) =
      ∑ b ∈ B, (degree b - 1) + ∑ b ∈ C, (degree b - 1) := Finset.sum_union_inter
  omega

theorem monomialIdeal_mono (y : ι → A) {B C : Finset (ι → ℕ)} (h : B ⊆ C) : monomialIdeal y B ≤ monomialIdeal y C := by
  unfold monomialIdeal
  exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem monomialIdeal_union (y : ι → A) (B C : Finset (ι → ℕ)) : monomialIdeal y (B ∪ C) = monomialIdeal y B ⊔ monomialIdeal y C := by
  unfold monomialIdeal
  rw [Finset.coe_union, Set.image_union, Ideal.span_union]

theorem monomial_mem_monomialIdeal (y : ι → A) {B : Finset (ι → ℕ)} {b : ι → ℕ} (hb : b ∈ B) : monomial y b ∈ monomialIdeal y B := by
  unfold monomialIdeal
  exact Ideal.subset_span ⟨b, Finset.mem_coe.mpr hb, rfl⟩

theorem monomialIdeal_insert_single (y : ι → A) (B : Finset (ι → ℕ)) (s : ι) :
    monomialIdeal y (insert (Pi.single s 1) B) = Ideal.span {y s} ⊔ monomialIdeal y B := by
  rw [Finset.insert_eq, monomialIdeal_union]
  congr 1
  unfold monomialIdeal
  rw [Finset.coe_singleton, Set.image_singleton, monomial_single]

private theorem excessDegree_image_sub_single_lt (B : Finset (ι → ℕ)) (s : ι) (b : ι → ℕ) (hb : b ∈ B)
    (hbs : b s ≠ 0) (hdeg : 2 ≤ degree b) :
    excessDegree ((B.filter (fun b => b s ≠ 0)).image (fun b => b - Pi.single s 1)) <
      excessDegree (B.filter (fun b => b s ≠ 0)) := by
  unfold excessDegree
  calc ∑ c ∈ (B.filter (fun b => b s ≠ 0)).image (fun b => b - Pi.single s 1), (degree c - 1)
      ≤ ∑ c ∈ B.filter (fun b => b s ≠ 0), (degree (c - Pi.single s 1) - 1) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = ∑ c ∈ B.filter (fun b => b s ≠ 0), (degree c - 1 - 1) :=
        Finset.sum_congr rfl (fun c hc => by rw [degree_sub_single c s (Finset.mem_filter.mp hc).2])
    _ < ∑ c ∈ B.filter (fun b => b s ≠ 0), (degree c - 1) :=
        Finset.sum_lt_sum (fun c _ => Nat.sub_le _ _) ⟨b, Finset.mem_filter.mpr ⟨hb, hbs⟩, by omega⟩

private theorem mem_union_of_mul_mem (y : ι → A) (B : Finset (ι → ℕ)) (s : ι) (m : A)
    (hm : y s * m ∈ monomialIdeal y B)
    (hcol : ∀ f, y s * f ∈ monomialIdeal y (B.filter (fun b => b s = 0)) →
      f ∈ monomialIdeal y (B.filter (fun b => b s = 0))) :
    m ∈ monomialIdeal y (B.filter (fun b => b s = 0) ∪
      (B.filter (fun b => b s ≠ 0)).image (fun b => b - Pi.single s 1)) := by
  rw [monomialIdeal_split y B s] at hm
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hm
  obtain ⟨v, hv, rfl⟩ := Ideal.mem_span_singleton_mul.mp hw
  have hmv : y s * (m - v) = u := by
    rw [mul_sub, ← huw]
    ring
  have h1 : m - v ∈ monomialIdeal y (B.filter (fun b => b s = 0)) := hcol _ (hmv ▸ hu)
  rw [monomialIdeal_union]
  exact Submodule.mem_sup.mpr ⟨m - v, h1, v, hv, by ring⟩

theorem mem_of_mul_mem_monomialIdeal (y : ι → A) (hP : IsPrimeCoordinateFamily y) : ∀ (n : ℕ) (B : Finset (ι → ℕ)) (t : ι), excessDegree B ≤ n →
    (∀ b ∈ B, b t = 0) → ∀ f, y t * f ∈ monomialIdeal y B → f ∈ monomialIdeal y B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B t hn hB f hf
  by_cases hbig : ∃ b ∈ B, 2 ≤ degree b
  · obtain ⟨b, hb, hdeg⟩ := hbig
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp [degree] at hdeg
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hb0
    have hs' : b s ≠ 0 := hs
    have hst : s ≠ t := by
      rintro rfl
      exact hs' (hB b hb)
    have hsum : excessDegree B = excessDegree (B.filter (fun b => b s = 0)) +
        excessDegree (B.filter (fun b => b s ≠ 0)) := excessDegree_eq_add_filter B (fun b => b s = 0)
    have himg := excessDegree_image_sub_single_lt B s b hb hs' hdeg
    have hD := excessDegree_insert_le (B.filter (fun b => b s = 0)) (Pi.single s 1)
    rw [degree_single] at hD
    have hU := excessDegree_union_le (B.filter (fun b => b s = 0))
      ((B.filter (fun b => b s ≠ 0)).image (fun b => b - Pi.single s 1))
    have hB0le : monomialIdeal y (B.filter (fun b => b s = 0)) ≤ monomialIdeal y B :=
      monomialIdeal_mono y (Finset.filter_subset _ _)
    have hBD : monomialIdeal y B ≤ Ideal.span {y s} ⊔ monomialIdeal y (B.filter (fun b => b s = 0)) := by
      rw [monomialIdeal_split y B s]
      exact sup_le le_sup_right (le_trans Ideal.mul_le_left le_sup_left)
    have hfD : f ∈ monomialIdeal y (insert (Pi.single s 1) (B.filter (fun b => b s = 0))) := by
      refine ih _ (by omega) _ t le_rfl ?_ f ?_
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · simp [hst.symm]
        · exact hB c (Finset.mem_filter.mp hc).1
      · rw [monomialIdeal_insert_single]
        exact hBD hf
    rw [monomialIdeal_insert_single] at hfD
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hfD
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h2 : y s * (y t * g) ∈ monomialIdeal y B := by
      have e : y s * (y t * g) = y t * (g * y s + c) - y t * c := by ring
      rw [e]
      exact Ideal.sub_mem _ hf (hB0le (Ideal.mul_mem_left _ _ hc))
    have h3 := mem_union_of_mul_mem y B s _ h2
      (fun f' hf' => ih _ (by omega) _ s le_rfl (fun c hc => (Finset.mem_filter.mp hc).2) f' hf')
    have h4 := ih _ (by omega) _ t le_rfl (by
      intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hB c (Finset.mem_filter.mp hc).1
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
        simp [hB c' (Finset.mem_filter.mp hc').1]) g h3
    rw [monomialIdeal_union] at h4
    obtain ⟨g0, hg0, g1, hg1, rfl⟩ := Submodule.mem_sup.mp h4
    rw [monomialIdeal_split y B s]
    have e : (g0 + g1) * y s + c = (y s * g0 + c) + y s * g1 := by ring
    rw [e]
    exact Submodule.add_mem_sup (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg0) hc)
      (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hg1)
  · push Not at hbig
    by_cases h0 : (0 : ι → ℕ) ∈ B
    · have h1 := monomial_mem_monomialIdeal y h0
      rw [monomial_zero] at h1
      rw [(Ideal.eq_top_iff_one _).mpr h1]
      exact Submodule.mem_top
    · have hI : monomialIdeal y B =
          Ideal.span (y '' ((Finset.univ.filter (fun s => Pi.single s 1 ∈ B) : Finset ι) : Set ι)) := by
        unfold monomialIdeal
        congr 1
        ext x
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hd : degree b = 1 := by
            have h2 := hbig b hb
            have h3 : degree b ≠ 0 := fun h => h0 (eq_zero_of_degree_eq_zero b h ▸ hb)
            omega
          obtain ⟨s, rfl⟩ := exists_eq_single_of_degree_eq_one b hd
          exact ⟨s, by simpa using hb, (monomial_single y s).symm⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨Pi.single s 1, by simpa using hs, monomial_single y s⟩
      rw [hI] at hf ⊢
      rcases (hP.1 _).mem_or_mem hf with h | h
      · exfalso
        refine hP.2 _ t ?_ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro ht
        have := hB _ ht
        simp at this
      · exact h

theorem exists_eq_zero_of_one_mem (y : ι → A) (hP : IsPrimeCoordinateFamily y) (B : Finset (ι → ℕ)) (h1 : (1 : A) ∈ monomialIdeal y B) : ∃ b ∈ B, b = 0 := by
  by_contra hne
  push Not at hne
  have hle : monomialIdeal y B ≤ Ideal.span (y '' ((Finset.univ : Finset ι) : Set ι)) := by
    unfold monomialIdeal
    rw [Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (hne b hb)
    rw [monomial_eq_mul_sub_single y b s hs]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, Finset.mem_coe.mpr (Finset.mem_univ s), rfl⟩)
  exact (hP.1 Finset.univ).ne_top ((Ideal.eq_top_iff_one _).mpr (hle h1))

theorem exists_le_of_monomial_mem (y : ι → A) (hP : IsPrimeCoordinateFamily y) : ∀ (n : ℕ) (a : ι → ℕ) (B : Finset (ι → ℕ)), degree a ≤ n →
    monomial y a ∈ monomialIdeal y B → ∃ b ∈ B, b ≤ a := by
  intro n
  induction n with
  | zero =>
    intro a B ha hm
    have h : a = 0 := eq_zero_of_degree_eq_zero a (by omega)
    subst h
    rw [monomial_zero] at hm
    obtain ⟨b, hb, rfl⟩ := exists_eq_zero_of_one_mem y hP B hm
    exact ⟨0, hb, le_rfl⟩
  | succ n ih =>
    intro a B ha hm
    by_cases ha0 : a = 0
    · subst ha0
      rw [monomial_zero] at hm
      obtain ⟨b, hb, rfl⟩ := exists_eq_zero_of_one_mem y hP B hm
      exact ⟨0, hb, le_rfl⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.mp ha0
    have hs' : a s ≠ 0 := hs
    rw [monomial_eq_mul_sub_single y a s hs'] at hm
    have hcol := mem_union_of_mul_mem y B s _ hm
      (fun f hf => mem_of_mul_mem_monomialIdeal y hP _ _ s le_rfl (fun b hb => (Finset.mem_filter.mp hb).2) f hf)
    obtain ⟨b', hb', hle⟩ := ih (a - Pi.single s 1) _ (by rw [degree_sub_single a s hs']; omega) hcol
    rcases Finset.mem_union.mp hb' with h0 | h1
    · exact ⟨b', (Finset.mem_filter.mp h0).1, fun i => le_trans (hle i) (Nat.sub_le _ _)⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hbB, hbs⟩ := Finset.mem_filter.mp hb
      refine ⟨b, hbB, ?_⟩
      calc b = b - Pi.single s 1 + Pi.single s 1 := (sub_single_add_single b s hbs).symm
        _ ≤ a - Pi.single s 1 + Pi.single s 1 := add_le_add hle le_rfl
        _ = a := sub_single_add_single a s hs'

end Desingularization.WeakFactorization.MonomialIdealMembership

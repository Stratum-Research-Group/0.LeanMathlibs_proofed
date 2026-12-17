import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialDegreeIdealColon
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A)

theorem isQuasiRegular_empty (J : Ideal A) : IsQuasiRegular x J ∅ := by
  intro n T c hT hs a ha
  have h0 : ∀ b ∈ T, b = 0 := fun b hb => funext fun i => (hT b hb).1 i (Finset.notMem_empty i)
  have hs' : ∑ b ∈ T, monomial x b * c b = c a := by
    rw [Finset.sum_eq_single a]
    · rw [h0 a ha, monomial_zero, one_mul]
    · intro b hb hba; exact absurd ((h0 b hb).trans (h0 a ha).symm) hba
    · intro h; exact absurd ha h
  have hn : n = 0 := by
    have := (hT a ha).2; rw [h0 a ha] at this; simp [totalDegree] at this; omega
  subst hn; rw [hs'] at hs; exact hs

theorem coeff_mem_and_sum_filter_mem_of_sum_mem_insert {J : Ideal A} {t : ι} {V' : Finset ι} (ht : t ∉ V') (hH : NonZeroDivisorCondition x J (insert t V'))
    (hQ : IsQuasiRegular x J V') (hQ' : IsQuasiRegular x (J ⊔ Ideal.span {x t}) V') {n : ℕ} {T : Finset (ι → ℕ)}
    {c : (ι → ℕ) → A} (hT : ∀ a ∈ T, SupportedIn (insert t V') a ∧ totalDegree a = n)
    (hs : ∑ a ∈ T, monomial x a * c a ∈ J ⊔ monomialDegreeIdeal x (insert t V') (n + 1)) :
    (∀ a ∈ T, a t = 0 → c a ∈ J ⊔ monomialDegreeIdeal x (insert t V') 1) ∧
    ∑ a ∈ T.filter (fun a => a t ≠ 0), monomial x (a - Pi.single t 1) * c a ∈ J ⊔ monomialDegreeIdeal x (insert t V') n := by
  classical
  set V := insert t V' with hV
  set T0 := T.filter (fun a => a t = 0) with hT0
  set T1 := T.filter (fun a => ¬ a t = 0) with hT1
  set J' := J ⊔ Ideal.span {x t} with hJ'
  have hsplit : ∑ a ∈ T, monomial x a * c a = ∑ a ∈ T0, monomial x a * c a + ∑ a ∈ T1, monomial x a * c a :=
    (Finset.sum_filter_add_sum_filter_not T (fun a => a t = 0) _).symm
  have hT1t : ∑ a ∈ T1, monomial x a * c a = x t * ∑ a ∈ T1, monomial x (a - Pi.single t 1) * c a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_eq_mul_monomial_sub_single x (Finset.mem_filter.mp ha).2]; ring
  have hxt : x t ∈ J' := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hle : J ⊔ monomialDegreeIdeal x V (n + 1) ≤ J' ⊔ monomialDegreeIdeal x V' (n + 1) := by
    refine sup_le (le_sup_left.trans le_sup_left) fun g hg => ?_
    obtain ⟨p, hp, q, _, rfl⟩ := exists_add_mul_of_mem_monomialDegreeIdeal_insert x hg
    exact add_mem (Submodule.mem_sup_right hp) (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ hxt))
  have hA : ∑ a ∈ T0, monomial x a * c a ∈ J' ⊔ monomialDegreeIdeal x V' (n + 1) := by
    have e : ∑ a ∈ T0, monomial x a * c a =
        ∑ a ∈ T, monomial x a * c a - x t * ∑ a ∈ T1, monomial x (a - Pi.single t 1) * c a := by
      rw [hsplit, hT1t]; ring
    rw [e]
    exact sub_mem (hle hs) (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ hxt))
  have hT0s : ∀ a ∈ T0, SupportedIn V' a ∧ totalDegree a = n := by
    intro a ha
    obtain ⟨haT, hat⟩ := Finset.mem_filter.mp ha
    refine ⟨fun i hi => ?_, (hT a haT).2⟩
    by_cases hit : i = t
    · rw [hit]; exact hat
    · exact (hT a haT).1 i (by simp [hV, hit, hi])
  have hc0 : ∀ a ∈ T0, c a ∈ J' ⊔ monomialDegreeIdeal x V' 1 := hQ' n T0 c hT0s hA
  have hle1 : J' ⊔ monomialDegreeIdeal x V' 1 ≤ J ⊔ monomialDegreeIdeal x V 1 := by
    refine sup_le (sup_le le_sup_left ?_) (le_sup_of_le_right (monomialDegreeIdeal_le_of_subset_of_le x (Finset.subset_insert _ _) le_rfl))
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine Submodule.mem_sup_right ?_
    rw [← monomial_single x t]
    exact monomial_mem_monomialDegreeIdeal x (supportedIn_single (Finset.mem_insert_self _ _)) (by rw [totalDegree_single])
  refine ⟨fun a ha hat => hle1 (hc0 a (Finset.mem_filter.mpr ⟨ha, hat⟩)), ?_⟩
  have hex : ∀ a, ∃ j : A, ∃ w : A, ∃ d : A, a ∈ T0 → (j ∈ J ∧ d ∈ monomialDegreeIdeal x V' 1 ∧ c a = j + x t * w + d) := by
    intro a
    by_cases ha : a ∈ T0
    · obtain ⟨u, hu, d, hd, hud⟩ := Submodule.mem_sup.mp (hc0 a ha)
      obtain ⟨j, hj, s, hs, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      exact ⟨j, w, d, fun _ => ⟨hj, hd, by rw [← hud]; ring⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h ha⟩
  choose j w d hjwd using hex
  set G := ∑ a ∈ T1, monomial x (a - Pi.single t 1) * c a + ∑ a ∈ T0, monomial x a * w a with hG
  have e2 : ∑ a ∈ T0, monomial x a * (x t * w a) = ∑ a ∈ T0, monomial x a * c a - ∑ a ∈ T0, monomial x a * j a
      - ∑ a ∈ T0, monomial x a * d a := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hjwd a ha).2.2]; ring
  have e3 : x t * G = ∑ a ∈ T, monomial x a * c a - ∑ a ∈ T0, monomial x a * j a - ∑ a ∈ T0, monomial x a * d a := by
    have e4 : x t * ∑ a ∈ T0, monomial x a * w a = ∑ a ∈ T0, monomial x a * (x t * w a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hG, mul_add, e4, e2, ← hT1t, hsplit]; ring
  have hxG : x t * G ∈ J ⊔ monomialDegreeIdeal x V (n + 1) := by
    rw [e3]
    refine sub_mem (sub_mem hs (Submodule.mem_sup_left (Submodule.sum_mem _ fun a ha =>
      Ideal.mul_mem_left _ _ (hjwd a ha).1))) (Submodule.mem_sup_right ?_)
    refine Submodule.sum_mem _ fun a ha => ?_
    have := monomial_mul_mem_monomialDegreeIdeal x (hT0s a ha).1 (hjwd a ha).2.1
    rw [(hT0s a ha).2, add_comm] at this
    exact monomialDegreeIdeal_le_of_subset_of_le x (Finset.subset_insert _ _) le_rfl this
  have hGm := mem_sup_monomialDegreeIdeal_insert_of_mul_mem x ht hH hQ hxG
  have hw : ∑ a ∈ T0, monomial x a * w a ∈ monomialDegreeIdeal x V n :=
    sum_monomial_mul_mem_monomialDegreeIdeal x T0 w fun a ha => ⟨supportedIn_mono (Finset.subset_insert _ _) (hT0s a ha).1, (hT0s a ha).2⟩
  have : ∑ a ∈ T1, monomial x (a - Pi.single t 1) * c a = G - ∑ a ∈ T0, monomial x a * w a := by rw [hG]; ring
  rw [this]
  exact sub_mem hGm (Submodule.mem_sup_right hw)

theorem isQuasiRegular_insert {t : ι} {V' : Finset ι} (ht : t ∉ V') (IH : ∀ J : Ideal A, NonZeroDivisorCondition x J V' → IsQuasiRegular x J V')
    (J : Ideal A) (hH : NonZeroDivisorCondition x J (insert t V')) : IsQuasiRegular x J (insert t V') := by
  classical
  have hQ : IsQuasiRegular x J V' := IH J (nonZeroDivisorCondition_of_subset x hH (Finset.subset_insert _ _))
  have hH' : NonZeroDivisorCondition x (J ⊔ Ideal.span {x t}) V' := by
    intro S hS i hi hiS g hg
    have e : J ⊔ Ideal.span {x t} ⊔ monomialDegreeIdeal x S 1 = J ⊔ monomialDegreeIdeal x (insert t S) 1 := by
      rw [monomialDegreeIdeal_one, monomialDegreeIdeal_one, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_assoc]
    rw [e] at hg ⊢
    exact hH (insert t S) (Finset.insert_subset_insert _ hS) i (Finset.mem_insert_of_mem hi)
      (by simp only [Finset.mem_insert, not_or]; exact ⟨fun h => ht (h ▸ hi), hiS⟩) g hg
  have hQ' := IH _ hH'
  intro n
  induction n with
  | zero =>
    intro T c hT hs a ha
    have ha0 : a = 0 := eq_zero_of_totalDegree_eq_zero (hT a ha).2
    exact (coeff_mem_and_sum_filter_mem_of_sum_mem_insert x ht hH hQ hQ' hT hs).1 a ha (by simp [ha0])
  | succ m ihm =>
    intro T c hT hs a ha
    obtain ⟨h0, h1⟩ := coeff_mem_and_sum_filter_mem_of_sum_mem_insert x ht hH hQ hQ' hT hs
    by_cases hat : a t = 0
    · exact h0 a ha hat
    · set T1 := T.filter (fun a => a t ≠ 0) with hT1
      have hinj : Set.InjOn (fun a : ι → ℕ => a - Pi.single t 1) ↑T1 := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        rw [← sub_single_add_single ha', ← sub_single_add_single hb']
        simp only at hab; rw [hab]
      have key := ihm (T1.image (fun a => a - Pi.single t 1)) (fun b => c (b + Pi.single t 1)) ?_ ?_
        (a - Pi.single t 1) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hat⟩))
      · simpa only [sub_single_add_single hat] using key
      · intro b hb
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hb
        have h2 := hT a' (Finset.mem_filter.mp ha').1
        have hne := (Finset.mem_filter.mp ha').2
        exact ⟨supportedIn_sub_single h2.1 t, by have := totalDegree_sub_single_add_one hne; omega⟩
      · rw [Finset.sum_image hinj]
        convert h1 using 1
        exact Finset.sum_congr rfl fun a ha => by rw [sub_single_add_single (Finset.mem_filter.mp ha).2]

theorem isQuasiRegular_of_nonZeroDivisorCondition (V : Finset ι) : ∀ J : Ideal A, NonZeroDivisorCondition x J V → IsQuasiRegular x J V := by
  induction V using Finset.induction_on with
  | empty => intro J _; exact isQuasiRegular_empty x J
  | insert t V' ht IH => exact isQuasiRegular_insert x ht IH

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

import Mathlib
universe u

namespace Desingularization.FunctorialResolution.LocalBaseChange

variable {A : Type u} [CommRing A]

theorem exists_mem_generator_of_localization_principal (I p : Ideal A) [p.IsPrime] (Ap : Type u) [CommRing Ap] [Algebra A Ap]
    [IsLocalization.AtPrime Ap p] (t : Ap) (ht : t ∈ nonZeroDivisors Ap)
    (hI : I.map (algebraMap A Ap) = Ideal.span {t}) :
    ∃ g ∈ I, I.map (algebraMap A Ap) = Ideal.span {algebraMap A Ap g} ∧
      algebraMap A Ap g ∈ nonZeroDivisors Ap := by
  have ht' : t ∈ I.map (algebraMap A Ap) := hI ▸ Ideal.mem_span_singleton_self t
  obtain ⟨⟨⟨x, hx⟩, s⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl Ap).mp ht'
  have hu : IsUnit (algebraMap A Ap s) := IsLocalization.map_units Ap s
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hI]
    rw [← he]
    exact (Ideal.span_singleton_mul_right_unit hu t).symm
  · rw [← he]
    exact mul_mem ht hu.mem_nonZeroDivisors

private lemma exists_not_mem_mul_mem_of_fg' {p : Ideal A} [p.IsPrime] {K L : Ideal A} (hK : K.FG)
    (h : ∀ x ∈ K, ∃ u ∉ p, u * x ∈ L) : ∃ s ∉ p, ∀ x ∈ K, s * x ∈ L := by
  classical
  obtain ⟨F, rfl⟩ := hK
  have key : ∀ G : Finset A, G ⊆ F → ∃ s ∉ p, ∀ f ∈ G, s * f ∈ L := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, fun h1 => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr h1), ?_⟩
      simp
    | insert a G ha ih =>
      intro hG
      obtain ⟨s, hs, hsG⟩ := ih (fun y hy => hG (Finset.mem_insert_of_mem hy))
      obtain ⟨u, hu, hua⟩ := h a (Ideal.subset_span (hG (Finset.mem_insert_self a G)))
      refine ⟨u * s, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hu hs, ?_⟩
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [mul_comm u s, mul_assoc]; exact L.mul_mem_left s hua
      · rw [mul_assoc]; exact L.mul_mem_left u (hsG f hf)
  obtain ⟨s, hs, hsF⟩ := key F subset_rfl
  refine ⟨s, hs, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact hsF y hy
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact L.add_mem hy hz
  | smul c y _ hy => rw [smul_eq_mul, mul_left_comm]; exact L.mul_mem_left c hy

theorem exists_basicOpen_principal_of_localization_principal [IsNoetherianRing A] (I p : Ideal A) [p.IsPrime] (Ap : Type u) [CommRing Ap] [Algebra A Ap]
    [IsLocalization.AtPrime Ap p] (t : Ap) (ht : t ∈ nonZeroDivisors Ap)
    (hI : I.map (algebraMap A Ap) = Ideal.span {t}) :
    ∃ s ∉ p, ∃ g ∈ I, ∀ (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S],
      I.map (algebraMap A S) = Ideal.span {algebraMap A S g} ∧ algebraMap A S g ∈ nonZeroDivisors S := by
  obtain ⟨g, hgI, hgspan, hgnzd⟩ := exists_mem_generator_of_localization_principal I p Ap t ht hI
  have h1 : ∀ x ∈ I, ∃ u ∉ p, u * x ∈ Ideal.span {g} := by
    intro x hx
    have hx' : algebraMap A Ap x ∈ Ideal.span {algebraMap A Ap g} :=
      hgspan ▸ Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx'
    obtain ⟨⟨a, s0⟩, hya⟩ := IsLocalization.surj p.primeCompl y
    have hxy : algebraMap A Ap (x * s0) = algebraMap A Ap (g * a) := by
      simp only at hya
      rw [map_mul, map_mul, ← hy, ← hya]; ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl Ap).mp hxy
    refine ⟨c * s0, fun hm => ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem ‹_› hm with hm | hm
      · exact c.2 hm
      · exact s0.2 hm
    · rw [Ideal.mem_span_singleton']
      exact ⟨c * a, by linear_combination hc.symm⟩
  have h2 : ∀ x ∈ LinearMap.ker (LinearMap.mulLeft A g), ∃ u ∉ p, u * x ∈ (⊥ : Ideal A) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hx
    have h0 : algebraMap A Ap x = 0 := by
      have hm : algebraMap A Ap x * algebraMap A Ap g = 0 := by rw [← map_mul, mul_comm, hx, map_zero]
      exact (mem_nonZeroDivisors_iff.mp hgnzd).2 _ hm
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl Ap x).mp h0
    exact ⟨c, c.2, by rw [Submodule.mem_bot]; exact hc⟩
  obtain ⟨s1, hs1, hs1I⟩ := exists_not_mem_mul_mem_of_fg' (p := p) (IsNoetherian.noetherian I) h1
  obtain ⟨s2, hs2, hs2K⟩ := exists_not_mem_mul_mem_of_fg' (p := p) (IsNoetherian.noetherian _) h2
  refine ⟨s1 * s2, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hs1 hs2, g, hgI, ?_⟩
  intro S _ _ _
  have hs : IsUnit (algebraMap A S (s1 * s2)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hs
  have hu1 : IsUnit (algebraMap A S s1) := isUnit_of_mul_isUnit_left hs
  have hu2 : IsUnit (algebraMap A S s2) := isUnit_of_mul_isUnit_right hs
  constructor
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hs1I x hx)
      apply (Ideal.unit_mul_mem_iff_mem _ hu1).mp
      rw [← map_mul, ← hb, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hgI
  · have key : ∀ z : S, z * algebraMap A S g = 0 → z = 0 := by
      intro z hz
      obtain ⟨⟨a, m⟩, hzm⟩ := IsLocalization.surj (Submonoid.powers (s1 * s2)) z
      simp only at hzm
      have ha0 : algebraMap A S (a * g) = 0 := by
        rw [map_mul, ← hzm, mul_right_comm, hz, zero_mul]
      obtain ⟨n, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (s1 * s2)) S _).mp ha0
      have hker : (n : A) * a ∈ LinearMap.ker (LinearMap.mulLeft A g) := by
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
        linear_combination hn
      have h3 := hs2K _ hker
      rw [Submodule.mem_bot] at h3
      have h4 : algebraMap A S s2 * (algebraMap A S n * algebraMap A S a) = 0 := by
        rw [← map_mul, ← map_mul, h3, map_zero]
      rw [hu2.mul_right_eq_zero, (IsLocalization.map_units S n).mul_right_eq_zero] at h4
      rw [h4] at hzm
      exact (IsLocalization.map_units S m).mul_left_eq_zero.mp hzm
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩

end Desingularization.FunctorialResolution.LocalBaseChange

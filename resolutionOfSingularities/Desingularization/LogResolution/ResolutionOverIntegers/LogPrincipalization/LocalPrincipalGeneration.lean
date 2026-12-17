import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
universe u

section
variable {B : Type u} [CommRing B] (𝔭 : Ideal B) [𝔭.IsPrime] {L : Type u} [CommRing L] [Algebra B L]
  [IsLocalization.AtPrime L 𝔭]

include 𝔭 in
theorem exists_mul_eq_mul_of_mem_span_singleton {a P : B} (h : algebraMap B L a ∈ Ideal.span {algebraMap B L P}) :
    ∃ t ∉ 𝔭, ∃ c : B, t * a = c * P := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl y
  have e : algebraMap B L (c * P) = algebraMap B L ((s : B) * a) := by
    rw [map_mul, map_mul, ← hy, ← mul_assoc, mul_comm (algebraMap B L (s : B)), IsLocalization.mk'_spec]
  obtain ⟨⟨t, ht⟩, e'⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl L).mp e
  refine ⟨t * s, fun hm => ?_, t * c, ?_⟩
  · rcases (‹𝔭.IsPrime›).mem_or_mem hm with h1 | h1
    · exact ht h1
    · exact s.2 h1
  · linear_combination -e'

theorem prod_notMem_of_forall_notMem {ι : Type*} (s : Finset ι) (t : ι → B) (ht : ∀ i ∈ s, t i ∉ 𝔭) : ∏ i ∈ s, t i ∉ 𝔭 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact fun h1 => (‹𝔭.IsPrime›).ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hm
    rcases (‹𝔭.IsPrime›).mem_or_mem hm with h1 | h1
    · exact ht a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) h1

theorem isUnit_algebraMap_of_dvd {h t : B} (hd : t ∣ h) (B' : Type u) [CommRing B'] [Algebra B B']
    [IsLocalization.Away h B'] : IsUnit (algebraMap B B' t) :=
  isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit h)

include 𝔭 in
theorem exists_away_map_eq_span_singleton {𝔞 : Ideal B} (hfg : 𝔞.FG) {a : B} (ha : a ∈ 𝔞)
    (hL : 𝔞.map (algebraMap B L) = Ideal.span {algebraMap B L a}) {s0 : B} (hs0 : s0 ∉ 𝔭) :
    ∃ h ∉ 𝔭, s0 ∣ h ∧ ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [IsLocalization.Away h B'],
      𝔞.map (algebraMap B B') = Ideal.span {algebraMap B B' a} := by
  classical
  obtain ⟨G, hG⟩ := hfg
  have key : ∀ g ∈ G, ∃ t ∉ 𝔭, ∃ c : B, t * g = c * a := fun g hg => by
    apply exists_mul_eq_mul_of_mem_span_singleton 𝔭 (L := L)
    rw [← hL]
    exact Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span hg)
  choose! t ht c hc using key
  refine ⟨s0 * ∏ g ∈ G, t g, fun hm => ?_, dvd_mul_right _ _, ?_⟩
  · rcases (‹𝔭.IsPrime›).mem_or_mem hm with h1 | h1
    · exact hs0 h1
    · exact prod_notMem_of_forall_notMem 𝔭 G t ht h1
  · intro B' _ _ _
    apply le_antisymm
    · rw [← hG, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hu : IsUnit (algebraMap B B' (t g)) := isUnit_algebraMap_of_dvd
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem t hg) s0) B'
      have e : algebraMap B B' (t g) * algebraMap B B' g = algebraMap B B' (c g) * algebraMap B B' a := by
        rw [← map_mul, ← map_mul, hc g hg]
      have e2 : algebraMap B B' g = (hu.unit⁻¹ : B'ˣ) * algebraMap B B' (c g) * algebraMap B B' a := by
        rw [mul_assoc, ← e, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [e2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ ha
end

section
variable {B : Type u} [CommRing B] {L : Type u} [CommRing L] [IsLocalRing L] [Algebra B L]

theorem exists_mem_map_eq_span_singleton_of_fg {𝔞 : Ideal B} (hfg : 𝔞.FG) {y : L} (hy : 𝔞.map (algebraMap B L) = Ideal.span {y}) :
    ∃ a ∈ 𝔞, 𝔞.map (algebraMap B L) = Ideal.span {algebraMap B L a} := by
  classical
  obtain ⟨G, hG⟩ := hfg
  have hmap : 𝔞.map (algebraMap B L) = Ideal.span ((G.image (algebraMap B L) : Finset L) : Set L) := by
    rw [← hG, Ideal.map_span, Finset.coe_image]
  have hyG : y ∈ Ideal.span ((G.image (algebraMap B L) : Finset L) : Set L) := by
    rw [← hmap, hy]; exact Ideal.mem_span_singleton_self _
  obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).mp hyG
  have hc : ∀ z ∈ G.image (algebraMap B L), ∃ c : L, z = c * y := fun z hz => by
    have : z ∈ Ideal.span {y} := by
      rw [← hy, hmap]; exact Ideal.subset_span hz
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨c, hc.symm⟩
  choose! c hc using hc
  by_cases hall : ∀ z ∈ G.image (algebraMap B L), f z * c z ∈ IsLocalRing.maximalIdeal L
  · have hsum : ∑ z ∈ G.image (algebraMap B L), f z * c z ∈ IsLocalRing.maximalIdeal L :=
      Ideal.sum_mem _ hall
    have hy0 : (1 - ∑ z ∈ G.image (algebraMap B L), f z * c z) * y = 0 := by
      have : y = (∑ z ∈ G.image (algebraMap B L), f z * c z) * y := by
        conv_lhs => rw [← hf]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z hz => ?_
        calc f z • z = f z * (c z * y) := by rw [smul_eq_mul]; exact congrArg _ (hc z hz)
          _ = f z * c z * y := by ring
      linear_combination this
    have hu : IsUnit (1 - ∑ z ∈ G.image (algebraMap B L), f z * c z) := by
      by_contra hn
      have h1 : (1 - ∑ z ∈ G.image (algebraMap B L), f z * c z) ∈ IsLocalRing.maximalIdeal L :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      have := Ideal.add_mem _ h1 hsum
      rw [sub_add_cancel] at this
      exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have hy' : y = 0 := hu.mul_right_eq_zero.mp hy0
    exact ⟨0, 𝔞.zero_mem, by rw [hy, hy', map_zero]⟩
  · push_neg at hall
    obtain ⟨z, hz, hzm⟩ := hall
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
    have hcu : IsUnit (c (algebraMap B L g)) := by
      by_contra hn
      exact hzm (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hn))
    refine ⟨g, hG ▸ Ideal.subset_span hg, ?_⟩
    rw [hy]
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨u, hu'⟩ := hcu
      have : y = (u⁻¹ : Lˣ) * algebraMap B L g := by
        rw [hc _ hz, ← hu', ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff, hc _ hz]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings

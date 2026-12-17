import Foliation.AllRanks.Global.Assembly.SubalgebraLocalizationDerivations

open Foliation.Statement.RationalCharts Foliation.AllRanks.Global.Assembly

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem_prime {S : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] {b : S} (hb : b ∉ Q) : (b : K) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext (by simpa using h)
  rw [this]
  exact Q.zero_mem

theorem div_mem_subalgebraLocalization {S : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (a b : S) (hb : b ∉ Q) :
    (a : K) / (b : K) ∈ localizationAt S Q := by
  rw [← SetLike.mem_coe, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet]
  exact ⟨a, b, hb, rfl⟩

theorem mem_subalgebraLocalization_iff_exists_div {S : Subalgebra k K} {Q : Ideal S} [hQ : Q.IsPrime] (z : K) :
    z ∈ localizationAt S Q ↔ ∃ a b : S, b ∉ Q ∧ z = (a : K) / (b : K) := by
  rw [← SetLike.mem_coe, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet]
  rfl

theorem isUnit_div_subalgebraLocalization {S : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (a b : S) (ha : a ∉ Q) (hb : b ∉ Q) :
    IsUnit (⟨(a : K) / (b : K), div_mem_subalgebraLocalization a b hb⟩ : localizationAt S Q) := by
  have ha0 := coe_ne_zero_of_not_mem_prime ha
  have hb0 := coe_ne_zero_of_not_mem_prime hb
  refine isUnit_iff_exists_inv.2 ⟨⟨(b : K) / (a : K), div_mem_subalgebraLocalization b a ha⟩, ?_⟩
  apply Subtype.ext
  change (a : K) / (b : K) * ((b : K) / (a : K)) = 1
  field_simp

theorem not_isUnit_div_subalgebraLocalization {S : Subalgebra k K} {Q : Ideal S} [hQ : Q.IsPrime] (a b : S) (ha : a ∈ Q) (hb : b ∉ Q) :
    ¬ IsUnit (⟨(a : K) / (b : K), div_mem_subalgebraLocalization a b hb⟩ : localizationAt S Q) := by
  rintro ⟨u, hu⟩
  obtain ⟨c, d, hd, hcd⟩ := (mem_subalgebraLocalization_iff_exists_div (S := S) (Q := Q) _).1 ((u⁻¹ : (localizationAt S Q)ˣ) : localizationAt S Q).2
  have hb0 := coe_ne_zero_of_not_mem_prime hb
  have hd0 := coe_ne_zero_of_not_mem_prime hd
  have h1 : ((u : localizationAt S Q) : K) * ((u⁻¹ : (localizationAt S Q)ˣ) : K) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  rw [hu, hcd] at h1
  change (a : K) / (b : K) * ((c : K) / (d : K)) = 1 at h1
  have h2 : ((a * c : S) : K) = ((b * d : S) : K) := by
    push_cast
    field_simp at h1
    linear_combination h1
  have h3 : a * c = b * d := Subtype.ext h2
  have h4 : b * d ∈ Q := h3 ▸ Q.mul_mem_right c ha
  rcases hQ.mem_or_mem h4 with h | h
  · exact hb h
  · exact hd h

noncomputable def primeBelowSubalgebraLocalization {S S' : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (h' : S' ≤ localizationAt S Q) : Ideal S' :=
  (IsLocalRing.maximalIdeal (localizationAt S Q)).comap (Subalgebra.inclusion h')

instance instIsPrimePrimeBelowSubalgebraLocalization {S S' : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (h' : S' ≤ localizationAt S Q) :
    (primeBelowSubalgebraLocalization h').IsPrime := by
  unfold primeBelowSubalgebraLocalization; exact Ideal.comap_isPrime _ _

theorem mem_primeBelowSubalgebraLocalization {S S' : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (h' : S' ≤ localizationAt S Q) (z : S') :
    z ∈ primeBelowSubalgebraLocalization h' ↔ ¬ IsUnit (Subalgebra.inclusion h' z) := by
  unfold primeBelowSubalgebraLocalization
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem subalgebraLocalization_primeBelow_eq_of_between {S S' : Subalgebra k K} {Q : Ideal S} [Q.IsPrime] (h : S ≤ S')
    (h' : S' ≤ localizationAt S Q) : localizationAt S' (primeBelowSubalgebraLocalization h') = localizationAt S Q := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (mem_subalgebraLocalization_iff_exists_div z).1 hz
    rw [mem_primeBelowSubalgebraLocalization, not_not] at hb
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hb
    have hv' : (b : K) * (v : K) = 1 := congrArg Subtype.val hv
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv']
    exact (localizationAt S Q).mul_mem (h' a.2) v.2
  · intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (mem_subalgebraLocalization_iff_exists_div z).1 hz
    have hQ1 : (1 : S) ∉ Q := fun h1 => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 h1)
    have hbQ' : (⟨b, h b.2⟩ : S') ∉ primeBelowSubalgebraLocalization h' := by
      rw [mem_primeBelowSubalgebraLocalization, not_not]
      convert isUnit_div_subalgebraLocalization b 1 hb hQ1 using 1
      apply Subtype.ext
      show (b : K) = (b : K) / ((1 : S) : K)
      simp
    exact (mem_subalgebraLocalization_iff_exists_div (S := S') (Q := primeBelowSubalgebraLocalization h') _).2 ⟨⟨a, h a.2⟩, ⟨b, h b.2⟩, hbQ', rfl⟩

def awaySubalgebra (S : Subalgebra k K) (g : S) (hg : (g : K) ≠ 0) : Subalgebra k K where
  carrier := {z | ∃ a : S, ∃ n : ℕ, z = (a : K) / (g : K) ^ n}
  mul_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    exact ⟨a * b, n + m, by push_cast; rw [pow_add, div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    refine ⟨a * g ^ m + b * g ^ n, n + m, ?_⟩
    push_cast
    field_simp
    ring
  algebraMap_mem' c := ⟨algebraMap k S c, 0, by simp⟩

variable {S : Subalgebra k K} {g : S} {hg : (g : K) ≠ 0}

private theorem mem_awaySub_iff {z : K} : z ∈ awaySubalgebra S g hg ↔ ∃ a : S, ∃ n : ℕ, z = (a : K) / (g : K) ^ n :=
  Iff.rfl

theorem le_awaySubalgebra : S ≤ awaySubalgebra S g hg := fun z hz => mem_awaySub_iff.2 ⟨⟨z, hz⟩, 0, by simp⟩

theorem inv_mem_awaySubalgebra : (g : K)⁻¹ ∈ awaySubalgebra S g hg := mem_awaySub_iff.2 ⟨1, 1, by simp⟩

theorem awaySubalgebra_fg (hS : S.FG) : (awaySubalgebra S g hg).FG := by
  classical
  obtain ⟨G, hG⟩ := hS
  refine ⟨insert (g : K)⁻¹ G, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    rw [Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact inv_mem_awaySubalgebra
    · have hzS : z ∈ S := by rw [← hG]; exact Algebra.subset_adjoin hz
      exact le_awaySubalgebra hzS
  · intro z hz
    obtain ⟨a, n, rfl⟩ := mem_awaySub_iff.1 hz
    have hA : ∀ x ∈ S, x ∈ Algebra.adjoin k (↑(insert (g : K)⁻¹ G) : Set K) := by
      intro x hx
      rw [← hG] at hx
      exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _) hx
    have hi : (g : K)⁻¹ ∈ Algebra.adjoin k (↑(insert (g : K)⁻¹ G) : Set K) :=
      Algebra.subset_adjoin (by simp)
    rw [div_eq_mul_inv, ← inv_pow]
    exact Subalgebra.mul_mem _ (hA _ a.2) (Subalgebra.pow_mem _ hi n)

theorem awaySubalgebra_le_subalgebraLocalization {Q : Ideal S} [hQ : Q.IsPrime] (hgQ : g ∉ Q) : awaySubalgebra S g hg ≤ localizationAt S Q := by
  intro z hz
  obtain ⟨a, n, rfl⟩ := mem_awaySub_iff.1 hz
  have hgn : g ^ n ∉ Q := fun h => hgQ (hQ.mem_of_pow_mem n h)
  have := div_mem_subalgebraLocalization a (g ^ n) hgn
  rwa [SubmonoidClass.coe_pow] at this

def awaySubalgebraContraction (Q' : Ideal (awaySubalgebra S g hg)) : Ideal S := Q'.comap (Subalgebra.inclusion le_awaySubalgebra)

instance instIsPrimeAwaySubalgebraContraction (Q' : Ideal (awaySubalgebra S g hg)) [Q'.IsPrime] : (awaySubalgebraContraction Q').IsPrime := by
  unfold awaySubalgebraContraction; exact Ideal.comap_isPrime _ _

theorem not_mem_awaySubalgebraContraction (Q' : Ideal (awaySubalgebra S g hg)) [hQ' : Q'.IsPrime] : g ∉ awaySubalgebraContraction Q' := by
  intro h
  apply hQ'.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : awaySubalgebra S g hg) = Subalgebra.inclusion le_awaySubalgebra g * ⟨(g : K)⁻¹, inv_mem_awaySubalgebra⟩ := by
    apply Subtype.ext
    change (1 : K) = (g : K) * (g : K)⁻¹
    rw [mul_inv_cancel₀ hg]
  rw [h1]
  exact Q'.mul_mem_right _ h

theorem primeBelow_awaySubalgebraContraction_eq (Q' : Ideal (awaySubalgebra S g hg)) [Q'.IsPrime] :
    primeBelowSubalgebraLocalization (awaySubalgebra_le_subalgebraLocalization (Q := awaySubalgebraContraction Q') (not_mem_awaySubalgebraContraction Q')) = Q' := by
  ext z
  obtain ⟨a, n, hz⟩ := mem_awaySub_iff.1 z.2
  have hgn : g ^ n ∉ awaySubalgebraContraction Q' := fun h => not_mem_awaySubalgebraContraction Q' ((instIsPrimeAwaySubalgebraContraction Q').mem_of_pow_mem n h)
  have hz' : Subalgebra.inclusion (awaySubalgebra_le_subalgebraLocalization (Q := awaySubalgebraContraction Q') (not_mem_awaySubalgebraContraction Q')) z =
      ⟨(a : K) / ((g ^ n : S) : K), div_mem_subalgebraLocalization a (g ^ n) hgn⟩ := by
    apply Subtype.ext
    change (z : K) = (a : K) / ((g ^ n : S) : K)
    rw [hz, SubmonoidClass.coe_pow]
  have hrel : z * Subalgebra.inclusion le_awaySubalgebra (g ^ n) = Subalgebra.inclusion le_awaySubalgebra a := by
    apply Subtype.ext
    change (z : K) * ((g ^ n : S) : K) = (a : K)
    rw [hz, SubmonoidClass.coe_pow, div_mul_cancel₀ _ (pow_ne_zero n hg)]
  have hgnQ' : Subalgebra.inclusion le_awaySubalgebra (g ^ n) ∉ Q' := hgn
  rw [mem_primeBelowSubalgebraLocalization, hz']
  constructor
  · intro hnu
    by_contra hzQ
    apply hnu
    refine isUnit_div_subalgebraLocalization a (g ^ n) ?_ hgn
    intro ha
    have ha' : Subalgebra.inclusion le_awaySubalgebra a ∈ Q' := ha
    rw [← hrel] at ha'
    rcases Ideal.IsPrime.mem_or_mem ‹Q'.IsPrime› ha' with h | h
    · exact hzQ h
    · exact hgnQ' h
  · intro hzQ
    apply not_isUnit_div_subalgebraLocalization a (g ^ n) _ hgn
    show Subalgebra.inclusion le_awaySubalgebra a ∈ Q'
    rw [← hrel]
    exact Q'.mul_mem_right _ hzQ

theorem subalgebraLocalization_awaySubalgebra_eq_contraction (Q' : Ideal (awaySubalgebra S g hg)) [Q'.IsPrime] :
    localizationAt (awaySubalgebra S g hg) Q' = localizationAt S (awaySubalgebraContraction Q') := by
  have := subalgebraLocalization_primeBelow_eq_of_between (le_awaySubalgebra (hg := hg)) (awaySubalgebra_le_subalgebraLocalization (Q := awaySubalgebraContraction Q') (not_mem_awaySubalgebraContraction Q'))
  rw [primeBelow_awaySubalgebraContraction_eq] at this
  exact this

end Foliation.AllRanks.Global.Assembly

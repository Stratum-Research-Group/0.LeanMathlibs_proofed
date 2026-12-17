import Foliation.Curves.LocalToGlobal.HenselInertiaFacts

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal

variable {L : Type*} [Field L]

section loc

variable (A : Subring L) (P : Ideal A) [hP : P.IsPrime]

def localizationSubring : Subring L where
  carrier := localizationSet A P
  mul_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨b, t, ht, hy⟩
    refine ⟨a * b, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    simp only [Subring.coe_mul]
    rw [← hx, ← hy]; ring
  one_mem' := ⟨1, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨b, t, ht, hy⟩
    refine ⟨a * t + b * s, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    simp only [Subring.coe_mul, Subring.coe_add]
    rw [← hx, ← hy]; ring
  zero_mem' := ⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  neg_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    exact ⟨-a, s, hs, by simp only [Subring.coe_neg]; rw [← hx]; ring⟩

theorem mem_localizationSubring {x : L} : x ∈ localizationSubring A P ↔ ∃ a s : A, s ∉ P ∧ x * s = a := Iff.rfl

theorem mem_localizationSubring_of_mem {x : L} (hx : x ∈ A) : x ∈ localizationSubring A P :=
  ⟨⟨x, hx⟩, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem coe_ne_zero_of_not_mem_prime {s : A} (hs : s ∉ P) : (s : L) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext h
  rw [this]; exact P.zero_mem

theorem inv_mem_localizationSubring {s : A} (hs : s ∉ P) : (s : L)⁻¹ ∈ localizationSubring A P :=
  ⟨1, s, hs, by rw [inv_mul_cancel₀ (coe_ne_zero_of_not_mem_prime A P hs)]; simp⟩

theorem div_mem_localizationSubring {a s : A} (hs : s ∉ P) : (a : L) / s ∈ localizationSubring A P :=
  ⟨a, s, hs, by rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_prime A P hs)]⟩

end loc

section units

theorem zpow_mem_subring_iff_nonneg (V : Subring L) {π : L} (hπ : π ∈ V) (hπ0 : π ≠ 0) (hinv : π⁻¹ ∉ V) (k : ℤ) :
    π ^ k ∈ V ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    apply hinv
    have e : π⁻¹ = π ^ k * π ^ (-k - 1) := by
      rw [← zpow_add₀ hπ0, show k + (-k - 1) = -1 by ring, zpow_neg_one]
    rw [e]
    refine V.mul_mem h ?_
    have : (0 : ℤ) ≤ -k - 1 := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le this
    rw [hn, zpow_natCast]; exact V.pow_mem hπ n
  · intro h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, zpow_natCast]; exact V.pow_mem hπ n

theorem mul_zpow_neg_mem_subring_iff (V : Subring L) {π : L} (hπ : π ∈ V) (hπ0 : π ≠ 0) (hinv : π⁻¹ ∉ V)
    {x u : L} {k : ℤ} (hu : u ∈ V) (hu' : u⁻¹ ∈ V) (hu0 : u ≠ 0) (hx : x = π ^ k * u) (c : ℤ) :
    x * π ^ (-c) ∈ V ↔ c ≤ k := by
  rw [← sub_nonneg, ← zpow_mem_subring_iff_nonneg V hπ hπ0 hinv]
  have e : x * π ^ (-c) = π ^ (k - c) * u := by
    rw [hx, sub_eq_add_neg, zpow_add₀ hπ0]; ring
  rw [e]
  constructor
  · intro h
    have := V.mul_mem h hu'
    rwa [mul_assoc, mul_inv_cancel₀ hu0, mul_one] at this
  · intro h; exact V.mul_mem h hu

theorem zpow_exponent_unique (V : Subring L) {π : L} (hπ : π ∈ V) (hπ0 : π ≠ 0) (hinv : π⁻¹ ∉ V)
    {x u u' : L} {k l : ℤ} (hu : u ∈ V) (hu' : u⁻¹ ∈ V) (hu0 : u ≠ 0) (hv : u' ∈ V)
    (hv' : u'⁻¹ ∈ V) (hv0 : u' ≠ 0)
    (hx : x = π ^ k * u) (hy : x = π ^ l * u') : k = l := by
  have h1 := (mul_zpow_neg_mem_subring_iff V hπ hπ0 hinv hu hu' hu0 hx l).1
    (by rw [hy, mul_comm (π ^ l), mul_assoc, ← zpow_add₀ hπ0]; simpa using hv)
  have h2 := (mul_zpow_neg_mem_subring_iff V hπ hπ0 hinv hv hv' hv0 hy k).1
    (by rw [hx, mul_comm (π ^ k), mul_assoc, ← zpow_add₀ hπ0]; simpa using hu)
  omega

end units

section principal

variable (A : Subring L) (π : A) [hπ : (Ideal.span {π}).IsPrime]

theorem coe_uniformizer_ne_zero (hπ0 : π ≠ 0) : (π : L) ≠ 0 := fun h => hπ0 (Subtype.ext h)

theorem inv_uniformizer_not_mem_localizationSubring (hπ0 : π ≠ 0) : (π : L)⁻¹ ∉ localizationSubring A (Ideal.span {π}) := by
  rintro ⟨a, s, hs, h⟩
  apply hs
  have : (s : L) = π * a := by
    rw [← h]; field_simp [coe_uniformizer_ne_zero A π hπ0]
  have : s = π * a := Subtype.ext (by simpa using this)
  rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)

theorem uniformizer_mem_localizationSubring : (π : L) ∈ localizationSubring A (Ideal.span {π}) := mem_localizationSubring_of_mem _ _ π.2

theorem exists_pow_mul_not_mem_span [IsNoetherianRing A] {a : A} (ha : a ≠ 0) :
    ∃ (e : ℕ) (a' : A), a = π ^ e * a' ∧ a' ∉ Ideal.span {π} := by
  classical
  have hne : Ideal.span {π} ≠ ⊤ := hπ.ne_top
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {π}) hne
  have hex : ∃ i, a ∉ Ideal.span {π} ^ i := by
    by_contra h
    push Not at h
    have : a ∈ ⨅ i, Ideal.span {π} ^ i := by rw [Submodule.mem_iInf]; exact h
    rw [hK] at this
    exact ha ((Submodule.mem_bot _).1 this)
  let i0 := Nat.find hex
  have hi0 : a ∉ Ideal.span {π} ^ i0 := Nat.find_spec hex
  have hi0pos : i0 ≠ 0 := by
    intro h; apply hi0; rw [h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  have hprev : a ∈ Ideal.span {π} ^ (i0 - 1) := by
    by_contra h
    exact Nat.find_min hex (by omega : i0 - 1 < i0) h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprev
  obtain ⟨a', ha'⟩ := hprev
  refine ⟨i0 - 1, a', ha', fun h => hi0 ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [ha', hc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0pos)]

theorem exists_zpow_mul_unit_localizationSubring [IsNoetherianRing A] (hπ0 : π ≠ 0) {x : L} (hx : x ∈ fractionSet A)
    (hx0 : x ≠ 0) : ∃ (k : ℤ) (u : L), u ∈ localizationSubring A (Ideal.span {π}) ∧
      u⁻¹ ∈ localizationSubring A (Ideal.span {π}) ∧ u ≠ 0 ∧ x = (π : L) ^ k * u := by
  obtain ⟨a, b, hb, hab⟩ := hx
  have hb' : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  have ha : a ≠ 0 := by
    intro h; apply hx0
    have : x * b = 0 := by rw [hab, h]; rfl
    exact (mul_eq_zero.1 this).resolve_right hb'
  obtain ⟨e, a', hae, ha'⟩ := exists_pow_mul_not_mem_span A π ha
  obtain ⟨f, b', hbf, hb''⟩ := exists_pow_mul_not_mem_span A π hb
  have hp0 := coe_uniformizer_ne_zero A π hπ0
  have ha'0 : (a' : L) ≠ 0 := by
    intro h; apply ha'; rw [show a' = 0 from Subtype.ext h]; exact Ideal.zero_mem _
  have hb'0 : (b' : L) ≠ 0 := by
    intro h; apply hb''; rw [show b' = 0 from Subtype.ext h]; exact Ideal.zero_mem _
  refine ⟨(e : ℤ) - f, (a' : L) / b', div_mem_localizationSubring A _ hb'', ?_, ?_, ?_⟩
  · rw [inv_div]; exact div_mem_localizationSubring A _ ha'
  · exact div_ne_zero ha'0 hb'0
  · have hxe : x = (a : L) / b := by rw [← hab]; field_simp
    rw [hxe, hae, hbf]
    simp only [Subring.coe_mul, Subring.coe_pow]
    rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    field_simp

end principal

end Foliation.Curves.LocalToGlobal

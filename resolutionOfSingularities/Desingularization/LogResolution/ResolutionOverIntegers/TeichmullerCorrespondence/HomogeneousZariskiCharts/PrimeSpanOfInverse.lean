import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SpecAdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u
namespace PrimesInMixedLaurentExtension

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_of_forall_mem_spec {T : Subalgebra Λ K} {x : K} (hx : ∀ R ∈ spec T, x ∈ R) : x ∈ T := by
  let I : Ideal T :=
    { carrier := {t | (t : K) * x ∈ T}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : T) : K) * x ∈ T
        rw [Subalgebra.coe_add, add_mul]; exact T.add_mem ha hb
      zero_mem' := by show ((0 : T) : K) * x ∈ T; rw [Subalgebra.coe_zero, zero_mul]; exact T.zero_mem
      smul_mem' := fun c {a} ha => by
        show ((c * a : T) : K) * x ∈ T
        rw [Subalgebra.coe_mul, mul_assoc]; exact T.mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have h1 : (1 : T) ∈ I := by rw [hI]; exact Submodule.mem_top
    have : ((1 : T) : K) * x ∈ T := h1
    rwa [Subalgebra.coe_one, one_mul] at this
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    have hxm := hx _ ⟨m, hm.isPrime, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hm.isPrime).1 hxm
    have hb0 := coe_ne_zero_of_not_mem hb
    have hbI : b ∈ I := by
      show (b : K) * x ∈ T
      rw [hab, mul_div_cancel₀ _ hb0]; exact a.2
    exact absurd (hIm hbI) hb

theorem le_of_spec_subset {A D : Subalgebra Λ K} (h : spec D ⊆ spec A) : A ≤ D := fun a ha =>
  mem_of_forall_mem_spec fun R hR => by obtain ⟨p, _, rfl⟩ := h hR; exact le_localizationAt A p ha

variable {A : Subalgebra Λ K} {x : A}

theorem mem_localizationAt_of_mul_mem (hx : (Ideal.span {x} : Ideal A).IsPrime) (hx0 : (x : K) ≠ 0) {p : Ideal A} (hp : p.IsPrime) {w : K}
    (hw : w ∈ localizationAt A (Ideal.span {x})) (hxw : (x : K) * w ∈ localizationAt A p) : w ∈ localizationAt A p := by
  obtain ⟨u, s, hs, e1⟩ := (mem_localizationAt_iff hp).1 hxw
  obtain ⟨v, t, ht, e2⟩ := (mem_localizationAt_iff hx).1 hw
  have hs0 := coe_ne_zero_of_not_mem hs; have ht0 := coe_ne_zero_of_not_mem ht
  have hK : ((u * t : A) : K) = ((x * (v * s) : A) : K) := by
    push_cast
    rw [e2] at e1
    field_simp at e1
    linear_combination -e1
  have hut : u * t ∈ Ideal.span {x} := Ideal.mem_span_singleton'.2 ⟨v * s, by rw [Subtype.ext hK]; ring⟩
  rcases hx.mem_or_mem hut with hu | hu
  · obtain ⟨u', rfl⟩ := Ideal.mem_span_singleton'.1 hu
    refine (mem_localizationAt_iff hp).2 ⟨u', s, hs, ?_⟩
    push_cast at e1
    rw [eq_div_iff hs0]
    apply mul_left_cancel₀ hx0
    rw [← mul_assoc, e1, div_mul_cancel₀ _ hs0, mul_comm]
  · exact absurd hu ht

theorem prime_localizationAt_span (hx : (Ideal.span {x} : Ideal A).IsPrime) {a b c : K} (ha : a ∈ localizationAt A (Ideal.span {x}))
    (hb : b ∈ localizationAt A (Ideal.span {x})) (hc : c ∈ localizationAt A (Ideal.span {x})) (h : a * b = (x : K) * c) :
    (∃ a' ∈ localizationAt A (Ideal.span {x}), a = (x : K) * a') ∨ (∃ b' ∈ localizationAt A (Ideal.span {x}), b = (x : K) * b') := by
  obtain ⟨a1, s1, hs1, rfl⟩ := (mem_localizationAt_iff hx).1 ha
  obtain ⟨b1, s2, hs2, rfl⟩ := (mem_localizationAt_iff hx).1 hb
  obtain ⟨c1, s3, hs3, rfl⟩ := (mem_localizationAt_iff hx).1 hc
  have h1 := coe_ne_zero_of_not_mem hs1; have h2 := coe_ne_zero_of_not_mem hs2; have h3 := coe_ne_zero_of_not_mem hs3
  have hK : ((a1 * b1 * s3 : A) : K) = ((x * (c1 * s1 * s2) : A) : K) := by
    push_cast; field_simp at h; linear_combination h
  have hm : a1 * b1 * s3 ∈ Ideal.span {x} := Ideal.mem_span_singleton'.2 ⟨c1 * s1 * s2, by rw [Subtype.ext hK]; ring⟩
  rcases hx.mem_or_mem hm with hm | hm
  · rcases hx.mem_or_mem hm with hm | hm
    · obtain ⟨a2, rfl⟩ := Ideal.mem_span_singleton'.1 hm
      exact Or.inl ⟨a2 / s1, (mem_localizationAt_iff hx).2 ⟨a2, s1, hs1, rfl⟩, by push_cast; ring⟩
    · obtain ⟨b2, rfl⟩ := Ideal.mem_span_singleton'.1 hm
      exact Or.inr ⟨b2 / s2, (mem_localizationAt_iff hx).2 ⟨b2, s2, hs2, rfl⟩, by push_cast; ring⟩
  · exact absurd hm hs3

theorem mem_span_of_eq_mul_mem_localizationAt (hx : (Ideal.span {x} : Ideal A).IsPrime) {t : A} {o : K} (ho : o ∈ localizationAt A (Ideal.span {x}))
    (h : (t : K) = (x : K) * o) : t ∈ Ideal.span {x} := by
  obtain ⟨v, s, hs, rfl⟩ := (mem_localizationAt_iff hx).1 ho
  have h1 := coe_ne_zero_of_not_mem hs
  have hK : ((t * s : A) : K) = ((x * v : A) : K) := by
    push_cast; rw [h]; field_simp
  have hm : t * s ∈ Ideal.span {x} := Ideal.mem_span_singleton'.2 ⟨v, by rw [Subtype.ext hK]; ring⟩
  rcases hx.mem_or_mem hm with hm | hm
  · exact hm
  · exact absurd hm hs

variable {D : Subalgebra Λ K}

theorem span_ne_top_of_inv_not_mem (hD : spec D ⊆ spec A) (hxD : (x : K)⁻¹ ∉ D) :
    (Ideal.span {(⟨x, le_of_spec_subset hD x.2⟩ : D)} : Ideal D) ≠ ⊤ := by
  intro htop
  have h1 : (1 : D) ∈ (Ideal.span {(⟨x, le_of_spec_subset hD x.2⟩ : D)} : Ideal D) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
  have hK : (a : K) * x = 1 := by simpa using congrArg Subtype.val ha
  apply hxD
  rw [inv_eq_of_mul_eq_one_left hK]; exact a.2

theorem le_localizationAt_span_of_inv_not_mem (hx : (Ideal.span {x} : Ideal A).IsPrime) (hD : spec D ⊆ spec A) (hxD : (x : K)⁻¹ ∉ D) :
    D ≤ localizationAt A (Ideal.span {x}) := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (span_ne_top_of_inv_not_mem hD hxD)
  obtain ⟨p, hp, hR⟩ := hD ⟨m, hm.isPrime, rfl⟩
  have hxm : (⟨x, le_of_spec_subset hD x.2⟩ : D) ∈ m := hle (Ideal.subset_span rfl)
  have hxp : x ∈ p := by
    by_contra hxp
    have h1 := isUnitIn_localizationAt (A := A) hxp
    rw [← hR] at h1
    exact not_isUnitIn_of_mem hm.isPrime hxm h1
  have hsp : Ideal.span {x} ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hxp
  intro w hw
  have hw' : w ∈ localizationAt A p := hR ▸ le_localizationAt D m hw
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hw'
  exact (mem_localizationAt_iff hx).2 ⟨a, b, fun h => hb (hsp h), rfl⟩

theorem isPrime_span_of_inv_not_mem (hx : (Ideal.span {x} : Ideal A).IsPrime) (hx0 : (x : K) ≠ 0) (hD : spec D ⊆ spec A)
    (hxD : (x : K)⁻¹ ∉ D) : (Ideal.span {(⟨x, le_of_spec_subset hD x.2⟩ : D)} : Ideal D).IsPrime := by
  refine ⟨span_ne_top_of_inv_not_mem hD hxD, ?_⟩
  intro a b hab
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hab
  have hK : (a : K) * b = (x : K) * c := by
    have := congrArg Subtype.val hc; push_cast at this; rw [← this]; ring
  have hO := le_localizationAt_span_of_inv_not_mem hx hD hxD
  have key : ∀ (d : D) (a' : K), a' ∈ localizationAt A (Ideal.span {x}) → (d : K) = (x : K) * a' →
      d ∈ Ideal.span {(⟨x, le_of_spec_subset hD x.2⟩ : D)} := by
    intro d a' ha' hd
    have hmem : a' ∈ D := mem_of_forall_mem_spec fun R hR => by
      obtain ⟨p, hp, rfl⟩ := hD hR
      have hdR : (d : K) ∈ localizationAt A p := by obtain ⟨q, _, hq⟩ := hR; rw [hq]; exact le_localizationAt D q d.2
      exact mem_localizationAt_of_mul_mem hx hx0 hp ha' (hd ▸ hdR)
    exact Ideal.mem_span_singleton'.2 ⟨⟨a', hmem⟩, Subtype.ext (by push_cast; rw [hd]; ring)⟩
  rcases prime_localizationAt_span hx (hO a.2) (hO b.2) (hO c.2) hK with ⟨a', ha', he⟩ | ⟨b', hb', he⟩
  · exact Or.inl (key a a' ha' he)
  · exact Or.inr (key b b' hb' he)

end PrimesInMixedLaurentExtension
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

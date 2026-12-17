import Foliation.AllRanks.Local.GradedData.RationalChartStatements

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal

section Loc

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {R : Subalgebra k E} {Pm : Set E}
  [IsLocalRing R] (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm)
include hPm

theorem isUnit_iff_not_mem_Pm (r : R) : IsUnit r ↔ (r : E) ∉ Pm := by
  rw [← hPm r, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem zero_mem_Pm : (0 : E) ∈ Pm := (hPm 0).1 (maximalIdeal R).zero_mem

theorem one_not_mem_Pm : (1 : E) ∉ Pm := (isUnit_iff_not_mem_Pm hPm 1).1 isUnit_one

theorem ne_zero_of_not_mem_Pm {x : E} (hx : x ∉ Pm) : x ≠ 0 := fun e => hx (by rw [e]; exact zero_mem_Pm hPm)

theorem inv_mem_of_not_mem_Pm {x : E} (hx : x ∈ R) (hxP : x ∉ Pm) : x⁻¹ ∈ R := by
  obtain ⟨u, hu⟩ := (isUnit_iff_not_mem_Pm hPm ⟨x, hx⟩).2 hxP
  have h := u.mul_inv
  rw [hu] at h
  have h1 : x * ((u⁻¹ : Rˣ) : R) = 1 := congrArg Subtype.val h
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Rˣ) : R).2

theorem mul_mem_Pm {x y : E} (hx : x ∈ R) (hy : y ∈ R) (hxP : x ∈ Pm) : x * y ∈ Pm :=
  (hPm ⟨x * y, R.mul_mem hx hy⟩).1 ((maximalIdeal R).mul_mem_right ⟨y, hy⟩ ((hPm ⟨x, hx⟩).2 hxP))

theorem sub_mem_Pm {x y : E} (hx : x ∈ R) (hy : y ∈ R) (hxP : x ∈ Pm) (hyP : y ∈ Pm) : x - y ∈ Pm :=
  (hPm ⟨x - y, R.sub_mem hx hy⟩).1 ((maximalIdeal R).sub_mem ((hPm ⟨x, hx⟩).2 hxP) ((hPm ⟨y, hy⟩).2 hyP))

theorem mul_not_mem_Pm {x y : E} (hx : x ∈ R) (hy : y ∈ R) (hxP : x ∉ Pm) (hyP : y ∉ Pm) : x * y ∉ Pm :=
  (isUnit_iff_not_mem_Pm hPm ⟨x * y, R.mul_mem hx hy⟩).1
    (((isUnit_iff_not_mem_Pm hPm ⟨x, hx⟩).2 hxP).mul ((isUnit_iff_not_mem_Pm hPm ⟨y, hy⟩).2 hyP))

theorem sum_mul_mem_Pm {N : ℕ} {w z : Fin N → E} (hw : ∀ j, w j ∈ R) (hz : ∀ j, z j ∈ R) (hzP : ∀ j, z j ∈ Pm) :
    ∑ j, w j * z j ∈ Pm := by
  have h : (∑ j, (⟨w j, hw j⟩ : R) * ⟨z j, hz j⟩ : R) ∈ maximalIdeal R :=
    Ideal.sum_mem _ fun j _ => (maximalIdeal R).mul_mem_left _ ((hPm _).2 (hzP j))
  have := (hPm _).1 h
  simpa using this

theorem subalgebra_isUnit_iff_not_mem_Pm {T : Subalgebra k E} (hTR : T ≤ R) (hinv : ∀ x ∈ T, x ∉ Pm → x⁻¹ ∈ T) (x : T) :
    IsUnit x ↔ (x : E) ∉ Pm := by
  constructor
  · intro hx
    exact (isUnit_iff_not_mem_Pm hPm (Subalgebra.inclusion hTR x)).1 (hx.map (Subalgebra.inclusion hTR))
  · intro hx
    have h0 : (x : E) ≠ 0 := ne_zero_of_not_mem_Pm hPm hx
    exact isUnit_iff_exists_inv.2 ⟨⟨(x : E)⁻¹, hinv _ x.2 hx⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem subalgebra_isLocalRing {T : Subalgebra k E} (hTR : T ≤ R) (hinv : ∀ x ∈ T, x ∉ Pm → x⁻¹ ∈ T) :
    IsLocalRing T := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, subalgebra_isUnit_iff_not_mem_Pm hPm hTR hinv, not_not] at *
  exact (hPm ⟨_, hTR (a + b).2⟩).1 ((maximalIdeal R).add_mem ((hPm ⟨_, hTR a.2⟩).2 ha) ((hPm ⟨_, hTR b.2⟩).2 hb))

theorem subalgebra_mem_maximalIdeal_iff {T : Subalgebra k E} (hTR : T ≤ R) (hinv : ∀ x ∈ T, x ∉ Pm → x⁻¹ ∈ T) [IsLocalRing T]
    (x : T) : x ∈ maximalIdeal T ↔ (x : E) ∈ Pm := by
  rw [mem_maximalIdeal, mem_nonunits_iff, subalgebra_isUnit_iff_not_mem_Pm hPm hTR hinv, not_not]

theorem subalgebra_inclusion_isLocalHom {T T' : Subalgebra k E} (hTT : T ≤ T') (hTR : T ≤ R) (hinv : ∀ x ∈ T, x ∉ Pm → x⁻¹ ∈ T)
    (hT'R : T' ≤ R) (hinv' : ∀ x ∈ T', x ∉ Pm → x⁻¹ ∈ T') :
    IsLocalHom (Subalgebra.inclusion hTT : T →+* T') :=
  ⟨fun x hx => (subalgebra_isUnit_iff_not_mem_Pm hPm hTR hinv x).2 ((subalgebra_isUnit_iff_not_mem_Pm hPm hT'R hinv' _).1 hx)⟩

theorem exists_div_of_mem_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) {x : E} (hx : x ∈ localizationAt S Pm) :
    ∃ a ∈ S, ∃ b ∈ S, b ∉ Pm ∧ x = a / b := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact h
  | algebraMap r =>
    exact ⟨algebraMap k E r, S.algebraMap_mem r, 1, S.one_mem, one_not_mem_Pm hPm, by rw [div_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    refine ⟨a1 * b2 + b1 * a2, S.add_mem (S.mul_mem ha1 hb2) (S.mul_mem hb1 ha2), b1 * b2, S.mul_mem hb1 hb2,
      mul_not_mem_Pm hPm (hSR hb1) (hSR hb2) h1 h2, ?_⟩
    exact div_add_div _ _ (ne_zero_of_not_mem_Pm hPm h1) (ne_zero_of_not_mem_Pm hPm h2)
  | mul x y _ _ hx hy =>
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    exact ⟨a1 * a2, S.mul_mem ha1 ha2, b1 * b2, S.mul_mem hb1 hb2, mul_not_mem_Pm hPm (hSR hb1) (hSR hb2) h1 h2,
      div_mul_div_comm _ _ _ _⟩

omit hPm in
theorem div_mem_localizationAt {S : Subalgebra k E} {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hbP : b ∉ Pm) :
    a / b ∈ localizationAt S Pm := Algebra.subset_adjoin ⟨a, ha, b, hb, hbP, rfl⟩

theorem le_localizationAt (S : Subalgebra k E) : S ≤ localizationAt S Pm := fun a ha => by
  have := div_mem_localizationAt (Pm := Pm) ha S.one_mem (one_not_mem_Pm hPm)
  rwa [div_one] at this

omit hPm in
theorem localizationAt_monotone {S S' : Subalgebra k E} (h : S ≤ S') : localizationAt S Pm ≤ localizationAt S' Pm := by
  apply Algebra.adjoin_mono
  rintro _ ⟨a, ha, b, hb, hbP, rfl⟩
  exact ⟨a, h ha, b, h hb, hbP, rfl⟩

theorem localizationAt_le_of_le {S : Subalgebra k E} (hSR : S ≤ R) : localizationAt S Pm ≤ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbP, rfl⟩ := exists_div_of_mem_localizationAt hPm hSR hx
  rw [div_eq_mul_inv]
  exact R.mul_mem (hSR ha) (inv_mem_of_not_mem_Pm hPm (hSR hb) hbP)

theorem inv_mem_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) {x : E} (hx : x ∈ localizationAt S Pm) (hxP : x ∉ Pm) :
    x⁻¹ ∈ localizationAt S Pm := by
  obtain ⟨a, ha, b, hb, hbP, rfl⟩ := exists_div_of_mem_localizationAt hPm hSR hx
  have haP : a ∉ Pm := by
    intro haP
    apply hxP
    rw [div_eq_mul_inv]
    exact mul_mem_Pm hPm (hSR ha) (inv_mem_of_not_mem_Pm hPm (hSR hb) hbP) haP
  rw [inv_div]
  exact div_mem_localizationAt hb ha haP

theorem isLocalRing_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) : IsLocalRing (localizationAt S Pm) :=
  subalgebra_isLocalRing hPm (localizationAt_le_of_le hPm hSR) (fun _ hx hxP => inv_mem_localizationAt hPm hSR hx hxP)

theorem mem_maximalIdeal_localizationAt_iff {S : Subalgebra k E} (hSR : S ≤ R) [IsLocalRing (localizationAt S Pm)] (x : localizationAt S Pm) :
    x ∈ maximalIdeal (localizationAt S Pm) ↔ (x : E) ∈ Pm :=
  subalgebra_mem_maximalIdeal_iff hPm (localizationAt_le_of_le hPm hSR) (fun _ hx hxP => inv_mem_localizationAt hPm hSR hx hxP) x

omit [IsLocalRing R] hPm in

def primeUnder [IsLocalRing R] {S : Subalgebra k E} (hSR : S ≤ R) : Ideal S :=
  (maximalIdeal R).comap (Subalgebra.inclusion hSR)

omit hPm in
instance primeUnder_isPrime {S : Subalgebra k E} (hSR : S ≤ R) : (primeUnder hSR).IsPrime :=
  Ideal.IsPrime.comap _

theorem mem_primeUnder {S : Subalgebra k E} (hSR : S ≤ R) (b : S) : b ∈ primeUnder hSR ↔ (b : E) ∈ Pm :=
  hPm (Subalgebra.inclusion hSR b)

theorem isLocalization_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) :
    letI := (Subalgebra.inclusion (le_localizationAt hPm S)).toRingHom.toAlgebra
    IsLocalization.AtPrime (localizationAt S Pm) (primeUnder hSR) := by
  letI := (Subalgebra.inclusion (le_localizationAt hPm S)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : (b : E) ∉ Pm := fun h => hb ((mem_primeUnder hPm hSR b).2 h)
    have hinv : (b : E)⁻¹ ∈ localizationAt S Pm := by
      have := div_mem_localizationAt (Pm := Pm) S.one_mem b.2 hb'
      rwa [one_div] at this
    have h1 : (algebraMap S (localizationAt S Pm) b) * ⟨(b : E)⁻¹, hinv⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ (ne_zero_of_not_mem_Pm hPm hb'))
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, b, hb, hbP, rfl⟩ := exists_div_of_mem_localizationAt hPm hSR hz
    have hbq : (⟨b, hb⟩ : S) ∉ primeUnder hSR := fun h => hbP ((mem_primeUnder hPm hSR _).1 h)
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbq⟩), Subtype.ext ?_⟩
    show a / b * b = a
    exact div_mul_cancel₀ _ (ne_zero_of_not_mem_Pm hPm hbP)
  · intro x y h
    refine ⟨1, ?_⟩
    have : x = y := Subalgebra.inclusion_injective _ h
    rw [this]

theorem isIntegrallyClosed_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) [IsIntegrallyClosed S] :
    IsIntegrallyClosed (localizationAt S Pm) := by
  letI := (Subalgebra.inclusion (le_localizationAt hPm S)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt hPm hSR
  refine isIntegrallyClosed_of_isLocalization (localizationAt S Pm) (primeUnder hSR).primeCompl ?_
  intro b hb
  exact mem_nonZeroDivisors_of_ne_zero (fun h => hb (h ▸ (primeUnder hSR).zero_mem))

theorem isNoetherianRing_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) [IsNoetherianRing S] :
    IsNoetherianRing (localizationAt S Pm) := by
  letI := (Subalgebra.inclusion (le_localizationAt hPm S)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt hPm hSR
  exact IsLocalization.isNoetherianRing (primeUnder hSR).primeCompl (localizationAt S Pm) inferInstance

theorem isRegularLocalRing_localizationAt {S : Subalgebra k E} (hSR : S ≤ R) [IsRegularRing S] :
    IsRegularLocalRing (localizationAt S Pm) := by
  letI := (Subalgebra.inclusion (le_localizationAt hPm S)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt hPm hSR
  haveI := primeUnder_isPrime hSR
  have hR : IsRegularLocalRing (Localization.AtPrime (primeUnder hSR)) :=
    IsRegularRing.isRegularLocalRing_localization (primeUnder hSR)
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (primeUnder hSR).primeCompl (Localization.AtPrime (primeUnder hSR)) (localizationAt S Pm)).toRingEquiv

end Loc

section Dec

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_adjoin_eq_add_sum_mul {F : IntermediateField k E} {N : ℕ} (z : Fin N → E) {a : E}
    (ha : a ∈ Algebra.adjoin F (Set.range z)) :
    ∃ c ∈ F, ∃ w : Fin N → E, (∀ j, w j ∈ Algebra.adjoin F (Set.range z)) ∧ a = c + ∑ j, w j * z j := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨0, F.zero_mem, Pi.single i 1, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp only [Pi.single_eq_same]; exact Subalgebra.one_mem _
      · rw [Pi.single_eq_of_ne h]; exact Subalgebra.zero_mem _
    · simp [Pi.single_apply]
  | algebraMap r => exact ⟨algebraMap F E r, r.2, 0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, w1, hw1, rfl⟩ := hx
    obtain ⟨c2, hc2, w2, hw2, rfl⟩ := hy
    refine ⟨c1 + c2, F.add_mem hc1 hc2, w1 + w2, fun j => Subalgebra.add_mem _ (hw1 j) (hw2 j), ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | mul x y _ hy' hx hy =>
    obtain ⟨c1, hc1, w1, hw1, rfl⟩ := hx
    obtain ⟨c2, hc2, w2, hw2, hy0⟩ := hy
    have hc1A : c1 ∈ Algebra.adjoin F (Set.range z) := Subalgebra.algebraMap_mem _ (⟨c1, hc1⟩ : F)
    refine ⟨c1 * c2, F.mul_mem hc1 hc2, fun j => c1 * w2 j + w1 j * y,
      fun j => Subalgebra.add_mem _ (Subalgebra.mul_mem _ hc1A (hw2 j)) (Subalgebra.mul_mem _ (hw1 j) hy'), ?_⟩
    have e : ∑ j, (c1 * w2 j + w1 j * y) * z j = c1 * ∑ j, w2 j * z j + (∑ j, w1 j * z j) * y := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hy0]
    ring

variable {R : Subalgebra k E} {Pm : Set E} [IsLocalRing R] (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm)
include hPm

theorem eq_sum_of_mem_Pm {F : IntermediateField k E} (hFR : ∀ c ∈ F, c ∈ R) {N : ℕ} {z : Fin N → E}
    (hAR : ∀ x ∈ Algebra.adjoin F (Set.range z), x ∈ R) (hzP : ∀ j, z j ∈ Pm) {a : E}
    (ha : a ∈ Algebra.adjoin F (Set.range z)) (haP : a ∈ Pm) :
    ∃ w : Fin N → E, (∀ j, w j ∈ Algebra.adjoin F (Set.range z)) ∧ a = ∑ j, w j * z j := by
  obtain ⟨c, hc, w, hw, rfl⟩ := mem_adjoin_eq_add_sum_mul z ha
  have hzR : ∀ j, z j ∈ R := fun j => hAR _ (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hsR : ∑ j, w j * z j ∈ R := R.sum_mem fun j _ => R.mul_mem (hAR _ (hw j)) (hzR j)
  have hsP := sum_mul_mem_Pm hPm (fun j => hAR _ (hw j)) hzR hzP
  have hcP : c ∈ Pm := by
    have := sub_mem_Pm hPm (hAR _ ha) hsR haP hsP
    rwa [add_sub_cancel_right] at this
  have hc0 : c = 0 := by
    by_contra h0
    have hinv : c⁻¹ ∈ R := hFR _ (F.inv_mem hc)
    have hu : IsUnit (⟨c, hFR c hc⟩ : R) :=
      isUnit_iff_exists_inv.2 ⟨⟨c⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    exact (isUnit_iff_not_mem_Pm hPm _).1 hu hcP
  exact ⟨w, hw, by rw [hc0, zero_add]⟩

theorem mem_span_of_decomposition {A : Subalgebra k E} (hAR : A ≤ R) {N : ℕ} {z : Fin N → E} (hzA : ∀ j, z j ∈ A)
    (hdec : ∀ a ∈ A, a ∈ Pm → ∃ w : Fin N → E, (∀ j, w j ∈ A) ∧ a = ∑ j, w j * z j)
    (x : localizationAt A Pm) (hx : (x : E) ∈ Pm) :
    x ∈ Ideal.span {y : localizationAt A Pm | ∃ j, (y : E) = z j} := by
  obtain ⟨a, ha, b, hb, hbP, hab⟩ := exists_div_of_mem_localizationAt hPm hAR x.2
  have hb0 := ne_zero_of_not_mem_Pm hPm hbP
  have hxb : (x : E) * b = a := by rw [hab, div_mul_cancel₀ _ hb0]
  have haP : a ∈ Pm := by
    rw [← hxb]; exact mul_mem_Pm hPm (localizationAt_le_of_le hPm hAR x.2) (hAR hb) hx
  obtain ⟨w, hw, hsum⟩ := hdec a ha haP
  have hwL : ∀ j, w j / b ∈ localizationAt A Pm := fun j => div_mem_localizationAt (hw j) hb hbP
  have hzL : ∀ j, z j ∈ localizationAt A Pm := fun j => le_localizationAt hPm A (hzA j)
  have hx' : x = ∑ j, (⟨w j / b, hwL j⟩ : localizationAt A Pm) * ⟨z j, hzL j⟩ := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    rw [hab, hsum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hx']
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

end Dec

end Foliation.AllRanks.Local.GradedData

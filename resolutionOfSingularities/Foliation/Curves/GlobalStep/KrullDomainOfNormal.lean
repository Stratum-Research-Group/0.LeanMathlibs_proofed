import Foliation.Curves.LocalToGlobal.HenselInertiaFacts
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

open IsLocalRing

namespace Foliation.Curves.GlobalStep

variable {L : Type*} [Field L] (A : Subring L)

theorem mem_of_isIntegral_fractionSet [IsIntegrallyClosed A] {y : L} (hy : y ∈ LocalToGlobal.fractionSet A)
    (hint : IsIntegral A y) : y ∈ A := by
  obtain ⟨a, b, hb, hyb⟩ := hy
  have hinj : Function.Injective (Algebra.ofId A L) := by
    intro u v h; exact Subtype.ext h
  let f := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hbn : b ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hb
  have hbL : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  have hf : f (IsLocalization.mk' (FractionRing A) a ⟨b, hbn⟩) = y := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
    change (a : L) / (b : L) = y
    rw [← hyb, mul_div_assoc, div_self hbL, mul_one]
  rw [← hf] at hint
  have hz := (isIntegral_algHom_iff f f.toRingHom.injective).mp hint
  obtain ⟨a0, ha0⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  have : y = (a0 : L) := by
    rw [← hf, ← ha0, AlgHom.commutes]; rfl
  rw [this]; exact a0.2

variable [IsNoetherianRing A] [IsIntegrallyClosed A]

theorem exists_principal_after_localization_of_colon (P : Ideal A) [hP : P.IsPrime] (b c : A) (hb : b ≠ 0)
    (hPc : ∀ s : A, s ∈ P ↔ s * c ∈ Ideal.span {b}) :
    ∃ p0 ∈ P, ∃ u : A, u ∉ P ∧ ∀ p ∈ P, ∃ a' : A, p * u = a' * p0 := by
  have hbL : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  set y : L := (c : L) / (b : L) with hy

  have hpy : ∀ p ∈ P, ∃ w : A, (p : L) * y = w := by
    intro p hp
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp ((hPc p).mp hp)
    refine ⟨w, ?_⟩
    have : ((w : L) * b) = (p : L) * c := by exact_mod_cast hw
    rw [hy, ← mul_div_assoc, ← this, mul_div_assoc, div_self hbL, mul_one]
  by_contra hcon
  push Not at hcon

  have hstab : ∀ p ∈ P, ∃ q ∈ P, (p : L) * y = q := by
    intro p hp
    obtain ⟨w, hw⟩ := hpy p hp
    by_cases hwP : w ∈ P
    · exact ⟨w, hwP, hw⟩
    obtain ⟨p', hp', hne⟩ := hcon p hp w hwP
    obtain ⟨w', hw'⟩ := hpy p' hp'
    refine absurd ?_ (hne w')
    apply Subtype.ext
    push_cast
    rw [← hw, ← hw']; ring

  let N : Submodule A L := Submodule.map (Algebra.linearMap A L) P
  have hbP : b ∈ P := (hPc b).mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b))
  have hN : N ≠ ⊥ := by
    intro h
    have : (b : L) ∈ N := Submodule.mem_map_of_mem hbP
    rw [h, Submodule.mem_bot] at this
    exact hbL this
  have hFG : N.FG := (IsNoetherian.noetherian P).map _
  have hint : IsIntegral A y := by
    refine isIntegral_of_smul_mem_submodule N hN hFG y ?_
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hn
    obtain ⟨q, hq, hpq⟩ := hstab p hp
    change y * (p : L) ∈ N
    rw [mul_comm, hpq]
    exact Submodule.mem_map_of_mem hq
  have hyA : y ∈ A := mem_of_isIntegral_fractionSet A ⟨c, b, hb, by rw [hy, div_mul_cancel₀ _ hbL]⟩ hint
  have h1 : (1 : A) ∈ P := by
    rw [hPc, one_mul]
    refine Ideal.mem_span_singleton'.mpr ⟨⟨y, hyA⟩, Subtype.ext ?_⟩
    change y * b = c
    rw [hy, div_mul_cancel₀ _ hbL]
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)

omit [IsNoetherianRing A] [IsIntegrallyClosed A] in
theorem smul_mk_eq_zero_iff (I : Ideal A) (s c : A) :
    s • (Ideal.Quotient.mk I c) = 0 ↔ s * c ∈ I := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

theorem height_eq_one_of_colon (P : Ideal A) [hP : P.IsPrime] (b c : A) (hb : b ≠ 0)
    (hPc : ∀ s : A, s ∈ P ↔ s * c ∈ Ideal.span {b}) : P.height = 1 := by
  obtain ⟨p0, hp0, u, hu, hpu⟩ := exists_principal_after_localization_of_colon A P b c hb hPc
  have hmin : P ∈ (Ideal.span {p0}).minimalPrimes := by
    refine ⟨⟨hP, (Ideal.span_singleton_le_iff_mem P).mpr hp0⟩, ?_⟩
    rintro Q ⟨hQ, hQ0⟩ hQP p hp
    obtain ⟨a', ha'⟩ := hpu p hp
    have : p * u ∈ Q := by
      rw [ha']; exact Ideal.mul_mem_left _ _ ((Ideal.span_singleton_le_iff_mem Q).mp hQ0)
    rcases hQ.mem_or_mem this with h | h
    · exact h
    · exact absurd (hQP h) hu
  have hle := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {p0}) P hmin
  have hbP : b ∈ P := (hPc b).mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b))
  have hne : P.height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro h; rw [h] at hbP; exact hb ((Submodule.mem_bot _).mp hbP)
  rcases lt_or_eq_of_le hle with h | h
  · exact absurd (Order.lt_one_iff.mp h) hne
  · exact h

theorem exists_colon_of_height_eq_one (P : Ideal A) [hP : P.IsPrime] (hht : P.height = 1) (b : A) (hbP : b ∈ P)
    (hb : b ≠ 0) : ∃ c : A, ∀ s : A, s ∈ P ↔ s * c ∈ Ideal.span {b} := by
  have hmin : P ∈ (Module.annihilator A (A ⧸ Ideal.span {b})).minimalPrimes := by
    rw [Ideal.annihilator_quotient]
    refine ⟨⟨hP, (Ideal.span_singleton_le_iff_mem P).mpr hbP⟩, ?_⟩
    rintro Q ⟨hQ, hQ0⟩ hQP
    by_contra hPQ
    have hlt : Q < P := lt_of_le_of_ne hQP (fun h => hPQ (h ▸ le_refl Q))
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [hht] at h1
    have h0 : Q.height = 0 := by
      have hQt : Q.height ≠ ⊤ := ne_top_of_le_ne_top (by rw [hht]; simp) (Ideal.height_mono hQP)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hQt
      rw [← hn] at h1 ⊢
      have : n + 1 ≤ 1 := by exact_mod_cast h1
      have : n = 0 := by omega
      simp [this]
    rw [Ideal.height_eq_zero_iff_eq_bot] at h0
    have : b ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mp hQ0
    rw [h0] at this
    exact hb ((Submodule.mem_bot _).mp this)
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A
    (A ⧸ Ideal.span {b}) hmin
  obtain ⟨-, x, hx⟩ := (isAssociatedPrime_iff).mp hass
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨c, fun s => ?_⟩
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk_eq_zero_iff]

theorem mem_of_mem_localizationSet_height_one (x : L) (hx : x ∈ LocalToGlobal.fractionSet A)
    (hP : ∀ P : Ideal A, P.IsPrime → P.height = 1 → x ∈ LocalToGlobal.localizationSet A P) : x ∈ A := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  have hbL : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  by_contra hxA
  have hne : (Ideal.Quotient.mk (Ideal.span {b}) a) ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h
    apply hxA
    have : x = (w : L) := by
      have h2 : (w : L) * b = a := by exact_mod_cast hw
      rw [← h2] at hxb
      exact mul_right_cancel₀ hbL hxb
    rw [this]; exact w.2
  obtain ⟨P, hPass, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hne
  obtain ⟨hPp, x', hPeq⟩ := (isAssociatedPrime_iff).mp hPass
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x'
  have hPc : ∀ s : A, s ∈ P ↔ s * c ∈ Ideal.span {b} := by
    intro s
    rw [hPeq, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk_eq_zero_iff]
  have hht := height_eq_one_of_colon A P b c hb hPc
  obtain ⟨a2, s, hs, hxs⟩ := hP P hPp hht
  apply hs
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk_eq_zero_iff]
  refine Ideal.mem_span_singleton'.mpr ⟨a2, Subtype.ext ?_⟩
  push_cast
  rw [← hxs, ← hxb]; ring

theorem exists_uniformizer_height_one (P : Ideal A) [hPp : P.IsPrime] (hht : P.height = 1) :
    ∃ t : A, t ∈ P ∧ t ≠ 0 ∧ ∀ x ∈ LocalToGlobal.fractionSet A, x ≠ 0 → ∃ k : ℤ,
      x * (t : L) ^ (-k) ∈ LocalToGlobal.localizationSet A P ∧ (x * (t : L) ^ (-k))⁻¹ ∈ LocalToGlobal.localizationSet A P := by
  have hPne : P ≠ ⊥ := by
    intro h; rw [← Ideal.height_eq_zero_iff_eq_bot, hht] at h; simp at h
  obtain ⟨b, hbP, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
  obtain ⟨c, hPc⟩ := exists_colon_of_height_eq_one A P hht b hbP hb
  obtain ⟨p0, hp0, u, hu, hpu⟩ := exists_principal_after_localization_of_colon A P b c hb hPc
  have hu0 : u ≠ 0 := fun h => hu (h ▸ P.zero_mem)
  have hp00 : p0 ≠ 0 := by
    intro h
    obtain ⟨a', ha'⟩ := hpu b hbP
    rw [h, mul_zero] at ha'
    rcases mul_eq_zero.mp ha' with h1 | h1
    · exact hb h1
    · exact hu0 h1
  let D := Localization.AtPrime P
  have hcompl : P.primeCompl ≤ nonZeroDivisors A := by
    intro s hs; exact mem_nonZeroDivisors_of_ne_zero (fun h => hs (h ▸ P.zero_mem))
  have hinjD : Function.Injective (algebraMap A D) := IsLocalization.injective D hcompl
  have hmax : maximalIdeal D = Ideal.span {algebraMap A D p0} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      obtain ⟨a', ha'⟩ := hpu p hp
      have huD : IsUnit (algebraMap A D u) := IsLocalization.map_units D (⟨u, hu⟩ : P.primeCompl)
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨algebraMap A D a' * ↑huD.unit⁻¹, ?_⟩
      have h2 : algebraMap A D p * algebraMap A D u = algebraMap A D a' * algebraMap A D p0 := by
        rw [← map_mul, ← map_mul, ha']
      calc algebraMap A D a' * ↑huD.unit⁻¹ * algebraMap A D p0
          = algebraMap A D a' * algebraMap A D p0 * ↑huD.unit⁻¹ := by ring
        _ = algebraMap A D p * (algebraMap A D u * ↑huD.unit⁻¹) := by rw [← h2]; ring
        _ = algebraMap A D p := by
          rw [huD.mul_val_inv, mul_one]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hp0
  have hp0D : algebraMap A D p0 ≠ 0 := fun h => hp00 (hinjD (by rw [h, map_zero]))
  have hnf : ¬ IsField D := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]; exact hp0D
  have hdvr : IsDiscreteValuationRing D :=
    ((IsDiscreteValuationRing.TFAE D hnf).out 1 5).mpr (show (maximalIdeal D).IsPrincipal from ⟨⟨_, hmax⟩⟩)
  have hirr : Irreducible (algebraMap A D p0) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax

  have hunit : ∀ s : P.primeCompl, IsUnit (algebraMap A L s) := by
    intro s
    refine IsUnit.mk0 _ ?_
    intro h
    exact s.2 ((show (s : A) = 0 from Subtype.ext h) ▸ P.zero_mem)
  let φ : D →+* L := IsLocalization.lift hunit
  have hφ : ∀ a : A, φ (algebraMap A D a) = a := fun a => IsLocalization.lift_eq hunit a
  have hmem : ∀ d : D, φ d ∈ LocalToGlobal.localizationSet A P := by
    intro d
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl d
    refine ⟨a, s, s.2, ?_⟩
    have := (IsLocalization.lift_mk'_spec hunit a (φ (IsLocalization.mk' D a s)) s).mp rfl
    change (a : L) = (s : L) * _ at this
    rw [this, mul_comm]
  have hinv : ∀ w : Dˣ, φ ↑w⁻¹ = (φ ↑w)⁻¹ := by
    intro w
    refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨p0, hp0, hp00, ?_⟩
  rintro x ⟨a, b', hb', hxb⟩ hx0
  have hb'L : (b' : L) ≠ 0 := fun h => hb' (Subtype.ext h)
  have ha : a ≠ 0 := by
    intro h; apply hx0
    have : x * b' = 0 := by rw [hxb, h]; rfl
    exact (mul_eq_zero.mp this).resolve_right hb'L
  obtain ⟨m, u1, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := algebraMap A D a)
    (fun h => ha (hinjD (by rw [h, map_zero]))) hirr
  obtain ⟨n, u2, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := algebraMap A D b')
    (fun h => hb' (hinjD (by rw [h, map_zero]))) hirr
  have hφa : (a : L) = φ u1 * (p0 : L) ^ m := by rw [← hφ, hm, map_mul, map_pow, hφ]
  have hφb : (b' : L) = φ u2 * (p0 : L) ^ n := by rw [← hφ, hn, map_mul, map_pow, hφ]
  have ht : (p0 : L) ≠ 0 := fun h => hp00 (Subtype.ext h)
  have hu2 : φ u2 ≠ 0 := by
    intro h; rw [h, zero_mul] at hφb; exact hb'L hφb
  have hxe : x * (p0 : L) ^ (-((m : ℤ) - n)) = φ ↑(u1 * u2⁻¹) := by
    rw [Units.val_mul, map_mul, hinv, neg_sub, zpow_sub₀ ht, zpow_natCast, zpow_natCast]
    have hxv : x = a / b' := by rw [← hxb, mul_div_assoc, div_self hb'L, mul_one]
    rw [hxv, hφa, hφb]
    field_simp
  refine ⟨(m : ℤ) - n, ?_, ?_⟩
  · rw [hxe]; exact hmem _
  · rw [hxe, ← hinv]; exact hmem _

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep

theorem krullHeightOneDVRIntersection : LocalToGlobal.KrullHeightOneDVRIntersection := by
  intro L _ A _ _
  exact ⟨fun P hP hht => @exists_uniformizer_height_one L _ A _ _ P hP hht,
    fun x hx h => mem_of_mem_localizationSet_height_one A x hx h⟩

end Foliation.Curves.GlobalStep

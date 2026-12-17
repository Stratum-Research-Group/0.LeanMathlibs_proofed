import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CenterAndTransferConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
namespace NormalizationLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt_of_not_mem y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_normalization_of_isIntegral (B : Subalgebra k K) (x : K) (hx : IsIntegral (normalization B) x) :
    x ∈ normalization B :=
  Algebra.subset_adjoin (RadiusTorsor.isIntegral_of_isIntegral_normalization hx)

theorem normalization_le_of_integral_mem {C R : Subalgebra k K} (hCR : C ≤ R) (hR : ∀ x : K, IsIntegral R x → x ∈ R) :
    normalization C ≤ R := by
  apply Algebra.adjoin_le
  rintro x ⟨p, hm, hp⟩
  apply hR
  refine ⟨p.map (Subalgebra.inclusion hCR).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

end NormalizationLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
namespace NonUnitsContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters.NormalizationLocalization
open scoped Pointwise

universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_normalization_of_mem {A : Subalgebra k K} {x : K} (hx : x ∈ A) : x ∈ normalization A :=
  Algebra.subset_adjoin (by
    have := isIntegral_algebraMap (R := A) (A := K) (x := (⟨x, hx⟩ : A))
    exact this)

theorem mem_nonUnitsIn_localizationAt_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K} :
    x ∈ nonUnitsIn (localizationAt A q) ↔ ∃ a b : A, b ∉ q ∧ a ∈ q ∧ x = a / b := by
  constructor
  · rintro ⟨hx, hnu⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hx
    refine ⟨a, b, hb, ?_, rfl⟩
    by_contra ha
    apply hnu
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
    rw [inv_div]
    exact (mem_localizationAt_iff hq).2 ⟨b, a, ha, rfl⟩
  · rintro ⟨a, b, hb, ha, rfl⟩
    refine ⟨(mem_localizationAt_iff hq).2 ⟨a, b, hb, rfl⟩, ?_⟩
    rintro ⟨_, hne, hinv⟩
    obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_iff hq).1 hinv
    have ha0 : (a : K) ≠ 0 := fun h => hne (by rw [h, zero_div])
    rw [inv_div, div_eq_div_iff ha0 (coe_ne_zero_of_not_mem hd)] at e
    have e' : b * d = c * a := Subtype.ext (by push_cast; exact e)
    have : b * d ∈ q := e' ▸ q.mul_mem_left c ha
    exact (hq.mem_or_mem this).elim hb hd

theorem add_mem_nonUnitsIn_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x y : K}
    (hx : x ∈ nonUnitsIn (localizationAt A q)) (hy : y ∈ nonUnitsIn (localizationAt A q)) : x + y ∈ nonUnitsIn (localizationAt A q) := by
  obtain ⟨a, s, hs, ha, rfl⟩ := (mem_nonUnitsIn_localizationAt_iff hq).1 hx
  obtain ⟨c, t, ht, hc, rfl⟩ := (mem_nonUnitsIn_localizationAt_iff hq).1 hy
  refine (mem_nonUnitsIn_localizationAt_iff hq).2 ⟨a * t + s * c, s * t, fun h => (hq.mem_or_mem h).elim hs ht,
    q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_left _ hc), ?_⟩
  push_cast
  rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]

theorem mul_mem_nonUnitsIn_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {r x : K}
    (hr : r ∈ localizationAt A q) (hx : x ∈ nonUnitsIn (localizationAt A q)) : r * x ∈ nonUnitsIn (localizationAt A q) := by
  obtain ⟨e, f, hf, rfl⟩ := (mem_localizationAt_iff hq).1 hr
  obtain ⟨a, s, hs, ha, rfl⟩ := (mem_nonUnitsIn_localizationAt_iff hq).1 hx
  refine (mem_nonUnitsIn_localizationAt_iff hq).2 ⟨e * a, f * s, fun h => (hq.mem_or_mem h).elim hf hs,
    q.mul_mem_left _ ha, ?_⟩
  push_cast
  rw [div_mul_div_comm]

theorem isUnitIn_of_not_mem_nonUnitsIn {L : Subalgebra k K} {x : K} (hx : x ∈ L) (h : x ∉ nonUnitsIn L) : IsUnitIn L x := by
  by_contra h'
  exact h ⟨hx, h'⟩

theorem isUnitIn_mul {L : Subalgebra k K} {x y : K} (hx : IsUnitIn L x) (hy : IsUnitIn L y) : IsUnitIn L (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

def comapMaximalIdeal {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (C : Subalgebra k K) (hC : C ≤ localizationAt A q) :
    Ideal C where
  carrier := {x | (x : K) ∈ nonUnitsIn (localizationAt A q)}
  add_mem' hx hy := add_mem_nonUnitsIn_localizationAt hq hx hy
  zero_mem' := ⟨zero_mem _, fun h => h.2.1 rfl⟩
  smul_mem' c x hx := by
    show ((c * x : C) : K) ∈ nonUnitsIn (localizationAt A q)
    rw [Subalgebra.coe_mul]
    exact mul_mem_nonUnitsIn_localizationAt hq (hC c.2) hx

theorem mem_contraction_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {C : Subalgebra k K}
    {hC : C ≤ localizationAt A q} {x : C} : x ∈ comapMaximalIdeal hq C hC ↔ (x : K) ∈ nonUnitsIn (localizationAt A q) := Iff.rfl

theorem contraction_isPrime {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (C : Subalgebra k K)
    (hC : C ≤ localizationAt A q) : (comapMaximalIdeal hq C hC).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_contraction_iff]
    rintro ⟨_, h⟩
    exact h ⟨one_mem _, one_ne_zero, by simp only [OneMemClass.coe_one, inv_one]; exact one_mem _⟩
  · intro x y hxy
    by_contra h
    rw [not_or] at h
    rw [mem_contraction_iff] at hxy
    rw [Subalgebra.coe_mul] at hxy
    exact hxy.2 (isUnitIn_mul (isUnitIn_of_not_mem_nonUnitsIn (hC x.2) h.1) (isUnitIn_of_not_mem_nonUnitsIn (hC y.2) h.2))

theorem inv_mem_localizationAt_contraction_of_isUnitIn {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {C : Subalgebra k K}
    (hC : C ≤ localizationAt A q) {y : K} (hy : y ∈ localizationAt C (comapMaximalIdeal hq C hC)) (hu : IsUnitIn (localizationAt A q) y) :
    y⁻¹ ∈ localizationAt C (comapMaximalIdeal hq C hC) := by
  obtain ⟨c, s, hs, rfl⟩ := (mem_localizationAt_iff (contraction_isPrime hq C hC)).1 hy
  have us : IsUnitIn (localizationAt A q) (s : K) := isUnitIn_of_not_mem_nonUnitsIn (hC s.2) hs
  have hc : c ∉ comapMaximalIdeal hq C hC := by
    intro hc'
    apply hc'.2
    have e : (c : K) = ((c : K) / s) * s := by rw [div_mul_cancel₀ _ us.2.1]
    rw [e]
    exact isUnitIn_mul hu us
  rw [inv_div]
  exact (mem_localizationAt_iff (contraction_isPrime hq C hC)).2 ⟨s, c, hc, rfl⟩

theorem div_pow_mem_of_mem_span_pow {R B : Subalgebra k K} {s : Set K} {g : K} (hRB : R ≤ B)
    (hsB : ∀ h ∈ s, h / g ∈ B)
    (n : ℕ) : ∀ x ∈ (Submodule.span R s ^ n : Submodule R K), x / g ^ n ∈ B := by
  have hmon : ∀ n : ℕ, ∀ m ∈ s ^ n, m / g ^ n ∈ B := by
    intro n
    induction n with
    | zero =>
      intro m hm
      rw [pow_zero, Set.mem_one] at hm
      subst hm
      simp [one_mem]
    | succ n ih =>
      intro m hm
      rw [pow_succ, Set.mem_mul] at hm
      obtain ⟨a, ha, h, hh, rfl⟩ := hm
      rw [pow_succ, mul_div_mul_comm]
      exact mul_mem (ih a ha) (hsB h hh)
  intro x hx
  rw [Submodule.span_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hmon n x hx
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact mul_mem (hRB r.2) hx

theorem mem_pow_of_mem_pow_apply {J : IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} {x : K} (hx : x ∈ J R ^ n) :
    x ∈ idealPow J n R := by
  show x ∈ (Submodule.span R (J R) ^ n : Submodule R K)
  rw [Submodule.span_pow]
  exact Submodule.subset_span hx

end NonUnitsContraction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters.NonUnitsContraction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters.NormalizationLocalization
open scoped Pointwise
universe u

theorem normalizedBlowup_pow_subset (k K : Type u) [CommRing k] [Field K] [Algebra k K] (W : PointSpace k K) (J : IdealSheaf k K)
    (D : ℕ) (hD : 1 ≤ D) : normalizedBlowup W (idealPow J D) ⊆ normalizedBlowup W J := by
  intro R' hR'
  obtain ⟨R, hR, j', hj', hj'0, A', hA', ⟨q, hq, rfl⟩, hdom⟩ := hR'
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have hLn : ∀ x : K, IsIntegral (localizationAt A' q) x → x ∈ localizationAt A' q :=
    mem_localizationAt_of_isIntegral hq (by rw [hA']; exact mem_normalization_of_isIntegral _)
  have hRL : R ≤ localizationAt A' q := hdom.1
  have hA'L : A' ≤ localizationAt A' q := le_localizationAt A' q
  have hpow : ∀ f ∈ idealPow J (n + 1) R, f / j' ∈ localizationAt A' q := fun f hf =>
    hA'L (by rw [hA']; exact mem_normalization_of_mem (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hex : ∃ m ∈ J R ^ (n + 1), IsUnitIn (localizationAt A' q) (m / j') := by
    by_contra hne
    have key : ∀ x ∈ Submodule.span R (J R ^ (n + 1)), x / j' ∈ nonUnitsIn (localizationAt A' q) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hm => exact ⟨hpow x (mem_pow_of_mem_pow_apply hm), fun hu => hne ⟨x, hm, hu⟩⟩
      | zero => rw [zero_div]; exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
      | add x y _ _ hx hy => rw [add_div]; exact add_mem_nonUnitsIn_localizationAt hq hx hy
      | smul r x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
        exact mul_mem_nonUnitsIn_localizationAt hq (hRL r.2) hx
    have h1 := key j' (by
      have : j' ∈ (Submodule.span R (J R) ^ (n + 1) : Submodule R K) := hj'
      rwa [Submodule.span_pow] at this)
    rw [div_self hj'0] at h1
    exact h1.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  obtain ⟨m, hm, hmu⟩ := hex
  rw [pow_succ, Set.mem_mul] at hm
  obtain ⟨a, ha, g, hg, rfl⟩ := hm
  have hne := hmu.2.1
  simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] at hne
  obtain ⟨⟨ha0, hg0⟩, -⟩ := hne
  have hdivL : ∀ h ∈ J R, h / g ∈ localizationAt A' q := by
    intro h hh
    have h1 : a * h / j' ∈ localizationAt A' q :=
      hpow _ (mem_pow_of_mem_pow_apply (by rw [pow_succ]; exact Set.mul_mem_mul ha hh))
    have e : h / g = (a * h / j') * (a * g / j')⁻¹ := by field_simp
    rw [e]
    exact mul_mem h1 hmu.2.2
  have hRB : R ≤ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' J R) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBL : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' J R) ≤ localizationAt A' q :=
    Algebra.adjoin_le (Set.union_subset hRL (by rintro _ ⟨h, hh, rfl⟩; exact hdivL h hh))
  have hNL := normalization_le_of_integral_mem hBL hLn
  have hq₀ := contraction_isPrime hq _ hNL
  have hL₀n := mem_localizationAt_of_isIntegral hq₀ (mem_normalization_of_isIntegral _)
  have hBL₀ : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' J R) ≤
      localizationAt _ (comapMaximalIdeal hq _ hNL) :=
    fun x hx => le_localizationAt _ _ (mem_normalization_of_mem hx)
  have hfB := div_pow_mem_of_mem_span_pow hRB (fun h hh => Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩)) (n + 1)
  have hgD : g ^ (n + 1) ∈ idealPow J (n + 1) R := mem_pow_of_mem_pow_apply (Set.pow_mem_pow hg)
  have ht_mem : j' / g ^ (n + 1) ∈
      normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' J R)) :=
    mem_normalization_of_mem (hfB j' hj')
  have ht_u : IsUnitIn (localizationAt A' q) (j' / g ^ (n + 1)) :=
    ⟨hNL ht_mem, div_ne_zero hj'0 (pow_ne_zero _ hg0), by rw [inv_div]; exact hpow _ hgD⟩
  have ht_notq : (⟨_, ht_mem⟩ : normalization _) ∉ comapMaximalIdeal hq _ hNL := fun h => h.2 ht_u
  have hinvt := (isUnitIn_localizationAt_of_not_mem ht_notq).2.2
  have hA'L₀ : A' ≤ localizationAt _ (comapMaximalIdeal hq _ hNL) := by
    intro y hy
    rw [hA'] at hy
    refine normalization_le_of_integral_mem (Algebra.adjoin_le (Set.union_subset (fun x hx => hBL₀ (hRB hx)) ?_))
      hL₀n hy
    rintro _ ⟨f, hf, rfl⟩
    have e : f / j' = (f / g ^ (n + 1)) * (j' / g ^ (n + 1))⁻¹ := by field_simp
    show f / j' ∈ _
    rw [e]
    exact mul_mem (hBL₀ (hfB f hf)) hinvt
  have heq : localizationAt A' q = localizationAt _ (comapMaximalIdeal hq _ hNL) := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact hA'L₀ hx
      · exact inv_mem_localizationAt_contraction_of_isUnitIn hq hNL (hA'L₀ b.2) (isUnitIn_localizationAt_of_not_mem hb)
    · refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact hNL hx
      · exact (isUnitIn_of_not_mem_nonUnitsIn (hNL b.2) hb).2.2
  exact ⟨R, hR, g, hg, hg0, _, rfl, ⟨_, hq₀, heq⟩, hdom⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters

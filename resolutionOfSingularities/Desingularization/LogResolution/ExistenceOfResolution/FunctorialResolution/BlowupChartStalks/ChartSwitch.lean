import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.NonZeroDivisorPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.ChartSwitch
universe u

section

section

variable {R H A : Type u} [CommRing R] [CommRing H] [CommRing A] (J : Ideal R) (a : R)
  (φ : R →+* H) (Q : Ideal H) [Q.IsPrime] [Algebra R A] [IsLocalization.AtPrime A (Q.comap φ)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.exists_chart_of_switch [IsLocalRing A] (ha : a ∈ J) (hα : φ a ∈ nonZeroDivisors H)
    (hdivH : ∀ g ∈ J, ∃ e, φ g = e * φ a)
    (hnum : ∀ h : H, ∃ (n : ℕ) (r : R), r ∈ J ^ n ∧ φ a ^ n * h = φ r)
    (hzero : ∀ r, φ r = 0 → ∃ N : ℕ, a ^ N * r = 0)
    (s : Finset A) (hs : Ideal.span (s : Set A) = J.map (algebraMap R A)) :
    ∃ k ∈ s, ∃ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) (_ : P.IsPrime),
      Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime P) ∧
        P.comap (algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) = IsLocalRing.maximalIdeal A := by
  have hunitR : ∀ y : (Q.comap φ).primeCompl,
      IsUnit (((algebraMap H (Localization.AtPrime Q)).comp φ) y) := fun y =>
    IsLocalization.map_units (Localization.AtPrime Q) (⟨φ y, y.2⟩ : Q.primeCompl)
  obtain ⟨φA, hφA⟩ : ∃ φA : A →+* Localization.AtPrime Q,
      ∀ r : R, φA (algebraMap R A r) = algebraMap H (Localization.AtPrime Q) (φ r) :=
    ⟨IsLocalization.lift (S := A) hunitR, fun r => IsLocalization.lift_eq hunitR r⟩
  have hαL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_atPrime_mem_nonZeroDivisors a φ Q hα
  have hcomp : φA.comp (algebraMap R A) = (algebraMap H (Localization.AtPrime Q)).comp φ :=
    RingHom.ext hφA
  have hJL : ∀ x ∈ J.map (algebraMap R A),
      φA x ∈ Ideal.span {algebraMap H (Localization.AtPrime Q) (φ a)} := by
    intro x hx
    have h1 := Ideal.mem_map_of_mem φA hx
    rw [Ideal.map_map, hcomp] at h1
    refine (Ideal.map_le_iff_le_comap.2 ?_) h1
    intro g hg
    obtain ⟨e, he⟩ := hdivH g hg
    exact Ideal.mem_span_singleton'.2 ⟨algebraMap H _ e, by rw [RingHom.comp_apply, he, map_mul]⟩
  have hmapJ : ∀ t ∈ s, ∃ e, φA t = e * algebraMap H (Localization.AtPrime Q) (φ a) := fun t ht => by
    have := hJL t (hs ▸ Ideal.subset_span ht)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨e, he.symm⟩
  obtain ⟨k, hk, u, hku⟩ : ∃ k ∈ s, ∃ u : (Localization.AtPrime Q)ˣ,
      φA k = u * algebraMap H (Localization.AtPrime Q) (φ a) := by
    by_contra hcon
    push Not at hcon
    have hle : Ideal.span (φA '' (s : Set A)) ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) *
          Ideal.span {algebraMap H (Localization.AtPrime Q) (φ a)} := by
      rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨e, he⟩ := hmapJ t ht
      have hem : e ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
        by_contra hne
        obtain ⟨v, rfl⟩ := IsLocalRing.notMem_maximalIdeal.1 hne
        exact hcon t ht v he
      rw [he]
      exact Ideal.mul_mem_mul hem (Ideal.mem_span_singleton_self _)
    have hin : algebraMap H (Localization.AtPrime Q) (φ a) ∈ Ideal.span (φA '' (s : Set A)) := by
      rw [← hφA, ← Ideal.map_span, hs]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
    obtain ⟨z, hz, hz1⟩ := Ideal.mem_mul_span_singleton.1 (hle hin)
    have h0 : (1 - z) * algebraMap H (Localization.AtPrime Q) (φ a) = 0 := by
      rw [sub_mul, one_mul, hz1, sub_self]
    have h1 : z = 1 := (sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.mp hαL _ h0)).symm
    exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime Q)).ne_top
      ((Ideal.eq_top_iff_one _).2 (h1 ▸ hz))
  have hκ : φA k ∈ nonZeroDivisors (Localization.AtPrime Q) :=
    hku ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.unit_mul_mem_nonZeroDivisors u.isUnit hαL
  have hdiv : ∀ c ∈ s, ∃ e, φA c = e * φA k := fun c hc => by
    obtain ⟨e, he⟩ := hmapJ c hc
    exact ⟨e * ↑u⁻¹, by
      rw [hku, he, mul_assoc, ← mul_assoc (↑u⁻¹ : Localization.AtPrime Q), Units.inv_mul, one_mul]⟩
  obtain ⟨f, hfspec⟩ : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k →+* Localization.AtPrime Q, ∀ (t : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k) (r : A) (n : ℕ),
      t.1 * algebraMap A _ k ^ n = algebraMap A _ r → f t * φA k ^ n = φA r :=
    ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.chartRingMap_mul_pow φA s k hκ hdiv⟩
  have hmemJ : ∀ (r : R) (n : ℕ), r ∈ J ^ n → algebraMap A (Localization.Away k) (algebraMap R A r) *
      IsLocalization.Away.invSelf k ^ n ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k := fun r n hr =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.mul_invSelf_pow_mem_chartRing s k (by rw [hs, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hr)
  have hEl : ∀ (r : R) (n : ℕ) (hr : r ∈ J ^ n),
      f ⟨_, hmemJ r n hr⟩ * φA k ^ n = algebraMap H (Localization.AtPrime Q) (φ r) := fun r n hr => by
    rw [hfspec _ (algebraMap R A r) n, hφA]
    show _ * _ * _ = _
    rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf k), IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]
  have ha1 : a ∈ J ^ 1 := by rwa [pow_one]
  have hw : f ⟨_, hmemJ a 1 ha1⟩ * u = 1 := by
    have h1 := hEl a 1 ha1
    rw [show φA k ^ 1 = φA k from pow_one _, hku, ← mul_assoc] at h1
    have h2 : (f ⟨_, hmemJ a 1 ha1⟩ * u - 1) * algebraMap H (Localization.AtPrime Q) (φ a) = 0 := by
      rw [sub_mul, h1, one_mul, sub_self]
    exact sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.mp hαL _ h2)
  have hwU : IsUnit (f ⟨_, hmemJ a 1 ha1⟩) := ⟨⟨_, _, hw, by rw [mul_comm]; exact hw⟩, rfl⟩
  have hE : ∀ (h : H) (n : ℕ) (r : R) (hr : r ∈ J ^ n), φ a ^ n * h = φ r →
      algebraMap H (Localization.AtPrime Q) h * f ⟨_, hmemJ a 1 ha1⟩ ^ n = f ⟨_, hmemJ r n hr⟩ := by
    intro h n r hr hhr
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.cancel_nonZeroDivisor_pow hκ n ?_
    rw [hEl r n hr, ← hhr, map_mul, map_pow, mul_assoc, ← mul_pow, hku, ← mul_assoc, hw, one_mul, mul_comm]
  have hsurj : ∀ z : Localization.AtPrime Q, ∃ x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k, IsUnit (f y) ∧ z * f y = f x := by
    intro z
    obtain ⟨⟨h, m⟩, hz⟩ := IsLocalization.surj Q.primeCompl z
    obtain ⟨n1, r1, hr1, e1⟩ := hnum h
    obtain ⟨n2, r2, hr2, e2⟩ := hnum m
    have E1 := hE h n1 r1 hr1 e1
    have E2 := hE m n2 r2 hr2 e2
    refine ⟨⟨_, hmemJ r1 n1 hr1⟩ * ⟨_, hmemJ a 1 ha1⟩ ^ n2, ⟨_, hmemJ r2 n2 hr2⟩ * ⟨_, hmemJ a 1 ha1⟩ ^ n1,
      ?_, ?_⟩
    · rw [map_mul, map_pow, ← E2]
      exact ((IsLocalization.map_units (Localization.AtPrime Q) m).mul (hwU.pow n2)).mul (hwU.pow n1)
    · rw [map_mul, map_mul, map_pow, map_pow, ← E1, ← E2, ← hz]
      ring
  have hker : ∀ t : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k, f t = 0 → ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k, IsUnit (f c) ∧ c * t = 0 := by
    intro t ht
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hrt⟩ := IsLocalization.surj (Submonoid.powers k) t.1
    have hr0 : φA r = 0 := by
      rw [← hfspec t r n (by rw [← map_pow]; exact hrt), ht, zero_mul]
    obtain ⟨⟨r0, w0⟩, hrw⟩ := IsLocalization.surj (Q.comap φ).primeCompl r
    have h1 : algebraMap H (Localization.AtPrime Q) (φ r0) = 0 := by
      rw [← hφA, ← hrw, map_mul, hr0, zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).1 h1
    obtain ⟨n1, r1, hr1, hmr⟩ := hnum m
    have h2 : φ (r1 * r0) = 0 := by rw [map_mul, ← hmr, mul_assoc, hm, mul_zero]
    obtain ⟨N, hN⟩ := hzero _ h2
    refine ⟨⟨_, hmemJ r1 n1 hr1⟩ * ⟨_, hmemJ a 1 ha1⟩ ^ N, ?_, ?_⟩
    · rw [map_mul, map_pow, ← hE m n1 r1 hr1 hmr]
      exact ((IsLocalization.map_units (Localization.AtPrime Q) m).mul (hwU.pow n1)).mul (hwU.pow N)
    · apply Subtype.ext
      have hA : algebraMap R A (r1 * a ^ N) * r = 0 := by
        refine (IsLocalization.map_units A w0).mul_left_eq_zero.1 ?_
        rw [mul_assoc, hrw, ← map_mul, show r1 * a ^ N * r0 = a ^ N * (r1 * r0) by ring, hN, map_zero]
      have hkU : IsUnit (algebraMap A (Localization.Away k) (k ^ n)) :=
        IsLocalization.map_units _ (⟨k ^ n, n, rfl⟩ : Submonoid.powers k)
      show (_ : Localization.Away k) = 0
      refine hkU.mul_left_eq_zero.1 ?_
      show ((algebraMap A (Localization.Away k) (algebraMap R A r1) * IsLocalization.Away.invSelf k ^ n1) *
        (algebraMap A (Localization.Away k) (algebraMap R A a) * IsLocalization.Away.invSelf k ^ 1) ^ N) * t.1 *
          algebraMap A (Localization.Away k) (k ^ n) = 0
      rw [mul_assoc _ t.1, hrt]
      have h3 : algebraMap A (Localization.Away k) (algebraMap R A (r1 * a ^ N) * r) = 0 := by
        rw [hA, map_zero]
      simp only [map_mul, map_pow] at h3
      calc _ = (algebraMap A (Localization.Away k) (algebraMap R A r1) *
              algebraMap A (Localization.Away k) (algebraMap R A a) ^ N * algebraMap A (Localization.Away k) r) *
            (IsLocalization.Away.invSelf k ^ n1 * (IsLocalization.Away.invSelf k ^ 1) ^ N) := by ring
        _ = 0 := by rw [h3, zero_mul]
  obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.nonempty_ringEquiv_localization_atPrime f hsurj hker
  have hfA : f.comp (algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) = φA := by
    ext r
    have h := hfspec (algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k) r) r 0 (by rw [pow_zero, mul_one]; rfl)
    rwa [pow_zero, mul_one] at h
  refine ⟨k, hk, _, inferInstance, ⟨e⟩, ?_⟩
  rw [Ideal.comap_comap, hfA]
  ext x
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff]
  constructor
  · intro hx hxu
    exact hx (hxu.map φA)
  · intro hx hxu
    apply hx
    obtain ⟨⟨r, w⟩, hrw⟩ := IsLocalization.surj (Q.comap φ).primeCompl x
    have hw : IsUnit (φA (algebraMap R A (w : R))) := by
      rw [hφA]
      exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (φ w)).2 w.2
    have hr : IsUnit (algebraMap H (Localization.AtPrime Q) (φ r)) := by
      rw [← hφA, ← hrw, map_mul]
      exact hxu.mul hw
    have hr' : r ∈ (Q.comap φ).primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (φ r)).1 hr
    have hrA : IsUnit (algebraMap R A r) :=
      IsLocalization.map_units A (⟨r, hr'⟩ : (Q.comap φ).primeCompl)
    rw [← hrw] at hrA
    exact isUnit_of_mul_isUnit_left hrA

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.ChartSwitch

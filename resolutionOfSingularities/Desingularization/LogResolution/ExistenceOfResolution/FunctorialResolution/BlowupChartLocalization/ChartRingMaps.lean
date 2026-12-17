import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingMaps
universe u

section

variable {A L : Type u} [CommRing A] [CommRing L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.mul_invSelf_pow_mem_chartRing (s : Finset A) (k : A) {n : ℕ} {r : A} (hr : r ∈ (Ideal.span (s : Set A)) ^ n) :
    algebraMap A (Localization.Away k) r * IsLocalization.Away.invSelf k ^ n ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k := by
  induction n generalizing r with
  | zero => simpa only [pow_zero, mul_one] using (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k).algebraMap_mem r
  | succ n ih =>
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro x hx y hy
      have h1 := ih hx
      have h2 : algebraMap A (Localization.Away k) y * IsLocalization.Away.invSelf k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro c hc
          exact Algebra.subset_adjoin ⟨c, hc, rfl⟩
        · simp
        · intro x y _ _ hx hy
          rw [map_add, add_mul]
          exact add_mem hx hy
        · intro a x _ hx
          rw [smul_eq_mul, map_mul, mul_assoc]
          exact mul_mem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k).algebraMap_mem a) hx
      have := mul_mem h1 h2
      convert this using 1
      rw [map_mul, pow_succ]
      ring
    · intro x y hx hy
      rw [map_add, add_mul]
      exact add_mem hx hy

section

variable (φ : A →+* L) (s : Finset A) (k : A)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap : Localization.Away k →+* Localization.Away (φ k) :=
  IsLocalization.Away.lift k (g := (algebraMap L (Localization.Away (φ k))).comp φ)
    (IsLocalization.Away.algebraMap_isUnit (φ k))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_algebraMap (r : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k (algebraMap A _ r) = algebraMap L (Localization.Away (φ k)) (φ r) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap, IsLocalization.Away.lift_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_mem_range (hdiv : ∀ c ∈ s, ∃ e, φ c = e * φ k) :
    ∀ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k t ∈ (algebraMap L (Localization.Away (φ k))).range := by
  intro t ht
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨e, he⟩ := hdiv c hc
    refine ⟨e, ?_⟩
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k (algebraMap A _ k) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k (IsLocalization.Away.invSelf k) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_algebraMap] at h1
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_algebraMap, he, map_mul, mul_assoc, h1, mul_one]
  · intro r
    exact ⟨φ r, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_algebraMap φ k r).symm⟩
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

variable {φ k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_away_injective (hκ : φ k ∈ nonZeroDivisors L) :
    Function.Injective (algebraMap L (Localization.Away (φ k))) :=
  IsLocalization.injective (M := Submonoid.powers (φ k)) _ (by rintro _ ⟨n, rfl⟩; exact pow_mem hκ n)

variable (φ k)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.chartRingMap (hκ : φ k ∈ nonZeroDivisors L) (hdiv : ∀ c ∈ s, ∃ e, φ c = e * φ k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k →+* L :=
  (RingEquiv.ofBijective (algebraMap L (Localization.Away (φ k))).rangeRestrict
      ⟨fun _ _ h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_away_injective hκ (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩).symm.toRingHom.comp
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k).val.toRingHom).codRestrict _ (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_mem_range φ s k hdiv t.1 t.2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_chartRingMap (hκ : φ k ∈ nonZeroDivisors L) (hdiv : ∀ c ∈ s, ∃ e, φ c = e * φ k) (t : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k) :
    algebraMap L (Localization.Away (φ k)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.chartRingMap φ s k hκ hdiv t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k t.1 := by
  have key : ∀ (e : L ≃+* (algebraMap L (Localization.Away (φ k))).range)
      (_ : ∀ z, (e z : Localization.Away (φ k)) = algebraMap L _ z) (y), algebraMap L (Localization.Away (φ k)) (e.symm y) = (y : Localization.Away (φ k)) :=
    fun e he y => by rw [← he, e.apply_symm_apply]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.chartRingMap
  rw [RingHom.comp_apply]
  exact key _ (fun z => rfl) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.chartRingMap_mul_pow (hκ : φ k ∈ nonZeroDivisors L) (hdiv : ∀ c ∈ s, ∃ e, φ c = e * φ k)
    (t : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k) (r : A) (n : ℕ) (h : t.1 * algebraMap A _ k ^ n = algebraMap A _ r) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.chartRingMap φ s k hκ hdiv t * φ k ^ n = φ r := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_away_injective hκ
  rw [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_chartRingMap]
  have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap φ k) h
  rwa [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.awayMap_algebraMap] at this

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.nonempty_ringEquiv_localization_atPrime {T : Type u} [CommRing T] [IsLocalRing L] (f : T →+* L)
    (hsurj : ∀ z : L, ∃ x y : T, IsUnit (f y) ∧ z * f y = f x)
    (hker : ∀ t : T, f t = 0 → ∃ c : T, IsUnit (f c) ∧ c * t = 0) :
    Nonempty (L ≃+* Localization.AtPrime ((IsLocalRing.maximalIdeal L).comap f)) := by
  let _ := f.toAlgebra
  have hP : ∀ y, y ∈ ((IsLocalRing.maximalIdeal L).comap f).primeCompl ↔ IsUnit (f y) := fun y =>
    IsLocalRing.notMem_maximalIdeal
  have : IsLocalization ((IsLocalRing.maximalIdeal L).comap f).primeCompl L :=
    { map_units := fun y => (hP y).1 y.2
      surj := fun z => by
        obtain ⟨x, y, hy, h⟩ := hsurj z
        exact ⟨(x, ⟨y, (hP y).2 hy⟩), h⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨c, hc, h0⟩ := hker (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨c, (hP c).2 hc⟩, by rw [← sub_eq_zero, ← mul_sub]; exact h0⟩ }
  exact ⟨(IsLocalization.algEquiv ((IsLocalRing.maximalIdeal L).comap f).primeCompl
    (Localization.AtPrime ((IsLocalRing.maximalIdeal L).comap f)) L).symm.toRingEquiv⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingMaps

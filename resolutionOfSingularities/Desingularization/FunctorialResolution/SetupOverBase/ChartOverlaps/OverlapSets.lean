import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts

variable {C L : Type u} [CommRing C] [CommRing L] [Algebra C L]

lemma isUnit_algebraMap_of_dvd {F x : C} (h : x ∣ F) :
    IsUnit (algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L x)) := by
  obtain ⟨y, hy⟩ := h
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (algebraMap C L F)) (algebraMap C L F)
  have e : algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L F) =
      algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L x) *
        algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L y) := by
    rw [← map_mul, ← map_mul, ← hy]
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

noncomputable def localizationMapOfDvd {F x : C} (h : x ∣ F) :
    Localization.Away (algebraMap C L x) →+* Localization.Away (algebraMap C L F) :=
  IsLocalization.Away.lift (algebraMap C L x) (isUnit_algebraMap_of_dvd h)

lemma localizationMapOfDvd_algebraMap {F x : C} (h : x ∣ F) (z : L) :
    localizationMapOfDvd h (algebraMap L (Localization.Away (algebraMap C L x)) z) =
      algebraMap L (Localization.Away (algebraMap C L F)) z := by
  rw [localizationMapOfDvd, IsLocalization.Away.lift_eq]

lemma localizationMapOfDvd_invSelf_mul {F x : C} (h : x ∣ F) :
    localizationMapOfDvd h (IsLocalization.Away.invSelf (algebraMap C L x)) *
      algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L x) = 1 := by
  rw [← localizationMapOfDvd_algebraMap h (algebraMap C L x), ← map_mul, mul_comm,
    IsLocalization.Away.mul_invSelf, map_one]

def overlapSet (L : Type u) [CommRing L] [Algebra C L] (J : Ideal C) (F f a h : C) :
    Set (Localization.Away (algebraMap C L F)) :=
  {p | ∃ (i j l : ℕ) (z : L), IsIntegralOverIdeal (J ^ (i + j)) z ∧
    p * algebraMap L _ (algebraMap C L (f ^ i * a ^ j * h ^ l)) = algebraMap L _ z}

private lemma overlapSet_subset_swap (J : Ideal C) (F f a h : C) :
    overlapSet L J F f a h ⊆ overlapSet L J F a f h := by
  rintro p ⟨i, j, l, z, hz, e⟩
  refine ⟨j, i, l, z, by rwa [add_comm], ?_⟩
  rw [← e, show a ^ j * f ^ i * h ^ l = f ^ i * a ^ j * h ^ l by ring]

lemma overlapSet_swap (J : Ideal C) (F f a h : C) : overlapSet L J F f a h = overlapSet L J F a f h := by
  exact Set.Subset.antisymm (overlapSet_subset_swap J F f a h) (overlapSet_subset_swap J F a f h)

lemma mul_pow_cancel_inverse {P : Type*} [CommRing P] (q x' U V H ai : P) (k m : ℕ) (hU : ai * U = 1)
    (e : q * (V * H * ai) ^ m = x' * ai ^ k) : q * (U ^ k * V ^ m * H ^ m) = U ^ m * x' := by
  have hk : ai ^ k * U ^ k = 1 := by rw [← mul_pow, hU, one_pow]
  have hm : ai ^ m * U ^ m = 1 := by rw [← mul_pow, hU, one_pow]
  linear_combination (U ^ k * U ^ m) * e - q * U ^ k * V ^ m * H ^ m * hm + U ^ m * x' * hk

lemma mul_pow_cancel_inverse_of_units {P : Type*} [CommRing P] (q Z U V H ai : P) (i j l : ℕ) (hU : ai * U = 1) (hV : IsUnit V)
    (hH : IsUnit H) (e : q * (V * H * ai) ^ (j + l) = V ^ l * H ^ j * Z * ai ^ (i + j + l)) :
    q * (U ^ i * V ^ j * H ^ l) = Z := by
  have r1 : ai ^ (j + l) * U ^ (j + l) = 1 := by rw [← mul_pow, hU, one_pow]
  have r2 : ai ^ (i + j + l) * U ^ (i + j + l) = 1 := by rw [← mul_pow, hU, one_pow]
  have key : V ^ l * H ^ j * (q * (U ^ i * V ^ j * H ^ l)) = V ^ l * H ^ j * Z := by
    linear_combination U ^ (i + j + l) * e - q * U ^ i * V ^ (j + l) * H ^ (j + l) * r1 +
      V ^ l * H ^ j * Z * r2
  exact ((hV.pow l).mul (hH.pow j)).mul_left_cancel key

section

variable (J : Ideal C) {F f a h : C}

lemma chart_side (hF : F = f * a * h) (hf : f ∈ J) (ha : a ∈ J) (w : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f)
    (hw : (w : Localization.Away (algebraMap C L f)) =
      algebraMap L _ (algebraMap C L (a * h)) * IsLocalization.Away.invSelf (algebraMap C L f))
    (T : Type u) [CommRing T] [Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) T] [IsLocalization.Away w T] :
    ∃ β : T →+* Localization.Away (algebraMap C L F), Function.Injective β ∧
      Set.range β = overlapSet L J F f a h ∧
      ∀ c : C, β (algebraMap _ T (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) c)) =
        algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L c) := by
  classical
  have hdvd : f ∣ F := ⟨a * h, by rw [hF, mul_assoc]⟩
  have hdvd' : a * h ∣ F := ⟨f, by rw [hF]; ring⟩
  let ι : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f →+* Localization.Away (algebraMap C L F) :=
    (localizationMapOfDvd (L := L) hdvd).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f).val.toRingHom
  have hι : ∀ c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f, ι c = localizationMapOfDvd (L := L) hdvd (c : Localization.Away (algebraMap C L f)) := fun _ => rfl
  obtain ⟨u, hu_def⟩ : ∃ u, u = localizationMapOfDvd (L := L) hdvd (IsLocalization.Away.invSelf (algebraMap C L f)) :=
    ⟨_, rfl⟩
  have hu : u * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L f) = 1 := by
    rw [hu_def]; exact localizationMapOfDvd_invSelf_mul hdvd
  have hιw : ι w = algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L a) * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L h) * u := by
    rw [hι, hw, map_mul, localizationMapOfDvd_algebraMap, ← hu_def, map_mul, map_mul]
  have hwunit : IsUnit (ι w) := by
    have h1 := isUnit_algebraMap_of_dvd (L := L) hdvd'
    rw [map_mul, map_mul] at h1
    rw [hιw]
    exact h1.mul ⟨⟨u, _, hu, by rw [mul_comm]; exact hu⟩, rfl⟩
  let β : T →+* Localization.Away (algebraMap C L F) := IsLocalization.Away.lift w hwunit
  have hβ : ∀ c, β (algebraMap _ T c) = ι c := fun c => IsLocalization.Away.lift_eq w hwunit c
  have hker : ∀ y : Localization.Away (algebraMap C L f), localizationMapOfDvd (L := L) hdvd y = 0 →
      ∃ m : ℕ, y * algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L (a * h)) ^ m = 0 := by
    intro y hy
    obtain ⟨⟨z, ⟨_, n, rfl⟩⟩, hzs⟩ := IsLocalization.surj (Submonoid.powers (algebraMap C L f)) y
    have hzs' : y * algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f ^ n) = algebraMap L (Localization.Away (algebraMap C L f)) z := hzs
    have h1 : algebraMap L (Localization.Away (algebraMap C L F)) z = 0 := by
      have := congrArg (localizationMapOfDvd (L := L) hdvd) hzs'
      rw [map_mul, hy, zero_mul, localizationMapOfDvd_algebraMap] at this
      exact this.symm
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap C L F)) _ z).1 h1
    have hm' : algebraMap C L F ^ m * z = 0 := hm
    refine ⟨m, ?_⟩
    have hs : IsUnit (algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow n
    have hf' : IsUnit (algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f) ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit _).pow m
    have e2 : algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L F ^ m * z) = 0 := by rw [hm', map_zero]
    rw [map_mul, ← hzs', hF] at e2
    simp only [map_mul, map_pow, mul_pow] at e2
    have key : (algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f) ^ m * algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f ^ n)) *
        (y * algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L (a * h)) ^ m) =
        (algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f) ^ m * algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L f ^ n)) * 0 := by
      simp only [map_mul, map_pow, mul_pow, mul_zero] at e2 ⊢
      linear_combination e2
    exact (hf'.mul hs).mul_left_cancel key
  have hinj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers w) t
    have hc' : t * algebraMap _ T (w ^ n) = algebraMap _ T c := hc
    have hc0 : localizationMapOfDvd (L := L) hdvd (c : Localization.Away (algebraMap C L f)) = 0 := by
      rw [← hι, ← hβ, ← hc', map_mul, ht, zero_mul]
    obtain ⟨m, hm⟩ := hker _ hc0
    have hcw : w ^ m * c = 0 := by
      have h0 : ((w ^ m * c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) : Localization.Away (algebraMap C L f)) = 0 := by
        have : ((w ^ m * c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) : Localization.Away (algebraMap C L f)) =
            ((c : Localization.Away (algebraMap C L f)) * algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L (a * h)) ^ m) *
              IsLocalization.Away.invSelf (algebraMap C L f) ^ m := by
          rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hw]; ring
        rw [this, hm, zero_mul]
      exact Subtype.ext (h0.trans rfl)
    have hc1 : algebraMap _ T c = 0 := by
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers w)]
      exact ⟨⟨w ^ m, m, rfl⟩, hcw⟩
    have hwn : IsUnit (algebraMap _ T (w ^ n)) := IsLocalization.map_units T (⟨w ^ n, n, rfl⟩ : Submonoid.powers w)
    rw [hc1] at hc'
    exact hwn.mul_left_eq_zero.1 hc'
  have hιmem : ∀ c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f, ∃ (k : ℕ) (x : L), IsIntegralOverIdeal (J ^ k) x ∧
      ι c = algebraMap L (Localization.Away (algebraMap C L F)) x * u ^ k := by
    intro c
    obtain ⟨k, x, hx, hcx⟩ := (mem_normalizedBlowupChart_iff' J f hf (c : Localization.Away (algebraMap C L f))).1 c.2
    exact ⟨k, x, hx, by rw [hι, hcx, map_mul, map_pow, localizationMapOfDvd_algebraMap, ← hu_def]⟩
  have hιC : ∀ c : C, ι (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) c) = algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L c) := by
    intro c
    show localizationMapOfDvd (L := L) hdvd (algebraMap C (Localization.Away (algebraMap C L f)) c) = _
    rw [algebraMap_away_eq_algebraMap_algebraMap, localizationMapOfDvd_algebraMap]
  refine ⟨β, hinj, ?_, fun c => by rw [hβ, hιC]⟩
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers w) t
    have hc' : t * algebraMap _ T (w ^ n) = algebraMap _ T c := hc
    obtain ⟨k, x, hx, hcx⟩ := hιmem c
    have e : β t * (algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L a) * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L h) * u) ^ n =
        algebraMap L (Localization.Away (algebraMap C L F)) x * u ^ k := by
      have := congrArg β hc'
      rw [map_mul, hβ, hβ, map_pow, hιw, hcx] at this
      exact this
    have key := mul_pow_cancel_inverse (β t) (algebraMap L (Localization.Away (algebraMap C L F)) x)
      (algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L f)) (algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L a))
      (algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L h)) u k n hu e
    refine ⟨k, n, n, algebraMap C L (f ^ n) * x, ?_, ?_⟩
    · rw [pow_add]
      exact isIntegralOverIdeal_mul_of_mem hx (Ideal.pow_mem_pow hf n)
    · simp only [map_mul, map_pow]
      linear_combination key
  · rintro ⟨i, j, l, z, hz, e⟩
    have hc1 : algebraMap L (Localization.Away (algebraMap C L f)) z * IsLocalization.Away.invSelf (algebraMap C L f) ^ (i + j) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f :=
      (mem_normalizedBlowupChart_iff' J f hf _).2 ⟨i + j, z, hz, rfl⟩
    have hc2 : algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L a) * IsLocalization.Away.invSelf (algebraMap C L f) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f :=
      (mem_normalizedBlowupChart_iff' J f hf _).2
        ⟨1, algebraMap C L a, by rw [pow_one]; exact isIntegralOverIdeal_algebraMap_of_mem ha, by rw [pow_one]⟩
    have h1 : ι ⟨_, hc1⟩ = algebraMap L (Localization.Away (algebraMap C L F)) z * u ^ (i + j) := by
      show localizationMapOfDvd (L := L) hdvd
        (algebraMap L (Localization.Away (algebraMap C L f)) z * IsLocalization.Away.invSelf (algebraMap C L f) ^ (i + j)) = _
      rw [map_mul, map_pow, localizationMapOfDvd_algebraMap, ← hu_def]
    have h2 : ι ⟨_, hc2⟩ = algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L a) * u := by
      show localizationMapOfDvd (L := L) hdvd
        (algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L a) * IsLocalization.Away.invSelf (algebraMap C L f)) = _
      rw [map_mul, localizationMapOfDvd_algebraMap, ← hu_def]
    have hinv : β (IsLocalization.Away.invSelf w) * ι w = 1 := by
      rw [← hβ, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hui : u ^ i * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L f) ^ i = 1 := by
      rw [← mul_pow, hu, one_pow]
    have e' := e
    simp only [map_mul, map_pow] at e'
    have hmain : ι ⟨_, hc1⟩ * ι ⟨_, hc2⟩ ^ l * ι (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) h) ^ j = p * ι w ^ (j + l) := by
      rw [h1, h2, hιC, hιw]
      linear_combination (-(u ^ (i + j + l) * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L a) ^ l *
          algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L h) ^ j)) * e' +
        p * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L a) ^ (j + l) * algebraMap L (Localization.Away (algebraMap C L F)) (algebraMap C L h) ^ (j + l) *
          u ^ (j + l) * hui
    refine ⟨algebraMap _ T (⟨_, hc1⟩ * ⟨_, hc2⟩ ^ l * algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) h ^ j) *
      IsLocalization.Away.invSelf w ^ (j + l), ?_⟩
    have hBW : β (IsLocalization.Away.invSelf w) ^ (j + l) * ι w ^ (j + l) = 1 := by
      rw [← mul_pow, hinv, one_pow]
    refine (hwunit.pow (j + l)).mul_right_cancel ?_
    rw [map_mul, map_pow, hβ, map_mul, map_mul, map_pow, map_pow]
    linear_combination (ι ⟨_, hc1⟩ * ι ⟨_, hc2⟩ ^ l * ι (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) h) ^ j) * hBW + hmain

end

theorem chart_swap (J : Ideal C) {F f a h : C} (hF : F = f * a * h) (hf : f ∈ J) (ha : a ∈ J)
    (w₁ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f)
    (hw₁ : (w₁ : Localization.Away (algebraMap C L f)) =
      algebraMap L _ (algebraMap C L (a * h)) * IsLocalization.Away.invSelf (algebraMap C L f))
    (w₂ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a)
    (hw₂ : (w₂ : Localization.Away (algebraMap C L a)) =
      algebraMap L _ (algebraMap C L (f * h)) * IsLocalization.Away.invSelf (algebraMap C L a))
    (T₁ : Type u) [CommRing T₁] [Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) T₁] [IsLocalization.Away w₁ T₁]
    (T₂ : Type u) [CommRing T₂] [Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a) T₂] [IsLocalization.Away w₂ T₂] :
    ∃ e : T₁ ≃+* T₂, ∀ c : C, e (algebraMap _ T₁ (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) c)) =
      algebraMap _ T₂ (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a) c) := by
  obtain ⟨β₁, hi₁, hr₁, hc₁⟩ := chart_side (L := L) J hF hf ha w₁ hw₁ T₁
  obtain ⟨β₂, hi₂, hr₂, hc₂⟩ := chart_side (L := L) J (F := F) (f := a) (a := f) (h := h)
    (by rw [hF]; ring) ha hf w₂ hw₂ T₂
  have hrange : β₁.range = β₂.range := by
    apply SetLike.coe_injective
    rw [RingHom.coe_range, RingHom.coe_range, hr₁, hr₂, overlapSet_swap]
  let e₁ : T₁ ≃+* β₁.range :=
    RingEquiv.ofBijective β₁.rangeRestrict
      ⟨fun x y hxy => hi₁ (congrArg Subtype.val hxy), β₁.rangeRestrict_surjective⟩
  let e₂ : T₂ ≃+* β₂.range :=
    RingEquiv.ofBijective β₂.rangeRestrict
      ⟨fun x y hxy => hi₂ (congrArg Subtype.val hxy), β₂.rangeRestrict_surjective⟩
  let e : T₁ ≃+* T₂ := (e₁.trans (RingEquiv.subringCongr hrange)).trans e₂.symm
  have he : ∀ x, β₂ (e x) = β₁ x := by
    intro x
    have h1 : (e₂ (e x) : Localization.Away (algebraMap C L F)) = β₂ (e x) := rfl
    have h2 : e₂ (e x) = RingEquiv.subringCongr hrange (e₁ x) := by
      simp only [e, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    rw [← h1, h2]
    rfl
  refine ⟨e, fun c => hi₂ ?_⟩
  rw [he, hc₁, hc₂]

end Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps

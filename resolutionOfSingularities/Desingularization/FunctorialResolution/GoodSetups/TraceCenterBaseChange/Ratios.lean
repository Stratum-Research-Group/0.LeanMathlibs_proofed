import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.CentreCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps.OverlapSets
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.Ratios
open scoped nonZeroDivisors

universe u

section

variable {R : Type u} [CommRing R]

private lemma coe_algebraMap_chart (𝔞 : Ideal R) (h y : R) :
    ((algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) :
      Localization.Away (algebraMap R (FractionRing R) h)) =
      algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) y) :=
  IsScalarTower.algebraMap_apply R (FractionRing R) _ y

private noncomputable def chartRatio (𝔞 : Ideal R) (h : R) (hh : h ∈ 𝔞) (a : R) (ha : a ∈ 𝔞) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h :=
  ⟨algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) (a * 1)) *
      IsLocalization.Away.invSelf (algebraMap R (FractionRing R) h),
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_normalizedBlowupChart_iff' 𝔞 h hh _).2 ⟨1, algebraMap R (FractionRing R) (a * 1),
      by rw [pow_one, mul_one]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_integralOverIdeal_of_mem ha, by rw [pow_one]⟩⟩

private lemma coe_chartRatio (𝔞 : Ideal R) (h : R) (hh : h ∈ 𝔞) (a : R) (ha : a ∈ 𝔞) :
    ((chartRatio 𝔞 h hh a ha : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) : Localization.Away (algebraMap R (FractionRing R) h)) =
      algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) a) *
        IsLocalization.Away.invSelf (algebraMap R (FractionRing R) h) := by
  show algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) (a * 1)) *
    IsLocalization.Away.invSelf (algebraMap R (FractionRing R) h) = _
  rw [mul_one]

private lemma algebraMap_mul_ratio (𝔞 : Ideal R) (h : R) (hh : h ∈ 𝔞) (a : R) (ha : a ∈ 𝔞) :
    algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) a =
      algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) h * chartRatio 𝔞 h hh a ha := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_algebraMap_chart, coe_algebraMap_chart, coe_chartRatio, mul_left_comm, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.algebraMap_mul_invSelf_eq_one, mul_one]

private lemma span_range_chartRatio_eq_top (𝔞 : Ideal R) {n : ℕ} (c : Fin n → R) (hc : Ideal.span (Set.range c) = 𝔞) (h : R)
    (hh : h ∈ 𝔞) (hci : ∀ i, c i ∈ 𝔞) : Ideal.span (Set.range fun i => chartRatio 𝔞 h hh (c i) (hci i)) = ⊤ := by
  have hh' : h ∈ Ideal.span (Set.range c) := hc ▸ hh
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hh'
  rw [Ideal.eq_top_iff_one]
  have : (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) =
      ∑ i, algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) (b i) * chartRatio 𝔞 h hh (c i) (hci i) := by
    apply Subtype.ext
    rw [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum]
    have e : ∀ i, ((algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) (b i) * chartRatio 𝔞 h hh (c i) (hci i) :
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) : Localization.Away (algebraMap R (FractionRing R) h)) =
        algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) (b i * c i)) *
          IsLocalization.Away.invSelf (algebraMap R (FractionRing R) h) := by
      intro i
      rw [Subalgebra.coe_mul, coe_algebraMap_chart, coe_chartRatio, ← mul_assoc, ← map_mul, ← map_mul]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, ← map_sum, ← map_sum, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.algebraMap_mul_invSelf_eq_one (K := FractionRing R) h]
    congr 3
    rw [← hb]
    simp only [smul_eq_mul]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma map_pow_mul_center_of_flat {N T : Type u} [CommRing N] [CommRing T] {r : ℕ} (IS I : Ideal R) (ID : Fin r → Ideal R)
    (m : ℕ) (σ : R →+* N) (hI : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ I) (hID : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ (ID D)) (ψ : N →+* T) (hψ : ψ.Flat)
    (g : R) : (Ideal.span {σ g} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I σ).map ψ =
      Ideal.span {(ψ.comp σ) g} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (ψ.comp σ) := by
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong_map IS I ID σ hI hID ψ hψ]
  rfl

private lemma flat_algebraMap_away {N : Type u} [CommRing N] (w : N) : (algebraMap N (Localization.Away w)).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization.Away w) (Submonoid.powers w))

private lemma mem_map_of_unit_multiple {N Na T : Type u} [CommRing N] [CommRing Na] [CommRing T] {r : ℕ} (IS I : Ideal R)
    (ID : Fin r → Ideal R) (m : ℕ) (σh : R →+* N) (σa : R →+* Na) (ρ₁ : N →+* T) (ρ₂ : Na →+* T)
    (hρ : ρ₂.comp σa = ρ₁.comp σh) (hρ₁ : ρ₁.Flat) (hρ₂ : ρ₂.Flat) (hIh : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σh I)
    (hIDh : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σh (ID D)) (hIa : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σa I) (hIDa : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σa (ID D)) {c h x : R}
    (u : N) (hu : IsUnit (ρ₁ u)) (hcu : σh c = σh h * u)
    (hx : σa x ∈ Ideal.span {σa c} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I σa) :
    ρ₁ (σh x) ∈ (Ideal.span {σh h} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I σh).map ρ₁ := by
  have hx' := Ideal.mem_map_of_mem ρ₂ hx
  rw [map_pow_mul_center_of_flat IS I ID m σa hIa hIDa ρ₂ hρ₂, hρ] at hx'
  rw [map_pow_mul_center_of_flat IS I ID m σh hIh hIDh ρ₁ hρ₁]
  have hsp : Ideal.span {(ρ₁.comp σh) c} = Ideal.span {(ρ₁.comp σh) h} := by
    rw [RingHom.comp_apply, RingHom.comp_apply, hcu, map_mul]
    exact Ideal.span_singleton_mul_right_unit hu _
  rw [hsp] at hx'
  have hxx : ρ₂ (σa x) = ρ₁ (σh x) := RingHom.congr_fun hρ x
  rwa [hxx] at hx'

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.iInf_traceCenterChart_le (𝔞 IS I : Ideal R) {r : ℕ} (ID : Fin r → Ideal R) (m : ℕ) {n : ℕ} (c : Fin n → R)
    (hc : Ideal.span (Set.range c) = 𝔞) (hI : I.FG ∧ (I = ⊥ ∨ ∃ x ∈ I, x ∈ R⁰))
    (hID : ∀ D, (ID D).FG ∧ (ID D = ⊥ ∨ ∃ x ∈ ID D, x ∈ R⁰)) {h : R} (hh : h ∈ 𝔞) :
    (⨅ i, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal 𝔞 IS I ID m (c i)) ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal 𝔞 IS I ID m h := by
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hci : ∀ i, c i ∈ 𝔞 := fun i => hc ▸ Ideal.subset_span ⟨i, rfl⟩
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal, Ideal.mem_comap]
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ (span_range_chartRatio_eq_top 𝔞 c hc h hh hci) _ ?_
  rintro ⟨_, i, rfl⟩
  obtain ⟨e, he⟩ := _root_.Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps.chart_swap (L := FractionRing R) 𝔞 (F := h * c i * 1) rfl hh (hci i)
    (chartRatio 𝔞 h hh (c i) (hci i)) rfl (chartRatio 𝔞 (c i) (hci i) h hh) rfl
    (Localization.Away (chartRatio 𝔞 h hh (c i) (hci i))) (Localization.Away (chartRatio 𝔞 (c i) (hci i) h hh))
  have hρ : ((e.symm : Localization.Away (chartRatio 𝔞 (c i) (hci i) h hh) →+* _).comp
      (algebraMap _ (Localization.Away (chartRatio 𝔞 (c i) (hci i) h hh)))).comp
        (algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 (c i))) =
      (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h) (Localization.Away (chartRatio 𝔞 h hh (c i) (hci i)))).comp
        (algebraMap R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing R) 𝔞 h)) := by
    refine RingHom.ext fun y => ?_
    change e.symm _ = _
    rw [← he y, e.symm_apply_apply]
    rfl
  have key := mem_map_of_unit_multiple IS I ID m _ _ _ _ hρ (flat_algebraMap_away _)
    (RingHom.Flat.comp (flat_algebraMap_away _) (RingHom.Flat.of_bijective e.symm.bijective))
    (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart 𝔞 h hI) (fun D => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart 𝔞 h (hID D)) (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart 𝔞 (c i) hI)
    (fun D => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart 𝔞 (c i) (hID D)) (chartRatio 𝔞 h hh (c i) (hci i))
    (IsLocalization.Away.algebraMap_isUnit _) (algebraMap_mul_ratio 𝔞 h hh (c i) (hci i)) (Ideal.mem_comap.mp (hx i))
  obtain ⟨k, hk⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.exists_pow_mul_mem_of_map_away (chartRatio 𝔞 h hh (c i) (hci i)) _ _ key
  exact ⟨k, by rw [smul_eq_mul]; exact hk⟩

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.Ratios

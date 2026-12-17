import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.BoundedSequences
open Filter Topology NNReal

universe u

section

section
variable {ι : Type*} (U : Ultrafilter ι)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_tendsto_of_eventually_le (w : ι → ℝ≥0) (B : ℝ≥0) (h : ∀ᶠ t in (U : Filter ι), w t ≤ B) :
    ∃ y, Tendsto w U (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := B)).ultrafilter_le_nhds (U.map w) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (h.mono fun t ht => ⟨zero_le, ht⟩))
  rw [Ultrafilter.coe_map] at hy
  exact ⟨y, hy⟩

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit (w : ι → ℝ≥0) : ℝ≥0 :=
  if h : ∃ y, Tendsto w U (𝓝 y) then h.choose else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit_eq {w : ι → ℝ≥0} {y : ℝ≥0} (h : Tendsto w U (𝓝 y)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit U w = y := by
  have h' : ∃ y, Tendsto w U (𝓝 y) := ⟨y, h⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit, dif_pos h']
  exact tendsto_nhds_unique h'.choose_spec h

end

section
variable {p : ℕ} [Fact p.Prime] {O₁ : Type u} [CommRing O₁] [IsDomain O₁] [CharP O₁ p] [PerfectRing O₁ p]
  (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.nonZeroDivisors_le_supp_primeCompl : nonZeroDivisors O₁ ≤ V₁.v.supp.primeCompl := fun x hx h =>
  nonZeroDivisors.ne_zero hx (V₁.eq_zero x ((Valuation.mem_supp_iff _ _).1 h))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation : Valuation (FractionRing O₁) ℝ≥0 :=
  V₁.v.extendToLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.nonZeroDivisors_le_supp_primeCompl V₁) (FractionRing O₁)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation_algebraMap (a : O₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (algebraMap O₁ (FractionRing O₁) a) = V₁.v a :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_algebraMap_eq_of_fractionValuation_le_one {x : FractionRing O₁} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ x ≤ 1) : ∃ a, algebraMap O₁ _ a = x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O₁) x
  have hs : V₁.v s ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (V₁.eq_zero _ h0)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation, Valuation.extendToLocalization_mk'] at h
  have hle : V₁.v a ≤ V₁.v s := by
    have := mul_le_mul_of_nonneg_right h (zero_le (a := V₁.v (s : O₁)))
    rwa [mul_assoc, inv_mul_cancel₀ hs, mul_one, one_mul] at this
  obtain ⟨c, rfl⟩ := V₁.dvd_of_le a s hle
  exact ⟨c, (IsLocalization.mk'_mul_cancel_left c s).symm⟩

variable {ι : Type u} (U : Ultrafilter ι)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences : Subring (ι → FractionRing O₁) where
  carrier := {x | ∃ y ≤ (1 : ℝ≥0), Tendsto (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (x t)) U (𝓝 y)}
  zero_mem' := ⟨0, zero_le, by simp⟩
  one_mem' := ⟨1, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_tendsto_of_eventually_le U (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((x + y) t)) 2 (by
      filter_upwards [hx.eventually_lt_const (lt_of_le_of_lt ha one_lt_two),
        hy.eventually_lt_const (lt_of_le_of_lt hb one_lt_two)] with t h1 h2
      exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁).map_add _ _).trans (max_le h1.le h2.le))
    exact ⟨c, (le_of_tendsto_of_tendsto' hc (hx.max hy) fun t => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁).map_add _ _).trans
      (max_le ha hb), hc⟩
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    exact ⟨a * b, mul_le_one' ha hb, by simpa only [Pi.mul_apply, map_mul] using hx.mul hy⟩
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by simpa only [Pi.neg_apply, Valuation.map_neg] using hx⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) where
  carrier := {x | Tendsto (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((x : ι → FractionRing O₁) t)) U (𝓝 0)}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [max_self] using hx.max hy) (fun t => zero_le) (fun t => ?_)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁).map_add _ _
  smul_mem' := fun c x hx => by
    obtain ⟨a, -, hc⟩ := c.2
    change Tendsto (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (((c * x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : ι → FractionRing O₁) t)) U (𝓝 0)
    simpa only [smul_eq_mul, Subring.coe_mul, Pi.mul_apply, map_mul, mul_zero] using hc.mul hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_iff {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U} :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U ↔ Tendsto (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((x : ι → FractionRing O₁) t)) U (𝓝 0) := Iff.rfl

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) ⧸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U)

variable {V₁ U}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : ℝ≥0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit U (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((x : ι → FractionRing O₁) t))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) :
    Tendsto (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((x : ι → FractionRing O₁) t)) U (𝓝 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x)) := by
  obtain ⟨a, -, h⟩ := x.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit_eq U h]; exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_eq_of_tendsto {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U} {y : ℝ≥0} (h : Tendsto (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((x : ι → FractionRing O₁) t)) U (𝓝 y)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x = y := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit_eq U h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_one (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x ≤ 1 := by
  obtain ⟨a, ha, h⟩ := x.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultrafilterLimit_eq U h]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_of_sub_mem {x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U} (h : x - y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_iff] at h
  have := le_of_tendsto_of_tendsto' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation x) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation y).max h) fun t => by
    have e : (x : ι → FractionRing O₁) t = (y : ι → FractionRing O₁) t + ((x - y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : ι → _) t := by
      simp
    rw [e]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁).map_add _ _
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_congr {x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U} (h : x - y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation y :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_of_sub_mem h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_of_sub_mem (by rw [← neg_sub]; exact neg_mem h))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_mul (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation y :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_eq_of_tendsto (by simpa only [Subring.coe_mul, Pi.mul_apply, map_mul] using (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation x).mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation y))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_add_le_max (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation y) :=
  le_of_tendsto_of_tendsto' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation _) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation x).max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation y)) fun t => by
    simpa only [Subring.coe_add, Pi.add_apply] using (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁).map_add _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_eq_of_tendsto (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_eq_of_tendsto (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_of_limitValuation_eq_zero {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation x = 0) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_iff, ← h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation x

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.representative (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U := (Ideal.Quotient.mk_surjective x).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mk_representative (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) : Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.representative x) = x := (Ideal.Quotient.mk_surjective x).choose_spec

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) : ℝ≥0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.representative x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm_mk (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U) a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation a :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_congr (Ideal.Quotient.eq.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mk_representative _))

variable (V₁ U) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation : Valuation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) ℝ≥0 where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm
  map_zero' := by rw [← map_zero (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_zero]
  map_one' := by rw [← map_one (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_one]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_mul]
  map_add_le_max' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [← map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm_mk]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_add_le_max a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U) a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation a := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductNorm_mk a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_one a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk] at h
  exact Ideal.Quotient.eq_zero_iff_mem.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_of_limitValuation_eq_zero h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.dvd_of_ultraproductValuation_le (x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U y) : y ∣ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk] at h
  by_cases hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation b = 0
  · have hx : (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U) a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) = 0 :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero _ (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk]; exact le_antisymm (hb ▸ h) zero_le)
    rw [hx]; exact dvd_zero _
  have hb0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation b := pos_iff_ne_zero.2 hb
  have evb : ∀ᶠ t in (U : Filter ι), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation b / 2 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((b : ι → FractionRing O₁) t) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation b).eventually_const_lt (half_lt_self hb0)
  have eva : ∀ᶠ t in (U : Filter ι), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((a : ι → FractionRing O₁) t) < 2 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation a).eventually_lt_const (lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_one a) one_lt_two)
  have evne : ∀ᶠ t in (U : Filter ι), (b : ι → FractionRing O₁) t ≠ 0 := evb.mono fun t ht h0 => by
    rw [h0, map_zero] at ht; exact (not_lt_of_ge zero_le) ht
  set z : ι → FractionRing O₁ := fun t => (a : ι → FractionRing O₁) t / (b : ι → FractionRing O₁) t
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_tendsto_of_eventually_le U (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (z t)) (2 / (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation b / 2)) (by
    filter_upwards [evb, eva] with t h1 h2
    simp only [z, map_div₀]
    gcongr)
  have hcb : c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation a := by
    refine tendsto_nhds_unique (hc.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation b)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation a).congr' ?_)
    filter_upwards [evne] with t ht
    simp only [z, ← map_mul, div_mul_cancel₀ _ ht]
  have hc1 : c ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hb0
    rw [hcb, one_mul]; exact h
  refine ⟨Ideal.Quotient.mk _ ⟨z, c, hc1, hc⟩, ?_⟩
  rw [← map_mul]
  refine Ideal.Quotient.eq.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_iff _ _).2 (tendsto_const_nhds.congr' ?_))
  filter_upwards [evne] with t ht
  simp [z, mul_div_cancel₀ _ ht]

variable (V₁ U) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.toBoundedSequences : (ι → O₁) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U :=
  (RingHom.compLeft (algebraMap O₁ (FractionRing O₁)) ι).codRestrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) fun a => by
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_tendsto_of_eventually_le U (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (algebraMap O₁ _ (a t))) 1
      (Eventually.of_forall fun t => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation_algebraMap]; exact V₁.le_one _)
    exact ⟨y, le_of_tendsto' hy fun t => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation_algebraMap]; exact V₁.le_one _, hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.toBoundedSequences_apply (a : ι → O₁) (t : ι) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.toBoundedSequences V₁ U a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U) : ι → FractionRing O₁) t = algebraMap O₁ _ (a t) := rfl

variable (V₁ U) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct : (ι → O₁) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U := (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.infinitesimalIdeal V₁ U)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.toBoundedSequences V₁ U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct {a : ι → O₁} {y : ℝ≥0} (h : Tendsto (fun t => V₁.v (a t)) U (𝓝 y)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U a) = y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_eq_of_tendsto (by simpa only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.toBoundedSequences_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation_algebraMap] using h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct_const (a : O₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (fun _ => a)) = V₁.v a := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct tendsto_const_nhds

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_sequenceToUltraproduct_eq_of_lt_one (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x < 1) : ∃ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U a = x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk] at h
  have ev := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation b).eventually_lt_const h
  refine ⟨fun t => if h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ ((b : ι → FractionRing O₁) t) ≤ 1 then (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_algebraMap_eq_of_fractionValuation_le_one V₁ h).choose else 0, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct, RingHom.comp_apply]
  refine Ideal.Quotient.eq.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mem_infinitesimalIdeal_iff _ _).2 (tendsto_const_nhds.congr' ?_))
  filter_upwards [ev] with t ht
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.toBoundedSequences_apply, dif_pos ht.le, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_algebraMap_eq_of_fractionValuation_le_one V₁ ht.le).choose_spec,
    sub_self, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.one_ne_zero_ultraproductRing : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) ≠ 0 := fun h => by
  have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U) h
  rw [map_one, map_zero] at this; exact one_ne_zero this

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.nontrivial_ultraproductRing : Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) := ⟨⟨1, 0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.one_ne_zero_ultraproductRing⟩⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.noZeroDivisors_ultraproductRing : NoZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U) h
    rw [map_mul, map_zero, mul_eq_zero] at this
    exact this.imp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero y)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isDomain_ultraproductRing : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) := NoZeroDivisors.to_isDomain _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.BoundedSequences

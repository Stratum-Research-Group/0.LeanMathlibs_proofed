import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
import Desingularization.SemistableReduction.SeriesFamilies.PointsOfLocalization
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ArcsOnCharts

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes

noncomputable section

lemma isLocalRing_arcRing {κ : Type u} [Field κ] : IsLocalRing (HahnRing κ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : residue a = 0
  · right
    apply HahnNorm.isUnit_of_coeff_zero_ne_zero
    have hs := HahnNorm.residue_add (1 - a) a
    rw [sub_add_cancel, HahnNorm.residue_one, h, add_zero] at hs
    change residue (1 - a) ≠ 0
    rw [← hs]
    exact one_ne_zero
  · left
    exact HahnNorm.isUnit_of_coeff_zero_ne_zero h

attribute [local instance] isLocalRing_arcRing

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ]

lemma algebraMap_fractionRing_injective : Function.Injective (algebraMap (HahnRing κ) (FractionRing (HahnRing κ))) := by
  exact IsFractionRing.injective (HahnRing κ) (FractionRing (HahnRing κ))

lemma algebraMap_fractionRing_ne_zero {o : HahnRing κ} (h : o ≠ 0) : algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) o ≠ 0 := by
  intro h'
  apply h
  apply algebraMap_fractionRing_injective
  rw [h', map_zero]

variable {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ)

def HasNonvanishingDenominator (x : K) : Prop := ∃ p : A × A, y p.2 ≠ 0 ∧ x = (p.1 : K) / p.2

open Classical in
def fractionValue (x : K) : FractionRing (HahnRing κ) :=
  if h : HasNonvanishingDenominator y x then algebraMap _ _ (y h.choose.1) / algebraMap _ _ (y h.choose.2) else 0

lemma coe_ne_zero_of_eval_ne_zero {b : A} (hb : y b ≠ 0) : (b : K) ≠ 0 := by
  intro h
  apply hb
  have hb0 : b = 0 := Subtype.ext (by simpa using h)
  rw [hb0, map_zero]

lemma fractionValue_eq {x : K} {a b : A} (hb : y b ≠ 0) (hx : x = a / b) :
    fractionValue y x = algebraMap _ _ (y a) / algebraMap _ _ (y b) := by
  have hh : HasNonvanishingDenominator y x := ⟨(a, b), hb, hx⟩
  rw [fractionValue, dif_pos hh]
  obtain ⟨hc, hcx⟩ := hh.choose_spec
  have hbK := coe_ne_zero_of_eval_ne_zero y hb
  have hcK := coe_ne_zero_of_eval_ne_zero y hc
  have hq : (a : K) / b = (hh.choose.1 : K) / hh.choose.2 := hx.symm.trans hcx
  rw [div_eq_div_iff hbK hcK] at hq
  have hA : hh.choose.1 * b = a * hh.choose.2 := by
    apply Subtype.ext
    push_cast
    exact hq.symm
  rw [div_eq_div_iff (algebraMap_fractionRing_ne_zero hc) (algebraMap_fractionRing_ne_zero hb)]
  have hy := congrArg (fun t => algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y t)) hA
  simpa only [map_mul] using hy

lemma hasNonvanishingDenominator_of_mem (a : A) : HasNonvanishingDenominator y a := by
  refine ⟨(a, 1), ?_, ?_⟩
  · rw [map_one]
    exact one_ne_zero
  · simp

lemma fractionValue_of_mem (a : A) : fractionValue y a = algebraMap _ _ (y a) := by
  rw [fractionValue_eq y (a := a) (b := 1) (by rw [map_one]; exact one_ne_zero) (by simp)]
  simp

lemma fractionValue_zero : fractionValue y 0 = 0 := by
  simpa using fractionValue_of_mem y 0

lemma fractionValue_one : fractionValue y 1 = 1 := by
  simpa using fractionValue_of_mem y 1

lemma fractionValue_algebraMap (c : k) : HasNonvanishingDenominator y (algebraMap k K c) ∧
    fractionValue y (algebraMap k K c) = algebraMap _ _ (algebraMap k (HahnRing κ) c) := by
  have h1 := hasNonvanishingDenominator_of_mem y (algebraMap k A c)
  have h2 := fractionValue_of_mem y (algebraMap k A c)
  rw [Subalgebra.coe_algebraMap] at h1 h2
  rw [AlgHom.commutes] at h2
  exact ⟨h1, h2⟩

lemma fractionValue_add {x z : K} (h : HasNonvanishingDenominator y x) (h' : HasNonvanishingDenominator y z) :
    HasNonvanishingDenominator y (x + z) ∧ fractionValue y (x + z) = fractionValue y x + fractionValue y z := by
  obtain ⟨⟨a, b⟩, hb, hx⟩ := h
  obtain ⟨⟨c, d⟩, hd, hz⟩ := h'
  dsimp only at hb hd hx hz
  have hbK := coe_ne_zero_of_eval_ne_zero y hb
  have hdK := coe_ne_zero_of_eval_ne_zero y hd
  have hbd : y (b * d) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hb hd
  have hs : x + z = ((a * d + b * c : A) : K) / ((b * d : A) : K) := by
    rw [hx, hz, div_add_div _ _ hbK hdK]
    push_cast
    rfl
  refine ⟨⟨(a * d + b * c, b * d), hbd, hs⟩, ?_⟩
  rw [fractionValue_eq y hbd hs, fractionValue_eq y hb hx, fractionValue_eq y hd hz,
    div_add_div _ _ (algebraMap_fractionRing_ne_zero hb) (algebraMap_fractionRing_ne_zero hd)]
  simp only [map_add, map_mul]

lemma fractionValue_mul {x z : K} (h : HasNonvanishingDenominator y x) (h' : HasNonvanishingDenominator y z) :
    HasNonvanishingDenominator y (x * z) ∧ fractionValue y (x * z) = fractionValue y x * fractionValue y z := by
  obtain ⟨⟨a, b⟩, hb, hx⟩ := h
  obtain ⟨⟨c, d⟩, hd, hz⟩ := h'
  dsimp only at hb hd hx hz
  have hbd : y (b * d) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hb hd
  have hs : x * z = ((a * c : A) : K) / ((b * d : A) : K) := by
    rw [hx, hz, div_mul_div_comm]
    push_cast
    rfl
  refine ⟨⟨(a * c, b * d), hbd, hs⟩, ?_⟩
  rw [fractionValue_eq y hbd hs, fractionValue_eq y hb hx, fractionValue_eq y hd hz, div_mul_div_comm]
  simp only [map_mul]

lemma fractionValue_inv {x : K} (h : HasNonvanishingDenominator y x) (h0 : fractionValue y x ≠ 0) :
    HasNonvanishingDenominator y x⁻¹ ∧ fractionValue y x⁻¹ = (fractionValue y x)⁻¹ := by
  obtain ⟨⟨a, b⟩, hb, hx⟩ := h
  dsimp only at hb hx
  have ha : y a ≠ 0 := by
    intro ha
    apply h0
    rw [fractionValue_eq y hb hx, ha, map_zero, zero_div]
  have hi : x⁻¹ = (b : K) / a := by
    rw [hx, inv_div]
  refine ⟨⟨(b, a), ha, hi⟩, ?_⟩
  rw [fractionValue_eq y ha hi, fractionValue_eq y hb hx, inv_div]

lemma fractionValue_div {x z : K} (hx : HasNonvanishingDenominator y x) (hz : HasNonvanishingDenominator y z) (h0 : fractionValue y z ≠ 0) :
    HasNonvanishingDenominator y (x / z) ∧ fractionValue y (x / z) = fractionValue y x / fractionValue y z := by
  obtain ⟨hi, vi⟩ := fractionValue_inv y hz h0
  obtain ⟨hm, vm⟩ := fractionValue_mul y hx hi
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨hm, by rw [vm, vi]⟩

def valuationSubalgebra : Subalgebra k K where
  carrier := {x | HasNonvanishingDenominator y x ∧ ∃ o : HahnRing κ, fractionValue y x = algebraMap _ _ o}
  mul_mem' := by
    rintro x z ⟨hx, o, ho⟩ ⟨hz, o', ho'⟩
    obtain ⟨h1, h2⟩ := fractionValue_mul y hx hz
    exact ⟨h1, o * o', by rw [h2, ho, ho', map_mul]⟩
  add_mem' := by
    rintro x z ⟨hx, o, ho⟩ ⟨hz, o', ho'⟩
    obtain ⟨h1, h2⟩ := fractionValue_add y hx hz
    exact ⟨h1, o + o', by rw [h2, ho, ho', map_add]⟩
  algebraMap_mem' := fun c => ⟨(fractionValue_algebraMap y c).1, _, (fractionValue_algebraMap y c).2⟩

lemma mem_valuationSubalgebra {x : K} : x ∈ valuationSubalgebra y ↔ HasNonvanishingDenominator y x ∧ ∃ o : HahnRing κ, fractionValue y x = algebraMap _ _ o := by
  exact Iff.rfl

lemma isUnit_in_valuationSubalgebra {x : K} (hx : x ∈ valuationSubalgebra y) {o : HahnRing κ} (ho : fractionValue y x = algebraMap _ _ o)
    (hu : IsUnit o) : _root_.Desingularization.LogRegularModels.IsUnitIn (valuationSubalgebra y) x := by
  have hne : fractionValue y x ≠ 0 := by
    rw [ho]
    exact algebraMap_fractionRing_ne_zero hu.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hne (fractionValue_zero y)
  obtain ⟨hi, vi⟩ := fractionValue_inv y hx.1 hne
  unfold Desingularization.LogRegularModels.IsUnitIn
  refine ⟨hx, hx0, hi, ↑hu.unit⁻¹, ?_⟩
  rw [vi, ho]
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, IsUnit.mul_val_inv, map_one]

lemma valuationSubalgebra_isLocal : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (valuationSubalgebra y) := by
  intro x hx
  obtain ⟨hxd, o, ho⟩ := hx
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self o with hu | hu
  · exact Or.inl (isUnit_in_valuationSubalgebra y ⟨hxd, o, ho⟩ ho hu)
  · right
    have hw : (1 - x) ∈ valuationSubalgebra y := Subalgebra.sub_mem _ (Subalgebra.one_mem _) ⟨hxd, o, ho⟩
    obtain ⟨hwd, o', ho'⟩ := hw
    have hsum := (fractionValue_add y hxd hwd).2
    rw [show x + (1 - x) = 1 by ring, fractionValue_one, ho, ho', ← map_add] at hsum
    have ho1 : o + o' = 1 := by
      apply algebraMap_fractionRing_injective
      rw [← hsum, map_one]
    have ho2 : o' = 1 - o := by
      rw [← ho1]
      ring
    rw [← ho2] at hu
    exact isUnit_in_valuationSubalgebra y ⟨hwd, o', ho'⟩ ho' hu

def centerIdeal : Ideal A := Ideal.comap y (IsLocalRing.maximalIdeal (HahnRing κ))

lemma mem_centerIdeal {a : A} : a ∈ centerIdeal y ↔ ¬ IsUnit (y a) := by
  rw [centerIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

instance centerIdeal_isPrime : (centerIdeal y).IsPrime := Ideal.comap_isPrime _ _

private lemma exists_div_of_mem_localizationAt {A' : Subalgebra k K} {p : Ideal A'} [hp : p.IsPrime] {x : K}
    (hx : x ∈ Desingularization.LogRegularModels.localizationAt A' p) :
    ∃ a s : A', s ∉ p ∧ x = (a : K) / s := by
  have hne : ∀ s : A', s ∉ p → (s : K) ≠ 0 := fun s hs h => by
    apply hs
    have hs0 : s = 0 := Subtype.ext (by simpa using h)
    rw [hs0]
    exact p.zero_mem
  have h1 : (1 : A') ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  unfold Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap c => exact ⟨algebraMap k A' c, 1, h1, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hz
    refine ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    rw [div_add_div _ _ (hne s hs) (hne t ht)]
    push_cast
    rfl
  | mul x z _ _ hx hz =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hz
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    rw [div_mul_div_comm]
    push_cast
    rfl

lemma valuationSubalgebra_dominates {A' : Subalgebra k K} (y' : A' →ₐ[k] HahnRing κ)
    (H : ∀ a : A', HasNonvanishingDenominator y (a : K) ∧ fractionValue y a = algebraMap _ _ (y' a)) :
    _root_.Desingularization.LogRegularModels.Dominates (valuationSubalgebra y) (_root_.Desingularization.LogRegularModels.localizationAt A' (centerIdeal y')) := by
  have hmemA : ∀ a : A', (a : K) ∈ valuationSubalgebra y := fun a => ⟨(H a).1, y' a, (H a).2⟩
  have hunit : ∀ b : A', b ∉ centerIdeal y' → IsUnit (y' b) := fun b hb => by
    by_contra h
    exact hb ((mem_centerIdeal y').2 h)
  have hfv0 : ∀ b : A', b ∉ centerIdeal y' → fractionValue y (b : K) ≠ 0 := fun b hb => by
    rw [(H b).2]
    exact algebraMap_fractionRing_ne_zero (hunit b hb).ne_zero
  have hle : Desingularization.LogRegularModels.localizationAt A' (centerIdeal y') ≤ valuationSubalgebra y := by
    unfold Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hmemA ⟨x, hx⟩
    · obtain ⟨hi, vi⟩ := fractionValue_inv y (H b).1 (hfv0 b hb)
      refine ⟨hi, ↑(hunit b hb).unit⁻¹, ?_⟩
      rw [vi, (H b).2]
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
  unfold Desingularization.LogRegularModels.Dominates Desingularization.LogRegularModels.nonUnits
  refine ⟨hle, ?_⟩
  rintro f ⟨hfL, hfn⟩
  refine ⟨hle hfL, fun hfu => hfn ?_⟩
  obtain ⟨a, s, hs, rfl⟩ := exists_div_of_mem_localizationAt hfL
  unfold Desingularization.LogRegularModels.IsUnitIn at hfu ⊢
  obtain ⟨⟨hdf, o, ho⟩, hne, ⟨hdi, o', ho'⟩⟩ := hfu
  have hus := hunit s hs
  have hprod := (fractionValue_mul y hdf hdi).2
  rw [mul_inv_cancel₀ hne, fractionValue_one, ho, ho', ← map_mul] at hprod
  have hoo : o * o' = 1 := by
    apply algebraMap_fractionRing_injective
    rw [← hprod, map_one]
  have hou : IsUnit o := ⟨⟨o, o', hoo, by rw [mul_comm]; exact hoo⟩, rfl⟩
  have hv := (fractionValue_div y (H a).1 (H s).1 (hfv0 s hs)).2
  rw [ho, (H a).2, (H s).2, eq_div_iff (algebraMap_fractionRing_ne_zero hus.ne_zero), ← map_mul] at hv
  have hrel : o * y' s = y' a := algebraMap_fractionRing_injective hv
  have hua : IsUnit (y' a) := by
    rw [← hrel]
    exact hou.mul hus
  have ha : a ∉ centerIdeal y' := fun h => (mem_centerIdeal y').1 h hua
  refine ⟨hfL, hne, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  unfold Desingularization.LogRegularModels.localizationAt
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl s.2))
    (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))

end

end

end Desingularization.FunctorialResolution.ArcsOnCharts

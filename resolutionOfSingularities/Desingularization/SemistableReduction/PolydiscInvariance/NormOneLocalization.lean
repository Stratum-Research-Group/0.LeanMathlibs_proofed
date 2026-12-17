import Desingularization.SemistableReduction.PolydiscInvariance.PureTranscendentalAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

def localizationNormOne (w : Desingularization.LogRegularModels.SeminormPoint k K) (hw : w.R = ⊤) (B : Subalgebra k K) : Subalgebra k K where
  carrier := {x | ∃ g ∈ B, ∃ h ∈ B, w.v h = 1 ∧ x = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', by rw [toFun_mul hw, h1, h1', one_mul],
      div_mul_div_comm g h g' h'⟩
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, w.one, (div_one 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h', B.mul_mem hh hh',
      by rw [toFun_mul hw, h1, h1', one_mul], div_add_div g g' (ne_zero_of_toFun_eq_one h1) (ne_zero_of_toFun_eq_one h1')⟩
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, w.one, (zero_div 1).symm⟩
  algebraMap_mem' r := ⟨algebraMap k K r, B.algebraMap_mem r, 1, B.one_mem, w.one, (div_one _).symm⟩

variable {w : Desingularization.LogRegularModels.SeminormPoint k K} {hw : w.R = ⊤} {B : Subalgebra k K}

theorem mem_localizationNormOne {x : K} : x ∈ localizationNormOne w hw B ↔ ∃ g ∈ B, ∃ h ∈ B, w.v h = 1 ∧ x = g / h := Iff.rfl

theorem le_localizationNormOne : B ≤ localizationNormOne w hw B := fun g hg => ⟨g, hg, 1, B.one_mem, w.one, (div_one g).symm⟩

theorem hasCenter_localizationNormOne (hB : ∀ g ∈ B, w.v g ≤ 1) : w.HasCenter (localizationNormOne w hw B) := by
  refine ⟨fun x _ => mem_ring_of_ring_eq_top hw x, fun x hx => ?_⟩
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  rw [toFun_div_of_toFun_eq_one hw g h1]
  refine ⟨hB g hg, ⟨fun hlt hU => ?_, fun hnU => ?_⟩⟩
  · obtain ⟨g', hg', h', hh', h1', he⟩ := hU.2.2
    have e := toFun_mul hw (g / h) (g / h)⁻¹
    rw [mul_inv_cancel₀ hU.2.1, w.one, he, toFun_div_of_toFun_eq_one hw g h1, toFun_div_of_toFun_eq_one hw g' h1'] at e
    have : w.v g * w.v g' ≤ w.v g * 1 := mul_le_mul_of_nonneg_left (hB g' hg') (w.nonneg g)
    linarith
  · by_contra hge
    have hg1 : w.v g = 1 := le_antisymm (hB g hg) (not_lt.1 hge)
    refine hnU ⟨⟨g, hg, h, hh, h1, rfl⟩, div_ne_zero (ne_zero_of_toFun_eq_one hg1) (ne_zero_of_toFun_eq_one h1), ?_⟩
    exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem isLocalSubalgebra_of_hasCenter {R : Subalgebra k K} (hc : w.HasCenter R) (hw' : w.R = ⊤) : IsLocalSubalgebra R := by
  intro x hx
  by_cases hU : Desingularization.LogRegularModels.IsUnitIn R x
  · exact Or.inl hU
  · right
    have hlt : w.v x < 1 := (hc.2 x hx).2.2 hU
    by_contra hn
    have hlt' : w.v (1 - x) < 1 := (hc.2 (1 - x) (R.sub_mem R.one_mem hx)).2.2 hn
    have := toFun_add_le_max hw' (1 - x) x
    rw [sub_add_cancel, w.one] at this
    exact absurd this (not_le.2 (max_lt hlt' hlt))

theorem localizationNormOne_le {R : Subalgebra k K} (hc : w.HasCenter R) (hBR : B ≤ R) : localizationNormOne w hw B ≤ R := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have hU : Desingularization.LogRegularModels.IsUnitIn R h := by
    by_contra hn
    have := (hc.2 h (hBR hh)).2.2 hn
    rw [h1] at this; exact lt_irrefl _ this
  rw [div_eq_mul_inv]; exact R.mul_mem (hBR hg) hU.2.2

theorem maximalIdealNormBounded_localizationNormOne (hB : ∀ g ∈ B, w.v g ≤ 1) {c' : ℝ} (hc' : c' < 1) (hb : ∀ g ∈ B, w.v g < 1 → w.v g ≤ c') :
    MaximalIdealNormBounded w (localizationNormOne w hw B) := by
  refine ⟨c', hc', fun x hx => ?_⟩
  have hlt : w.v x < 1 := ((hasCenter_localizationNormOne hB).2 x hx.1).2.2 hx.2
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx.1
  rw [toFun_div_of_toFun_eq_one hw g h1] at hlt ⊢
  exact hb g hg hlt

end Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization

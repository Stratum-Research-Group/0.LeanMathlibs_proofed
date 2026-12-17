import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GroupLawPowerSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_inj]; simp

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [show normValuation Ω x = ‖x‖₊ from rfl, ← NNReal.coe_le_coe]; simp

theorem le_centerSubalgebra (X : Subalgebra k Ω) : X ≤ centerSubalgebra (normValuation Ω) X := fun x hx =>
  ⟨x, hx, 1, one_mem _, by simp, by simp⟩

theorem centerSubalgebra_mono {X Y : Subalgebra k Ω} (h : X ≤ Y) : centerSubalgebra (normValuation Ω) X ≤ centerSubalgebra (normValuation Ω) Y := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerSubalgebra_centerSubalgebra_le (X : Subalgebra k Ω) : centerSubalgebra (normValuation Ω) (centerSubalgebra (normValuation Ω) X) ≤ centerSubalgebra (normValuation Ω) X := by
  rintro _ ⟨_, ⟨g1, hg1, h1, hh1, e1, rfl⟩, _, ⟨g2, hg2, h2, hh2, e2, rfl⟩, e, rfl⟩
  have : normValuation Ω g2 = 1 := by rw [map_div₀, e2, div_one] at e; exact e
  exact ⟨g1 * h2, mul_mem hg1 hh2, h1 * g2, mul_mem hh1 hg2, by rw [map_mul, e1, this, one_mul],
    by rw [div_div_div_eq]⟩

theorem centerSubalgebra_eq_of_le {X Y : Subalgebra k Ω} (h1 : X ≤ Y) (h2 : Y ≤ centerSubalgebra (normValuation Ω) X) : centerSubalgebra (normValuation Ω) Y = centerSubalgebra (normValuation Ω) X :=
  le_antisymm ((centerSubalgebra_mono h2).trans (centerSubalgebra_centerSubalgebra_le X)) (centerSubalgebra_mono h1)

theorem inv_mem_centerSubalgebra {X : Subalgebra k Ω} {h : Ω} (hh : h ∈ X) (h1 : normValuation Ω h = 1) : h⁻¹ ∈ centerSubalgebra (normValuation Ω) X :=
  ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩

theorem norm_le_one_of_mem_centerSubalgebra {X : Subalgebra k Ω} (hX : ∀ x ∈ X, ‖x‖ ≤ 1) {y : Ω} (hy : y ∈ centerSubalgebra (normValuation Ω) X) : ‖y‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hy
  rw [norm_div, normValuation_eq_one_iff.1 h1, div_one]
  exact hX g hg

theorem mem_centerSubalgebra_iff (X : Subalgebra k Ω) (y : Ω) : y ∈ centerSubalgebra (normValuation Ω) X ↔ y ∈ centerLocalization (normValuation Ω) X := Iff.rfl

def unitBall (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : Subalgebra k Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  algebraMap_mem' := hk

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization

theorem forallChartParamValuesIndependent : ForallChartParamValuesIndependent.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5
  have hF := h5.isStandardFramedSetup.2
  have hc := h5.descentConditions.isChart
  refine ⟨c.exponent, fun i => ⟨chartParam_ne_zero h5.isStandardFramedSetup hc i, hF.addValReal_valuePow _ (hc.isBaseChart.exponent_mem i)⟩,
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hc.isBaseChart.exponent_linearIndependent, fun f hf => ?_⟩
  have hιf : ι f ≠ 0 := fun h => hf ((map_eq_zero_iff ι ι.toRingHom.injective).1 h)
  have h1 : addValReal (ι f) ∈ divisibleValueGroup K := Submodule.subset_span ⟨ι f, ⟨h5.embedding_mem f, hιf⟩, rfl⟩
  have h2 := hF.valueCoord_span _ h1
  have hle : Submodule.span ℚ (Set.range fun i => addValReal (F.valueCoord i)) ≤
      Submodule.span ℚ (Set.range c.exponent) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := exists_intCoeffs_of_mem_lattice (hc.isBaseChart.addValReal_valueCoord_mem_lattice i)
    show addValReal (F.valueCoord i) ∈ Submodule.span ℚ (Set.range c.exponent)
    rw [hm]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← zsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ (m j) (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hle h2)
  refine ⟨q, ?_⟩
  rw [← hq]
  simp [Rat.smul_def]

end Foliation.Curves.Local.Uniformization

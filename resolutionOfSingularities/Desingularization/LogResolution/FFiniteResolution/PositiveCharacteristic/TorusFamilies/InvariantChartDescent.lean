import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousPowers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizationOfTranscendentalAdjoin
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem invariantChartDescends (hb : SubalgebraSpecProperties k) : InvariantChartDescends k := by
  intro K K' _ _ _ _ i μ E M c ht _ hM hE hinv hu
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hc := WeightGenerators.ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨H, hH, hHE⟩ := WeightGenerators.exists_weighted_finset_adjoin_eq i μ hμ hinv hE.1
  choose η d hh using fun t : H => (hH t.1 t.2).2
  have hE' : Algebra.adjoin k (Set.range (fun t : H => (t : K'))) = E := by
    have hr : Set.range (fun t : H => (t : K')) = (H : Set K') := by
      ext x
      simp
    rw [hr, hHE]
  refine ⟨⟨WeightGenerators.fg_comap i μ hμ ht hh hE' hM hu, WeightGenerators.exists_div_eq_of_isWeightInvariant i μ ht hE hinv hM hu, fun x hx => ?_⟩,
    fun l => WeightGenerators.exists_finite_hasWeight_spanIn_eq hb i μ hμ ht hinv hh hE' hM hu l,
    fun R' hR => WeightGenerators.comap_mem_spec_comap hb i μ ht hinv hM hu hR, fun C => WeightGenerators.normalization_adjoin_comap_eq_of_transcendental i μ hμ ht hM hc C⟩
  show i x ∈ E
  apply hE.2.2
  let ψ : E.comap i →ₐ[k] E := (i.comp (E.comap i).val).codRestrict E (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

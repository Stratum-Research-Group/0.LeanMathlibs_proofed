import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyOverDVR
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartOfLifts
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem isDomain_of_isEtaleSemistableChart (C : MonomialChart w K) :
    IsDomain (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing (valuationRing k w) C.r ⟨C.π, C.pi_lt.le⟩) ∧
      algebraMap (valuationRing k w) (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing (valuationRing k w) C.r ⟨C.π, C.pi_lt.le⟩) ⟨C.π, C.pi_lt.le⟩ ≠ 0 := by
  obtain ⟨f, hf, -⟩ := EtaleSemistableChart.chart_injective_of_algebraicIndependent (MonomialChartGaussValuation.algebraicIndependent_of (EtaleSemistableChart.chart_isPrestandard k Ω w)) K C
  refine isDomain_of_injective f hf ?_
  change algebraMap k Ω C.π ≠ 0
  simpa using C.pi_ne

theorem firstCotangentHomology_subsingleton_generic_fiber (hK : Algebra.EssFiniteType k K) (hE : LocalUniformizationAbove w K) :
    letI := FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)
    Subsingleton (H1Cotangent (valuationRing k w) (restrict w K).integer) := by
  classical
  refine firstCotangentHomology_subsingleton_of_dvr (vC := w.comap (algebraMap k Ω)) (v := restrict w K) (fun _ => rfl) fun S => ?_
  let g : (restrict w K).integer → Ω := fun a => a.1.1
  obtain ⟨A, hA, hSA⟩ := exists_isAffine (w := w) K hK (S.image g) (by
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a.1.2, a.2⟩)
  obtain ⟨C, hden, -⟩ := hE A hA ∅ (by simp)
  obtain ⟨R, x, y, W, hR, hch, -⟩ := EtaleSemistableChart.exists_chart k Ω w K C C.r C.c C.s rfl rfl rfl
  exact ⟨C.r, C.c, C.s, _, R, x, y, W, hch, isDomain_of_isEtaleSemistableChart C, fun a ha =>
    (hR _).2 (hden.1 (hSA _ (Finset.mem_image_of_mem g ha)))⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

import Desingularization.SemistableReduction.CubeCharts.TranscendenceDegreeOfComponent
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.HomogeneousComponentMaps
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData.trdeg_adjoin_component_zero_le_effectiveDim {A₀ A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] [DecidableEq ι] {i₁ : A₀.K →ₐ[k] A₁.K} {v : ι → A₁.K}
    (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1)) :
    Algebra.trdeg k (IntermediateField.adjoin k (A₁.F.G.pc 0 : Set A₁.K)) ≤ (A₀.effectiveDim : Cardinal) := by
  obtain ⟨σ₁, hw⟩ := h1.wt
  have hv : ∀ a, v a ≠ 0 := fun a => h1.indep.ne_zero a
  rw [trdeg_adjoin_component_zero_eq_effectiveDim A₀.F.G A₁.F.G σ₁ i₁ v hv ⟨h1.indep, h1.gen⟩ hw, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.effectiveDim, Desingularization.LogRegularModels.TorusGrading.effectiveDim]
  obtain ⟨s, -, ⟨A, hA⟩, hch, -⟩ := A₀.F.var.1
  have hK := trdeg_finite_of_isAffineChart A (hch A hA)
  have hle : Algebra.trdeg k (IntermediateField.adjoin k (A₀.F.G.pc 0 : Set A₀.K)) ≤ Algebra.trdeg k A₀.K :=
    trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective
  rw [Cardinal.cast_toNat_of_lt_aleph0 (lt_of_le_of_lt hle hK)]
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData

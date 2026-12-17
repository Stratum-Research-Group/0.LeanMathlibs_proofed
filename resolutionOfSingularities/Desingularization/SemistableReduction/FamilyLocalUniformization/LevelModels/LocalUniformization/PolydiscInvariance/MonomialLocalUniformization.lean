import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.GaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem adjoinParams_isGaussTuple_hasMonomialLocalUniformization [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {j n : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
    (η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K) (Ps : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)) (P : K →ₐ[k] Ω)
    (h2 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IntermediateFieldEssFiniteType (k := k))) (h5 : Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty (K₀.map P)) (h6 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartPropertyPassesToGaussExtension (k := k)))
    (h7 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantIsGaussAlongCharacters vk) (h8 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SetupProperties vk) (hS : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantSetup K₀ χ η A R₀ Ps) (hn : Algebra.trdeg k K₀ ≤ n) (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (K₀.map P).val (fun i => P (χ i)) (fun i => ‖P (χ i)‖₊) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) := by
  obtain ⟨hK, -, -, -, -, -⟩ := h8 K₀ χ η A R₀ Ps hS
  have hK₀ : Algebra.EssFiniteType k K₀ := h2 hK K₀
  have hK₀' : Algebra.EssFiniteType k (K₀.map P) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap K₀ P)).1 hK₀
  have hall : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (K₀.map P) := by
    have := h5 (K₀.map P).val
    rwa [IntermediateField.fieldRange_val] at this
  have hGT := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.isGaussTuple_image_of_isIsometricEmbedding K₀ χ hP (h7 K₀ χ η A R₀ Ps hS)
  have hne : ∀ i, P (χ i) ≠ 0 := fun i => (map_ne_zero P).2 (hS.vars.1.ne_zero i)
  have hind := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.algebraicIndependent_of_isGaussTuple hGT (fun i => nnnorm_ne_zero_iff.2 (hne i))
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.isImageField_adjoinParams K₀ χ hS.vars, hGT, h6 (K₀.map P) (fun i => P (χ i)) hG hDiv hK₀' hind hne hGT hall⟩

theorem torusInvariant_hasMonomialLocalUniformization [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (n : ℕ) {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (hEmb : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields vk Ω) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PointWithTopRingIsValuation vk) (h2 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IntermediateFieldEssFiniteType (k := k))) (h3 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartOfEmbeddedChart vk) (h4 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbeddedChartCorrespondence vk)
    (h5 : ∀ K₀ : IntermediateField k Ω, Algebra.EssFiniteType k K₀ → Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty K₀) (h6 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartPropertyPassesToGaussExtension (k := k)))
    (h7 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantIsGaussAlongCharacters vk) (h8 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SetupProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant vk n := by
  classical
  intro K _ _ j K₀ χ η A R₀ Ps hS hn Ψ hΨ
  obtain ⟨hK, -, -, -, hle, -⟩ := h8 K₀ χ η A R₀ Ps hS
  obtain ⟨v, hv, hvk⟩ := h1 η hS.val hS.ground
  obtain ⟨P, hP⟩ := hEmb K (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.trdeg_finite_of_essFiniteType hK) v hvk
  have hPi : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P := ⟨hS.val, fun f => by rw [← hv f, ← hP f]; rfl, hS.ground⟩
  have hK₀ : Algebra.EssFiniteType k K₀ := h2 hK K₀
  have hK₀' : Algebra.EssFiniteType k (K₀.map P) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap K₀ P)).1 hK₀
  obtain ⟨hL, -, hEL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.adjoinParams_isGaussTuple_hasMonomialLocalUniformization vk K₀ χ η A R₀ Ps P h2 (h5 _ hK₀') h6 h7 h8 hS hn hPi hG hDiv
  obtain ⟨C', hD, hSe⟩ := hEL (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hPi A) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.isAffineModel_imageSubalgebra hPi hL A hS.fg hle hS.frac) (Ψ.image P) (by
    intro ψ hψ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨(hL _).2 ⟨f, rfl⟩, (map_ne_zero P).2 fun h => hΨ (h ▸ hf)⟩)
  obtain ⟨C, hC, hR⟩ := h3 η P _ hPi hL hK hG C'
  obtain ⟨-, hSees, hDen⟩ := h4 η P _ C C' hPi hL hC.2.2.2.2 hR
  exact ⟨C, hC, (hDen A).2 (by rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.adjoin_image_eq_imageSubalgebra]; exact hD),
    fun ψ hψ => (hSees ψ).2 (hSe _ (Finset.mem_image_of_mem P hψ))⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls

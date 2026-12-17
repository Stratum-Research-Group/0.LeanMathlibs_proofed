import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ImageSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem adjoinParams_properties_of_torusInvariantSetup {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {j n : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
    (η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K) (Ps : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)) (P : K →ₐ[k] Ω)
    (h2 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IntermediateFieldEssFiniteType (k := k))) (h5 : Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty (K₀.map P)) (h6 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartPropertyPassesToGaussExtension (k := k)))
    (h7 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantIsGaussAlongCharacters vk) (h8 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SetupProperties vk) (hS : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantSetup K₀ χ η A R₀ Ps) (hn : Algebra.trdeg k K₀ ≤ n) (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) ∧
      Algebra.EssFiniteType k (K₀.map P) ∧ AlgebraicIndependent (K₀.map P) (fun i => P (χ i)) ∧
      Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty (K₀.map P) ∧ Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) < Cardinal.aleph0 ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hP A) := by
  obtain ⟨hK, -, -, -, hle, -⟩ := h8 K₀ χ η A R₀ Ps hS
  obtain ⟨hL, hGT, hEL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.adjoinParams_isGaussTuple_hasMonomialLocalUniformization vk K₀ χ η A R₀ Ps P h2 h5 h6 h7 h8 hS hn hP hG hDiv
  have hK₀ : Algebra.EssFiniteType k K₀ := h2 hK K₀
  have hK₀' : Algebra.EssFiniteType k (K₀.map P) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap K₀ P)).1 hK₀
  have hne : ∀ i, P (χ i) ≠ 0 := fun i => (map_ne_zero P).2 (hS.vars.1.ne_zero i)
  exact ⟨hL, hEL, hK₀', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.algebraicIndependent_of_isGaussTuple hGT (fun i => nnnorm_ne_zero_iff.2 (hne i)),
    h5, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.trdeg_imageField_lt_countable P _ hL hK, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.isAffineModel_imageSubalgebra hP hL A hS.fg hle hS.frac⟩

theorem isFull_of_isInvariantUnderEtaleBall {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] (η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (P : K →ₐ[k] Ω)
    (L : IntermediateField k Ω) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hFO : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartsFullOfBallInvariantValuation vk) (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (hFB : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsInvariantUnderEtaleBall η) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hEL : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (hA : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L A) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L := by
  obtain ⟨C, -, -⟩ := hEL A hA ∅ (by simp)
  exact ⟨C, hFO η P L hP hL hK hFB hG C⟩

theorem exists_isGaussTuple_one {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (hBig : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (L : IntermediateField k Ω) (hL : Algebra.trdeg k L < Cardinal.aleph0) (N : ℕ) :
    ∃ a : Fin N → Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val a 1 :=
  hBig.gauss L hL N (fun _ => 1) (fun _ => one_pos)

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding

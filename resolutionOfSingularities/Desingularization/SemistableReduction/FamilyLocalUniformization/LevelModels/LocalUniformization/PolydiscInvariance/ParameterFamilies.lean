import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ParameterEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_parameterFamilies_of_torusInvariantSetup {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {j N : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K)
    (A R₀ : Subalgebra vk.integer K) (Ps : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K)) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
    (a : Fin N → Ω) (hN : ∀ p ∈ Ps, p.N ≤ N)
    (hAut : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FamilyRepresentedByIsometricAutomorphism vk) (hHens : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RepresentingAutomorphismPreservesHenselization vk) (hGrp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawPassesToRepresentingAutomorphism vk) (hTor : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RepresentingAutomorphismPreservesTori vk) (h8 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SetupProperties vk)
    (hS : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantSetup K₀ χ η A R₀ Ps) (hEmb : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields vk Ω) (hBig : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L)
    (ha : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val a 1) :
    ∃ (S : Fin Ps.length → Subalgebra vk.integer K) (b : Fin Ps.length → K) (FF : Fin Ps.length → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L a),
      (∀ t, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsFamilyAt η R₀ (S t) (Ps.get t)) ∧
      (∀ t, b t ∈ S t ∧ b t ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b t ^ m * f ∈ S t) ∧
      (∀ t, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.Represents η P (fun i => a (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps hN t i)) (Ps.get t).τ (FF t).g) ∧
      (∀ t, (FF t).HasGroupLaw) ∧ ∀ i, ∃ t, (FF t).IsTorusAction (K₀.map P) (fun i => P (χ i)) i := by
  classical
  obtain ⟨hK, hloc, hMBd, -, -, -⟩ := h8 K₀ χ η A R₀ Ps hS
  have h1 : ∀ t : Fin Ps.length, ∃ S, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsFamilyAt η R₀ S (Ps.get t) ∧
      ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S := fun t => by
    obtain ⟨S, hSf⟩ := hS.fam _ (List.get_mem Ps t)
    exact ⟨S, hSf, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.exists_pow_denominator_of_fg A S hS.fg hSf.frac⟩
  choose S hSf b hbS hb0 hbA using h1
  have h2 : ∀ t : Fin Ps.length, ∃ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧
      Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.Represents η P (fun i => a (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps hN t i)) (Ps.get t).τ g := fun t =>
    hAut η P L a R₀ (S t) (Ps.get t) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps hN t) hEmb hBig hP hL hK ha hloc hS.cen hMBd (hSf t)
  choose g hiso hfix hrep using h2
  let FF : Fin Ps.length → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L a := fun t =>
    ⟨g t, hiso t, hfix t, hHens η P L a R₀ (S t) (Ps.get t) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps hN t) (g t) hEmb hBig hP hL hK ha hloc
      hS.cen hMBd (hSf t) (hiso t) (hfix t) (hrep t)⟩
  refine ⟨S, b, FF, hSf, fun t => ⟨hbS t, hb0 t, hbA t⟩, hrep, fun t => ?_, fun i => ?_⟩
  · exact hGrp η P L a R₀ (S t) (Ps.get t) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps hN t) (FF t) hEmb hBig hP hL hK ha hloc hS.cen hMBd
      (hSf t) (hrep t)
  · obtain ⟨p, hp, htor⟩ := hS.exists_isTorusPresentation i
    obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨t, hTor η P L a K₀ χ i (Ps.get t) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps hN t) (FF t) hEmb hBig hP hL hK ha htor (hrep t)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding

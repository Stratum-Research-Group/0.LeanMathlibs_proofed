import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussBoundFrobenius
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.NormalizedParameterBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TopologicalClosureDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RadiusVariable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppendMul
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FourthExtensionInjective
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AutomorphismHenselization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CenteredExtensionOfProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem mem_closure_of_mem_henselization {L : IntermediateField k Ω} {z : Ω} (hz : z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) :
    z ∈ closure (L : Set Ω) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨c, hc, hlt⟩ := hz.2 ⟨ε, hε.le⟩ (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε)
  refine ⟨c, hc, ?_⟩
  have h : ‖z - c‖₊ < ⟨ε, hε.le⟩ := hlt
  rw [dist_eq_norm]
  exact_mod_cast h

theorem aut_mem_closure_adjoinParams (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) {f : Ω} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) : Φ.g f ∈ closure ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a : IntermediateField k Ω) : Set Ω) := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.mem_closure_of_mem_henselization ?_
  have h : Φ.g f ∈ Φ.g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_henselization_of_mem _ f hf, rfl⟩
  rwa [Φ.hens_eq] at h

theorem aut_symm_mem_closure_adjoinParams (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) {f : Ω} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) :
    Φ.g.symm f ∈ closure ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a : IntermediateField k Ω) : Set Ω) := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.mem_closure_of_mem_henselization ?_
  have h : f ∈ Φ.g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := by rw [Φ.hens_eq]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_henselization_of_mem _ f hf
  obtain ⟨w, hw, rfl⟩ := h
  rwa [AlgEquiv.symm_apply_apply]

theorem additiveSystem_coeff_mem_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X ((X.ψ_mem t l j i).1)

theorem norm_additiveSystem_coeff_le_one (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (t : Fin n)
    (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) : ‖(X.ψ t l j).coeff i‖ ≤ 1 := by
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hga).1 i
    rw [this]; simp
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_le_one_of_mem_productChartRing hB ha X.C₂ _ ((X.ψ_mem t l j i).1)

theorem isGaussTuple_normalizedParameter [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) (fun _ => Y.ru⁻¹) := by
  have h1 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append Y.gauss
  have h2 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective h1 (Fin.castAdd_injective X.e X.e)
  have hu : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ⊔ adjoin k (Set.range ![Y.u]) :=
    (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
  have h3 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.isGaussTuple_mul_of_isGaussTuple h2 (fun _ => (⟨Y.u, hu⟩ : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ⊔ adjoin k (Set.range ![Y.u]) :
    IntermediateField k Ω))⁻¹)
  have h4 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le le_sup_left h3
  have hu' := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.nnnorm_gaussVariable_shiftParams_shiftVar Y).1
  convert h4 using 1
  · funext i; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter, div_eq_mul_inv]
  · funext i; simp [hu']

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound

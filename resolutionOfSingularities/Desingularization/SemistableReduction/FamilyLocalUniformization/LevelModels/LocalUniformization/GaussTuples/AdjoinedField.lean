import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.AdditiveSystemEval
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointSymmGenericLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AlgHomEqualizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericAtIdentity
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfGenericParameter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawEmbeddings
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem parameterFamily_aut_symm_mem_henselization (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) {f : Ω} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)) :
    Φ.g.symm f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := by
  have hmem : f ∈ Φ.g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := by
    rw [Φ.hens_eq]
    exact hf
  obtain ⟨y, hy, rfl⟩ := hmem
  simpa using hy

theorem parameterFamily_aut_mem_henselization (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) {f : Ω} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a)) :
    Φ.g f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := by
  rw [← Φ.hens_eq]
  exact ⟨f, hf, rfl⟩

theorem param_mem_adjoinedField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin N) : a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z)
    ((le_sup_right : adjoin k (Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩))

theorem var_mem_adjoinedField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z := by
  simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.variables_mem_adjoinedField Z 0

theorem gaussVar_mem_adjoinedField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z := by
  simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.variables_mem_adjoinedField Z i.succ

theorem exists_near_adjoinedField_of_algEquiv (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a))
    (ha : ∀ i, h (a i) = a i) (hu : h Y.u = Y.u) (hb : ∀ i, h (Z.b i) = Z.b i) :
    ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z, ∀ ε : ℝ, 0 < ε → ∃ c ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z, ‖h z - c‖ < ε := by
  have hmono : Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ⊆ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.henselization_mono (Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.henselizationIsImmediateField (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (le_sup_left.trans le_sup_left)
  have hself : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z, z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z) := fun z hz =>
    Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z) hz
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z ≤ (Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.henselizationField (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z)).comap (h : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro f hf
      exact hmono (hK f hf)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (a i) ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z)
      rw [ha i]
      exact hself _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.param_mem_adjoinedField Z i)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (![Y.u] i) ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z)
      rw [Fin.fin_one_eq_zero i]
      simp only [Matrix.cons_val_zero]
      rw [hu]
      exact hself _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.var_mem_adjoinedField Z)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (Z.b i) ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z)
      rw [hb i]
      exact hself _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.gaussVar_mem_adjoinedField Z i)
  intro z hz ε hε
  have hz' : h z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z) := hle hz
  obtain ⟨c, hc, hlt⟩ := hz'.2 ⟨ε, hε.le⟩ (by exact_mod_cast hε)
  refine ⟨c, hc, ?_⟩
  have hlt' : ‖h z - c‖₊ < ⟨ε, hε.le⟩ := hlt
  exact_mod_cast hlt'

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne

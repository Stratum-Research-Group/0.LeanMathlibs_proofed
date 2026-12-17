import Desingularization.LogResolution.PushedValuations.AdditiveSystemLeadingTerm
import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemInverseSolutions
import Desingularization.LogResolution.StableChartRefinement.AutomorphismEqualizerSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GaussTupleGenericity
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfConjugate
import Desingularization.LogResolution.StableChartRefinement.IsometricExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem symm_toAlgEquiv_mem_henselizationOver (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a)) :
    Φ.g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
  have hmem : f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [Φ.hens_eq]
    exact hf
  obtain ⟨y, hy, rfl⟩ := hmem
  simpa using hy

theorem toAlgEquiv_mem_henselizationOver (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a)) :
    Φ.g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
  rw [← Φ.hens_eq]
  exact ⟨f, hf, rfl⟩

theorem gaussTuple_mem_adjoinedField (Z : GaussExtension Y) (i : Fin N) : a i ∈ FamilyEquivariance.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ FamilyEquivariance.adjoinedField Z)
    ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩))

theorem gaussVariable_mem_adjoinedField (Z : GaussExtension Y) : Y.u ∈ FamilyEquivariance.adjoinedField Z := by
  simpa [ChartDynamics.allGaussVars] using FamilyEquivariance.variables_mem_adjoinedField Z 0

theorem gaussVars_mem_adjoinedField (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ FamilyEquivariance.adjoinedField Z := by
  simpa [ChartDynamics.allGaussVars] using FamilyEquivariance.variables_mem_adjoinedField Z i.succ

theorem map_mem_closure_adjoinedField (Z : GaussExtension Y) (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a))
    (ha : ∀ i, h (a i) = a i) (hu : h Y.u = Y.u) (hb : ∀ i, h (Z.b i) = Z.b i) :
    ∀ z ∈ FamilyEquivariance.adjoinedField Z, ∀ ε : ℝ, 0 < ε → ∃ c ∈ FamilyEquivariance.adjoinedField Z, ‖h z - c‖ < ε := by
  let T : IntermediateField k Ω := (FamilyEquivariance.adjoinedField Z).toSubfield.topologicalClosure.toIntermediateField fun c =>
    (FamilyEquivariance.adjoinedField Z).toSubfield.le_topologicalClosure ((FamilyEquivariance.adjoinedField Z).algebraMap_mem c)
  have hself : ∀ z ∈ FamilyEquivariance.adjoinedField Z, z ∈ T := fun z hz => (FamilyEquivariance.adjoinedField Z).toSubfield.le_topologicalClosure hz
  have hle : FamilyEquivariance.adjoinedField Z ≤ T.comap (h : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro f hf
      exact closure_mono (show (adjoinTuple K a : Set Ω) ⊆ FamilyEquivariance.adjoinedField Z from (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ FamilyEquivariance.adjoinedField Z))
        (LocalHenselization.henselizationOver_subset_closure _ _ (hK f hf))
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (a i) ∈ T
      rw [ha i]
      exact hself _ (gaussTuple_mem_adjoinedField Z i)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (![Y.u] i) ∈ T
      rw [Fin.fin_one_eq_zero i]
      simp only [Matrix.cons_val_zero]
      rw [hu]
      exact hself _ (gaussVariable_mem_adjoinedField Z)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (Z.b i) ∈ T
      rw [hb i]
      exact hself _ (gaussVars_mem_adjoinedField Z i)
  intro z hz ε hε
  have hz' : h z ∈ closure (FamilyEquivariance.adjoinedField Z : Set Ω) := hle hz
  obtain ⟨c, hc, hlt⟩ := Metric.mem_closure_iff.1 hz' ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hlt⟩

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

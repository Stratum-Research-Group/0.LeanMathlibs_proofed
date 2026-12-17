import Desingularization.SemistableReduction.PushedTowers.AdditiveSystemLeadingTerms
import Desingularization.SemistableReduction.StableCharts.AdditiveSystemRelationsOnAdjoinedTuples
import Desingularization.SemistableReduction.StableCharts.AlgHomEqualizer
import Desingularization.SemistableReduction.StableCharts.GenericAtIdentity
import Desingularization.SemistableReduction.StableCharts.GaussTupleOfConjugate
import Desingularization.SemistableReduction.StableCharts.IsometricAlgEquivExtension
open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.AdditiveSystems.GenericSolutions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem toAlgEquiv_symm_mem_henselization (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a)) :
    Φ.g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
  have hmem : f ∈ Φ.g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
    rw [Φ.hens_eq]
    exact hf
  obtain ⟨y, hy, rfl⟩ := hmem
  simpa using hy

theorem toAlgEquiv_mem_henselization (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a)) :
    Φ.g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
  rw [← Φ.hens_eq]
  exact ⟨f, hf, rfl⟩

theorem a_mem_adjoinedField (Z : LaterGaussExtension Y) (i : Fin N) : a i ∈ ConjugationFamilies.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ ConjugationFamilies.adjoinedField Z)
    ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩))

theorem parameter_mem_adjoinedField (Z : LaterGaussExtension Y) : Y.u ∈ ConjugationFamilies.adjoinedField Z := by
  simpa [TowerExtensions.parameterAndGaussVariables] using ConjugationFamilies.variables_mem_adjoinedField Z 0

theorem gaussVariables_mem_adjoinedField (Z : LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ ConjugationFamilies.adjoinedField Z := by
  simpa [TowerExtensions.parameterAndGaussVariables] using ConjugationFamilies.variables_mem_adjoinedField Z i.succ

theorem apply_mem_closure_adjoinedField (Z : LaterGaussExtension Y) (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a))
    (ha : ∀ i, h (a i) = a i) (hu : h Y.u = Y.u) (hb : ∀ i, h (Z.b i) = Z.b i) :
    ∀ z ∈ ConjugationFamilies.adjoinedField Z, ∀ ε : ℝ, 0 < ε → ∃ c ∈ ConjugationFamilies.adjoinedField Z, ‖h z - c‖ < ε := by
  have hmono : Desingularization.henselization (normValuation Ω) (adjoinTuple K a) ⊆ Desingularization.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z) :=
    DominatingCharts.henselization_mono (Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.henselizationIsImmediateIdempotent (w := normValuation Ω)) (le_sup_left.trans le_sup_left)
  have hself : ∀ z ∈ ConjugationFamilies.adjoinedField Z, z ∈ Desingularization.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z) := fun z hz =>
    Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.self_subset_henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z) hz
  have hle : ConjugationFamilies.adjoinedField Z ≤
      (Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z)).comap (h : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro f hf
      exact hmono (hK f hf)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (a i) ∈ Desingularization.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z)
      rw [ha i]
      exact hself _ (a_mem_adjoinedField Z i)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (![Y.u] i) ∈ Desingularization.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z)
      rw [Fin.fin_one_eq_zero i]
      simp only [Matrix.cons_val_zero]
      rw [hu]
      exact hself _ (parameter_mem_adjoinedField Z)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show h (Z.b i) ∈ Desingularization.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z)
      rw [hb i]
      exact hself _ (gaussVariables_mem_adjoinedField Z i)
  intro z hz ε hε
  have hz' : h z ∈ Desingularization.henselization (normValuation Ω) (ConjugationFamilies.adjoinedField Z) := hle hz
  obtain ⟨c, hc, hlt⟩ := hz'.2 ⟨ε, hε.le⟩ (by exact_mod_cast hε)
  refine ⟨c, hc, ?_⟩
  have hlt' : ‖h z - c‖₊ < ⟨ε, hε.le⟩ := hlt
  exact_mod_cast hlt'

end Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.AdditiveSystems.GenericSolutions

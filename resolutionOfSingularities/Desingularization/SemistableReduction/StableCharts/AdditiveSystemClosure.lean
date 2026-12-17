import Desingularization.SemistableReduction.StableCharts.GaussBoundMatrix
import Desingularization.SemistableReduction.StableCharts.NormalizedParameterNorm
import Desingularization.SemistableReduction.StableCharts.DerivationTopologicalClosure
import Desingularization.SemistableReduction.EquivariantFamilies.ParameterGaussTuple
import Desingularization.SemistableReduction.StableCharts.LocalHenselizationClosure
import Desingularization.SemistableReduction.StableCharts.GaussTupleAppend
import Desingularization.SemistableReduction.StableCharts.FourthExtensionMap
import Desingularization.SemistableReduction.StableCharts.HenselizationAutomorphisms
import Desingularization.SemistableReduction.StableCharts.ProductChartRingComparison
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions.GaussBound
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem mem_closure_of_mem_henselization {L : IntermediateField k Ω} {z : Ω} (hz : z ∈ Desingularization.henselization (normValuation Ω) L) :
    z ∈ closure (L : Set Ω) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨c, hc, hlt⟩ := hz.2 ⟨ε, hε.le⟩ (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε)
  refine ⟨c, hc, ?_⟩
  have h : ‖z - c‖₊ < ⟨ε, hε.le⟩ := hlt
  rw [dist_eq_norm]
  exact_mod_cast h

theorem toAlgEquiv_mem_closure (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ adjoinTuple K a) : Φ.g f ∈ closure ((adjoinTuple K a : IntermediateField k Ω) : Set Ω) := by
  refine mem_closure_of_mem_henselization ?_
  have h : Φ.g f ∈ Φ.g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := ⟨f, StableToricRefinement.mem_henselization_of_mem _ f hf, rfl⟩
  rwa [Φ.hens_eq] at h

theorem toAlgEquiv_symm_mem_closure (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ adjoinTuple K a) :
    Φ.g.symm f ∈ closure ((adjoinTuple K a : IntermediateField k Ω) : Set Ω) := by
  refine mem_closure_of_mem_henselization ?_
  have h : f ∈ Φ.g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by rw [Φ.hens_eq]; exact StableToricRefinement.mem_henselization_of_mem _ f hf
  obtain ⟨w, hw, rfl⟩ := h
  rwa [AlgEquiv.symm_apply_apply]

theorem coeff_additiveSystem_mem_adjoinTuple (X : ChartTowerData p K a FF ℓA) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ adjoinTuple K a :=
  ProductChartPushforward.productChartRing_le_adjoinTuple X ((X.ψ_mem t l j i).1)

theorem norm_coeff_additiveSystem_le_one (hB : LargeField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTowerData p K a FF ℓA) (t : Fin n)
    (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) : ‖(X.ψ t l j).coeff i‖ ≤ 1 := by
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have := (Desingularization.SemistableReduction.EquivariantActions.ShiftAction.norm_eq_and_norm_coeff_le_of_isGaussTuple hga).1 i
    rw [this]; simp
  exact norm_le_one_of_mem_productChartRing hB ha X.C₂ _ ((X.ψ_mem t l j i).1)

theorem isGaussTuple_normalizedParameter [CompleteSpace Ω] (Y : PushedEmbedding X) : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹) := by
  have h1 := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_of_append Y.gauss
  have h2 := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_comp_injective h1 (Fin.castAdd_injective X.e X.e)
  have hu : Y.u ∈ adjoinTuple K a ⊔ adjoin k (Set.range ![Y.u]) :=
    (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
  have h3 := PushedEmbedding.isGaussTuple_mul_right h2 (fun _ => (⟨Y.u, hu⟩ : (adjoinTuple K a ⊔ adjoin k (Set.range ![Y.u]) :
    IntermediateField k Ω))⁻¹)
  have h4 := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le le_sup_left h3
  have hu' := (nnnorm_pushedEmbedding_variables Y).1
  convert h4 using 1
  · funext i; simp [normalizedParameter, div_eq_mul_inv]
  · funext i; simp [hu']

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions.GaussBound

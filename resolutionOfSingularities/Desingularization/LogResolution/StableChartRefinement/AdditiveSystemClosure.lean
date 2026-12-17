import Desingularization.LogResolution.StableChartRefinement.GaussBoundMatrix
import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
import Desingularization.LogResolution.StableChartRefinement.DerivationExtensionClosure
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussVariableAdjoin
import Desingularization.LogResolution.StableChartRefinement.CenterRingHenselization
import Desingularization.LogResolution.StableChartRefinement.GaussTupleScaling
import Desingularization.LogResolution.StableChartRefinement.FourthChartPointMap
import Desingularization.LogResolution.StableChartRefinement.TorusActionEqualizer
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinTuple
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

variable [CompleteSpace Ω]

theorem mem_closure_of_mem_henselizationOver {L : IntermediateField k Ω} {z : Ω} (hz : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) :
    z ∈ closure (L : Set Ω) := LocalHenselization.henselizationOver_subset_closure _ L hz

theorem toAlgEquiv_mem_closure_adjoinTuple (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ adjoinTuple K a) : Φ.g f ∈ closure ((adjoinTuple K a : IntermediateField k Ω) : Set Ω) := by
  refine mem_closure_of_mem_henselizationOver (κg := κg) ?_
  have h : Φ.g f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := ⟨f, StableToricRefinement.mem_henselizationOver_of_mem _ f hf, rfl⟩
  rwa [Φ.hens_eq] at h

theorem toAlgEquiv_symm_mem_closure_adjoinTuple (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ adjoinTuple K a) :
    Φ.g.symm f ∈ closure ((adjoinTuple K a : IntermediateField k Ω) : Set Ω) := by
  refine mem_closure_of_mem_henselizationOver (κg := κg) ?_
  have h : f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [Φ.hens_eq]; exact StableToricRefinement.mem_henselizationOver_of_mem _ f hf
  obtain ⟨w, hw, rfl⟩ := h
  rwa [AlgEquiv.symm_apply_apply]

omit [CompleteSpace Ω] in
theorem coeff_additiveSystem_mem_adjoinTuple (X : ChartTower p K a FF ℓA) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ adjoinTuple K a :=
  PushedFamilies.centerSubalgebraAdjoin_le_adjoinTuple X ((X.ψ_mem t l j i).1)

omit [CompleteSpace Ω] in
theorem norm_coeff_additiveSystem_le_one (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTower p K a FF ℓA) (t : Fin n)
    (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) : ‖(X.ψ t l j).coeff i‖ ≤ 1 := by
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have := (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hga).1 i
    rw [this]; simp
  exact norm_le_one_of_mem_centerSubalgebraAdjoin hB ha X.C₂ _ ((X.ψ_mem t l j i).1)

theorem isGaussTuple_normalizedParameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹) := by
  have h1 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_of_append Y.gauss
  have h2 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective h1 (Fin.castAdd_injective X.e X.e)
  have hu : Y.u ∈ adjoinTuple K a ⊔ adjoin k (Set.range ![Y.u]) :=
    (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
  have h3 := PushedPoint.isGaussTuple_mul h2 (fun _ => (⟨Y.u, hu⟩ : (adjoinTuple K a ⊔ adjoin k (Set.range ![Y.u]) :
    IntermediateField k Ω))⁻¹)
  have h4 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono le_sup_left h3
  have hu' := (nnnorm_gaussVariable_scaledParams_familyParams Y).1
  convert h4 using 1
  · funext i; simp [normalizedParameter, div_eq_mul_inv]
  · funext i; simp [hu']

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound

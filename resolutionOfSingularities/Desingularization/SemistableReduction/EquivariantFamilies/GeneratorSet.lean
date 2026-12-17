import Desingularization.SemistableReduction.EquivariantFamilies.PushedGenerators
import Desingularization.SemistableReduction.StableCharts.StableHenselizationExistence
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def generatorSet (Z : LaterGaussExtension Y) (G₁ T : Set Ω) : Set Ω :=
  {y | ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ G₁ ∧ Z.Qb f = y} ∪ Set.range (parameterAndGaussVariables Z) ∪
    Set.range (Fin.append a Y.c) ∪ T

theorem extendedEmbedding_mem_adjoin_generatorSet (Z : LaterGaussExtension Y) {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ Z.A₁) : Z.Qb f ∈ Algebra.adjoin k (generatorSet Z G₁ T) := by
  have hle : Z.A₁ ≤ ((Algebra.adjoin k (generatorSet Z G₁ T)).comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    rw [← hG₁]
    refine Algebra.adjoin_le fun x hx => ?_
    have hxK : x ∈ K := Z.hA₁.1.le_toSubalgebra (hG₁ ▸ Algebra.subset_adjoin hx)
    refine ⟨⟨x, le_adjoinTuple_gaussVariables Z hxK⟩, Algebra.subset_adjoin ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨⟨x, le_adjoinTuple_gaussVariables Z hxK⟩, hx, rfl⟩))
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem variables_mem_adjoin_generatorSet (Z : LaterGaussExtension Y) (G₁ T : Set Ω) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem append_mem_adjoin_generatorSet (Z : LaterGaussExtension Y) (G₁ T : Set Ω) (i : Fin (N + X.e)) :
    Fin.append a Y.c i ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_adjoin_generatorSet_of_mem (Z : LaterGaussExtension Y) (G₁ T : Set Ω) {t : Ω} (ht : t ∈ T) : t ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inr ht)

variable {A : Subalgebra k Ω}

theorem exists_isHenselianFunction_of_mem_generatorSet [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g)
    (hA : ContainsPushedGenerators Y A) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A) (hdA : ∀ i, Fin.append a Y.c i ∈ A)
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁)
    (hTrep : ∀ t ∈ T, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g t) :
    ∀ h ∈ generatorSet Z G₁ T, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g h := by
  rintro h (((⟨f, hf, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ht)
  · have hC : (f : Ω) ∈ X.C₁.R := mem_firstChart_localRing_of_mem_affineModel Z (hG₁ ▸ Algebra.subset_adjoin hf)
    let b : chartSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_localRing X.C₁ hC⟩, hC⟩
    exact ⟨pulledBackFunction hA b, ⟨_, isHenselianFunctionWithResidue_pulledBackFunction Z hA b⟩, (algEquiv_extendedEmbedding_eq_pulledBackFunction Z hA g hg.2.1 b f rfl).symm⟩
  · exact ⟨fun χ => χ ⟨parameterAndGaussVariables Z i, hvA i⟩, ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩, (apply_variables_of_isCompatibleAut Z hg i).symm⟩
  · exact ⟨fun χ => χ ⟨_, hdA i⟩, ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩, (apply_append_eq_of_isCompatibleAut hg i).symm⟩
  · exact hTrep h ht

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall

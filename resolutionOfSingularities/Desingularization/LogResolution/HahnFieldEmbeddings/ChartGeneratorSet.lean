import Desingularization.LogResolution.HahnFieldEmbeddings.LiftedPointChartGenerators
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselizationExistence
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def generatorSet (Z : GaussExtension Y) (G₁ T : Set Ω) : Set Ω :=
  {y | ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ G₁ ∧ Z.Qb f = y} ∪ Set.range (allGaussVars Z) ∪
    Set.range (Fin.append a Y.c) ∪ T

theorem extendedPoint_mem_adjoin_generatorSet (Z : GaussExtension Y) {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ Z.A₁) : Z.Qb f ∈ Algebra.adjoin k (generatorSet Z G₁ T) := by
  have hle : Z.A₁ ≤ ((Algebra.adjoin k (generatorSet Z G₁ T)).comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    rw [← hG₁]
    refine Algebra.adjoin_le fun x hx => ?_
    have hxK : x ∈ K := Z.hA₁.1.le_toSubalgebra (hG₁ ▸ Algebra.subset_adjoin hx)
    refine ⟨⟨x, le_adjoinTuple_gaussVariable_gaussVars Z hxK⟩, Algebra.subset_adjoin ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨⟨x, le_adjoinTuple_gaussVariable_gaussVars Z hxK⟩, hx, rfl⟩))
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem variables_mem_adjoin_generatorSet (Z : GaussExtension Y) (G₁ T : Set Ω) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem append_familyParams_mem_adjoin_generatorSet (Z : GaussExtension Y) (G₁ T : Set Ω) (i : Fin (N + X.e)) :
    Fin.append a Y.c i ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_adjoin_generatorSet_of_mem (Z : GaussExtension Y) (G₁ T : Set Ω) {t : Ω} (ht : t ∈ T) : t ∈ Algebra.adjoin k (generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inr ht)

variable {A : Subalgebra k Ω}

theorem exists_isPresentedFunction_of_mem_generatorSet [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    (hA : ContainsChartGenerators Y A) (hvA : ∀ i, allGaussVars Z i ∈ A) (hdA : ∀ i, Fin.append a Y.c i ∈ A)
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁)
    (hTrep : ∀ t ∈ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t) :
    ∀ h ∈ generatorSet Z G₁ T, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h := by
  rintro h (((⟨f, hf, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ht)
  · have hC : (f : Ω) ∈ X.C₁.R := mem_firstChart_centerRing_of_mem_affineModel Z (hG₁ ▸ Algebra.subset_adjoin hf)
    let b : centerSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₁ hC⟩, hC⟩
    exact ⟨pulledPointFunction hA b, ⟨_, isPresentedFunctionWithResidue_pulledPointFunction Z hA b⟩, (algEquiv_extendedPoint_eq_pulledPointFunction Z hA g hg.2.1 b f rfl).symm⟩
  · exact ⟨fun χ => χ ⟨allGaussVars Z i, hvA i⟩, ⟨_, IsPresentedFunction.const _⟩, (apply_variables_of_isCompatibleAutomorphism Z hg i).symm⟩
  · exact ⟨fun χ => χ ⟨_, hdA i⟩, ⟨_, IsPresentedFunction.const _⟩, (show g (Fin.append a Y.c i) = Fin.append a Y.c i by
      rw [hg.2.1 _ ((le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))]
      exact Y.Θp.apply_param_eq i).symm⟩
  · exact hTrep h ht

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

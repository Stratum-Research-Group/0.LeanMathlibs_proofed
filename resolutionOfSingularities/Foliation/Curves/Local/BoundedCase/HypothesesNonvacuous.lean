import Foliation.Curves.Local.BoundedCase.CaseExponentsPositive

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem isAdmissible_empty (T : BlockTower Ω) : (RequirementRules.empty T).IsAdmissible F :=
  ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => by simp [RequirementRules.empty], fun _ _ e he => by simp [RequirementRules.empty] at he,
    fun _ _ e he => by simp [RequirementRules.empty] at he, fun _ _ => by simp [RequirementRules.empty]⟩

theorem gammaOnlyAtLevelZero_empty (T : BlockTower Ω) : GammaOnlyAtLevelZero (fun _ : ℝ => RequirementRules.empty T) :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

example (hF : F.IsMonomialFrame) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : RestrictsToNonzeroDerivation K D) :
    RestrictsToNonzeroDerivation K (normalise F D) ∧ IsNormalised F (normalise F D) :=
  ⟨restrictsToNonzeroDerivation_normalise hF hD, isNormalised_normalise hF hD⟩

end Foliation.Curves.Local.BoundedCase

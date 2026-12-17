import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
open MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall

section
variable (A : Type u) [CommRing A] (F : Type u) [NormedField F] (I : Ideal A)

def ApproxRingClosedForAllSubrings : Prop :=
  (∀ {g : Subring A} (a : A), IsPresentedFunctionWithResidue g I (fun π : A →+* F => π a) a) ∧
  (∀ {g : Subring A} (f f' : (A →+* F) → F) a b, IsPresentedFunctionWithResidue g I f a → IsPresentedFunctionWithResidue g I f' b →
    IsPresentedFunctionWithResidue g I (fun π => f π + f' π) (a + b) ∧ IsPresentedFunctionWithResidue g I (fun π => f π * f' π) (a * b) ∧
      IsPresentedFunctionWithResidue g I (fun π => - f π) (- a)) ∧
  (∀ {g : Subring A} (f : (A →+* F) → F) a b, IsPresentedFunctionWithResidue g I f a → a - b ∈ I → IsPresentedFunctionWithResidue g I f b) ∧
  (∀ {g : Subring A} (f f' : (A →+* F) → F) a, IsPresentedFunctionWithResidue g I f a → (∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → f' π = f π) → IsPresentedFunctionWithResidue g I f' a) ∧
  (∀ {g : Subring A} (f : (A →+* F) → F) a, IsPresentedFunctionWithResidue g I f a → ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1) ∧
  (∀ {g : Subring A} (f : (A →+* F) → F) a u, IsPresentedFunctionWithResidue g I f a → u * a - 1 ∈ I → IsPresentedFunctionWithResidue g I (fun π => (f π)⁻¹) u)

def HasApproxRootsForAllSubrings : Prop := ∀ {g : Subring A}, PresentedFunctionImplicitRoots A F g I

def ApproxCompatibleForAllSubrings : Prop := ∀ {g : Subring A}, PresentedFunctionComp A F g I
end

theorem IsPresentedFunction.approxRingClosedForAllSubrings {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [IsAlgClosed F] (I : Ideal A) : ApproxRingClosedForAllSubrings A F I :=
  ⟨fun a => IsPresentedFunction.const a, fun _ _ _ _ hf hg => ⟨IsPresentedFunction.add hf hg, IsPresentedFunction.mul hf hg, IsPresentedFunction.neg hf⟩,
    fun _ _ _ hf h => IsPresentedFunction.of_sub_mem hf h, fun _ _ _ hf h => IsPresentedFunction.congr hf h,
    fun _ _ hf π hπ => IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf π hπ, fun _ _ _ hf hu => IsPresentedFunction.inv hf hu⟩

theorem IsPresentedFunction.existsUnique_henselSolution_and_approx : Desingularization.HenselianFunctions.IsTrueForAlgClosedUltrametric.{u} Desingularization.HenselianFunctions.ExistsUniqueHenselSolution ∧ Desingularization.HenselianFunctions.IsTrueForAlgClosedUltrametric.{u} (fun A _ F _ I => ApproxRingClosedForAllSubrings A F I) ∧
    Desingularization.HenselianFunctions.IsTrueForAlgClosedUltrametric.{u} (fun A _ F _ I => HasApproxRootsForAllSubrings A F I) ∧ Desingularization.HenselianFunctions.IsTrueForAlgClosedUltrametric.{u} (fun A _ F _ I => ApproxCompatibleForAllSubrings A F I) :=
  ⟨Desingularization.HenselianFunctions.henselian_function_axioms.1, fun _ _ _ _ _ _ _ I => IsPresentedFunction.approxRingClosedForAllSubrings I, fun _ _ _ _ _ _ _ _ _ => IsPresentedFunction.presentedFunctionImplicitRoots,
    fun _ _ _ _ _ _ _ _ _ => IsPresentedFunction.presentedFunctionComp⟩

end Desingularization.LogResolution.PushedBall

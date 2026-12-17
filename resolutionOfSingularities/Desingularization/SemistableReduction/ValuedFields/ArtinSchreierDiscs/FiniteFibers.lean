import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CharacterPoints
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

lemma evalAt_map {a : Fin j → P} (ha : IsInDomain a) {c : series j P} (hc : IsBounded c) :
    evalAt a (subst w c) = evalAt (fun m => evalAt a (w m)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  rw [hB.subst_eq]
  exact evalAt_comp (isAdmissible_mono hB.isAdmissible hρ0) hρ0 hρ1 hρ hc

theorem exists_point [IsAlgClosed P] {p : ℕ} (hp : 0 < p) (hrad : radical p w) {z : Fin j → P}
    (hz : IsInDomain z) : ∃ a, IsInDomain a ∧ ∀ m, evalAt a (w m) = z m := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal (vanishingIdeal w z) (hB.vanishingIdeal_ne_top hz)
  obtain ⟨χ, -, hχ⟩ := hB.exists_character hz M hIM
  obtain ⟨a, ha, -, hf⟩ := exists_point_of_character hB hp hrad hz χ hχ
  exact ⟨a, ha, hf⟩

lemma vanishingIdeal_le_ker {z a : Fin j → P} (ha : IsInDomain a) (haz : ∀ m, evalAt a (w m) = z m) :
    ∀ x ∈ vanishingIdeal w z, evalHom a ha x = 0 := by
  intro x hx
  have hle : vanishingIdeal w z ≤ RingHom.ker (evalHom a ha) := by
    refine Ideal.span_le.2 fun y hy => ?_
    obtain ⟨c, hc, hyc, hcz⟩ := hy
    change evalAt a (y : series j P) = 0
    rw [hyc, hB.evalAt_map ha hc]
    simp only [haz]
    exact hcz
  exact hle hx

theorem fiber_finite {z : Fin j → P} (hz : IsInDomain z) :
    {a | IsInDomain a ∧ ∀ m, evalAt a (w m) = z m}.Finite := by
  have := hB.finite_quotient hz (vanishingIdeal w z) le_rfl
  let F : {a // IsInDomain a ∧ ∀ m, evalAt a (w m) = z m} → (bounded (Fin j) P ⧸ vanishingIdeal w z →ₐ[P] P) :=
    fun a => Ideal.Quotient.liftₐ (vanishingIdeal w z) (evalHom a.1 a.2.1) (hB.vanishingIdeal_le_ker a.2.1 a.2.2)
  have hF : Function.Injective F := by
    intro a a' h
    apply Subtype.ext
    funext m
    have h2 := congrArg (fun φ => φ (Ideal.Quotient.mk (vanishingIdeal w z) ⟨X m, hasBoundedCoeffs_X m⟩)) h
    simp only [F, Ideal.Quotient.liftₐ_apply] at h2
    change evalAt a.1 (X m) = evalAt a'.1 (X m) at h2
    rwa [eval_X, eval_X] at h2
  exact Set.finite_coe_iff.1 (Finite.of_injective F hF)

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

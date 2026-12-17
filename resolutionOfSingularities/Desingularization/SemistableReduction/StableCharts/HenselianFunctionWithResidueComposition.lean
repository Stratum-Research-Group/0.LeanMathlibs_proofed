import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.UnitBallProductChart
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
namespace BallPointLevels
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem apply_comp_eq_of_isHenselianFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    {A : Type u} [CommRing A] (I : Ideal A) (F : (A →+* Ω) → Ω) (a₀ : A) (hF : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I F a₀)
    {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C.R)
    (ρ : A →+* S) (hρ : Desingularization.HenselianFunctions.IsAdmissible I ((S.val : S →+* Ω).comp ρ))
    (σ : S →ₐ[k] Ω) (hσ : ∀ f : S, ‖σ f - f‖ < 1) :
    ∃ h : F ((S.val : S →+* Ω).comp ρ) ∈ S, F ((σ : S →+* Ω).comp ρ) = σ ⟨_, h⟩ := by
  classical
  obtain ⟨p, z, hz, hF'⟩ := hF
  set ρ' : A →+* Ω := (S.val : S →+* Ω).comp ρ with hρ'
  have hval : ∀ x : S, (S.val : S →+* Ω) x = (x : Ω) := fun _ => rfl
  have hmem : ∀ x, x ∈ localHenselization (normValuation Ω) C.R → x ∈ S := fun x hx => by
    rw [← SetLike.mem_coe, hS]; exact hx
  have hSl : ∀ x : S, (x : Ω) ∈ localHenselization (normValuation Ω) C.R := fun x => by rw [← hS]; exact x.2
  let sol : (A →+* Ω) → Fin p.m → Ω := fun π =>
    if h : Desingularization.HenselianFunctions.IsAdmissible I π then (Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π h).exists.choose else fun _ => 0
  have hsol : ∀ π (h : Desingularization.HenselianFunctions.IsAdmissible I π), p.IsHenselSolution π (sol π) := fun π h => by
    simp only [sol, dif_pos h]; exact (Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π h).exists.choose_spec
  have hsolu : ∀ π (h : Desingularization.HenselianFunctions.IsAdmissible I π) y, p.IsHenselSolution π y → sol π = y := fun π h y hy =>
    (Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π h).unique (hsol π h) hy
  have hGl : ∀ l, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => sol π l) (p.y₀ l) := fun l =>
    ⟨p, X l, by simp, fun π h y hy => by show sol π l = _; rw [hsolu π h y hy, eval₂_X]⟩
  set y := sol ρ' with hydef
  have hy : p.IsHenselSolution ρ' y := hsol ρ' hρ
  have hyS : ∀ l, y l ∈ S := fun l =>
    hmem _ ((henselianValuesMemHenselization_of_isAlgClosed hw) L C A I _ _ ρ' (hGl l) (fun a => hSl (ρ a)) hρ.2).1
  let yS : Fin p.m → S := fun l => ⟨y l, hyS l⟩
  have hcoe : ∀ q : MvPolynomial (Fin p.m) A, ((eval₂ ρ yS q : S) : Ω) = eval₂ ρ' y q := fun q => by
    rw [← hval, eval₂_comp_left]; rfl
  have hFρ : F ρ' = ((eval₂ ρ yS z : S) : Ω) := by rw [hF' ρ' hρ y hy, hcoe]
  refine ⟨by rw [hFρ]; exact (eval₂ ρ yS z).2, ?_⟩
  have e : (⟨F ρ', by rw [hFρ]; exact (eval₂ ρ yS z).2⟩ : S) = eval₂ ρ yS z := Subtype.ext hFρ
  rw [e]
  have hadm : Desingularization.HenselianFunctions.IsAdmissible I ((σ : S →+* Ω).comp ρ) := by
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · exact norm_le_one_of_norm_sub_lt_one (hρ.1 a) (hσ (ρ a))
    · have e2 : (σ (ρ a) : Ω) = (σ (ρ a) - (ρ a : Ω)) + (ρ a : Ω) := by ring
      show ‖σ (ρ a)‖ < 1
      rw [e2]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hσ (ρ a)) (hρ.2 a ha))
  have hsolσ : p.IsHenselSolution ((σ : S →+* Ω).comp ρ) (fun l => σ (yS l)) := by
    refine ⟨fun i => ?_, fun l => ?_⟩
    · have h0 : eval₂ ρ yS (p.G i) = 0 := Subtype.ext (by rw [hcoe]; exact hy.1 i)
      have := eval₂_comp_left (σ : S →+* Ω) ρ yS (p.G i)
      rw [h0, map_zero] at this
      exact this.symm
    · have e3 : σ (yS l) - ((σ : S →+* Ω).comp ρ) (p.y₀ l) =
          (σ (yS l) - (yS l : Ω)) + ((y l - ρ' (p.y₀ l)) + ((ρ (p.y₀ l) : Ω) - σ (ρ (p.y₀ l)))) := by
        have h1 : (S.val (ρ (p.y₀ l)) : Ω) = ρ (p.y₀ l) := rfl
        have h2 : ((yS l : S) : Ω) = y l := rfl
        simp only [RingHom.comp_apply, RingHom.coe_coe, hρ']; rw [h1, h2]; ring
      rw [e3]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hσ _) ?_)
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hy.2 l) ?_)
      rw [norm_sub_rev]; exact hσ _
  rw [hF' _ hadm _ hsolσ]
  exact (eval₂_comp_left (σ : S →+* Ω) ρ yS z).symm

end BallPointLevels
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

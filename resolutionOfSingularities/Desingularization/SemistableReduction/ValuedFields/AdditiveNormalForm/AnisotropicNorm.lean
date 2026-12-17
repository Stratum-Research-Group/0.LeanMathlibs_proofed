import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundOfBound
open Finset Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem anisotropicNorm_exists {p : ℕ} [Fact p.Prime] : IsAnisotropicNorm.{u} p := by
  intro κ _ _ j r u d α hu ha E _ _ φ e b hφ hob y l₀
  have : CharP E p := charP_of_injective_ringHom φ.injective p
  have hN : AnisotropicForm.UltrametricNorm (fun x : E => ‖x‖) :=
    ⟨norm_nonneg, norm_zero, norm_one, IsUltrametricDist.norm_add_le_max, norm_mul⟩
  have hφ' : ∀ c, ‖φ c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hφ c hc).le
  obtain ⟨hexp, hon⟩ := hob
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hw := (hon 0 (fun _ => ⟨0, hp0⟩)).2
  refine AnisotropicForm.isWound_of_bound φ hN hφ' hu b hexp (fun a Q => (hon a Q).1) hw (∑ l, d l) (Fin r) Unit d
    (fun l _ => α l (d l)) (fun l => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
    (fun x hx => ha x (hx ())) y _ (norm_nonneg _) (fun _ => le_rfl) l₀

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

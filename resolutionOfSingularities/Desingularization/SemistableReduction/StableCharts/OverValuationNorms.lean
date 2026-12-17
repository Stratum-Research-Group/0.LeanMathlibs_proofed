import Desingularization.SemistableReduction.StableCharts.WordRelations
import Desingularization.SemistableReduction.EquivariantFamilies.ActionExtension
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleBasic
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isPointOverValuation_of_norm_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    IsPointOverValuation (Desingularization.restrict (normValuation Ω) L) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem isOverValuation_of_norm_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    IsOverValuation (normValuation Ω) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem adjoinTuple_algHom_ext {P Q : adjoinTuple K a →ₐ[k] Ω} (hK : ∀ f : K, P (inclusionAdjoin K a f) = Q (inclusionAdjoin K a f))
    (ha : ∀ i, P ⟨a i, apply_mem_adjoinTuple K a i⟩ = Q ⟨a i, apply_mem_adjoinTuple K a i⟩) : P = Q :=
  algHom_ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) le_rfl hK ha

theorem val_comp_inclusionAdjoin : (adjoinTuple K a).val.comp (inclusionAdjoin K a) = K.val := by
  ext x; rfl

theorem norm_eq_of_close_isometric_of_eq_on_tuple (hG : IsGaussTuple (normValuation Ω) K.val a 1) {P Q : adjoinTuple K a →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (hK : ∀ f : K, f ≠ 0 → ‖Q (inclusionAdjoin K a f) - P (inclusionAdjoin K a f)‖ < ‖P (inclusionAdjoin K a f)‖)
    (ha : ∀ i, Q ⟨a i, apply_mem_adjoinTuple K a i⟩ = P ⟨a i, apply_mem_adjoinTuple K a i⟩) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.AbsorbingWords.SameGraded (P.comp (inclusionAdjoin K a)) (Q.comp (inclusionAdjoin K a)) := fun f hf => hK f hf
  have hGP := isGaussTuple_comp_isometry (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) hG P hP
  have hGQ := isGaussTuple_of_sameGraded hsg hGP
  have hφ : ∀ x : K, ‖(Q.comp (inclusionAdjoin K a)) x‖ = ‖(x : Ω)‖ := fun x => by
    rw [hsg.norm_eq x]; exact hP _
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) le_rfl
    (fun _ => by simp) hG hφ hGQ
  have e : ψ = Q := adjoinTuple_algHom_ext (fun f => h1 f) (fun i => by rw [h2, ha])
  rw [← e]; exact h3

theorem exists_isometric_algEquiv_extending (hB : LargeField k Ω) (hK : Algebra.EssFiniteType k K) {P : adjoinTuple K a →ₐ[k] Ω}
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinTuple K a, j f = P f :=
  hB.ext (adjoinTuple K a) (trdeg_adjoinTuple_finite K a hK) P hP

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation

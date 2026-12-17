import Desingularization.SemistableReduction.LevelSubgroups.IsometricDeckExtensions
import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {j : ℕ}

lemma norm_le_one_of_orthoPB [Fact p.Prime] {u : Fin j → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : Fin j) : ‖u m‖ ≤ 1 :=
  (hu.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

lemma norm_add_le_max (x y : E) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

lemma norm_sub_le_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_apply_sub_le_iSup_mul_norm [Fact p.Prime] [CharP E p] [CompleteSpace E] (hU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p)
    (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (u : Fin j → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (φ : E →+* E) {c : ℝ} (hc : c < 1)
    (hφ : ∀ x, ‖φ x - x‖ ≤ c * ‖x‖) (x : E) :
    ‖φ x - x‖ ≤ (⨆ m, ‖φ (u m) - u m‖) * ‖x‖ := by
  set c₀ := max c 0 with hc₀
  have hc₀1 : c₀ < 1 := max_lt hc (by norm_num)
  have hc₀0 : 0 ≤ c₀ := le_max_right _ _
  have hφ' : ∀ x, ‖φ x - x‖ ≤ c₀ * ‖x‖ := fun x =>
    (hφ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set D := ⨆ m, ‖φ (u m) - u m‖ with hD
  have hzm : ∀ m, ‖φ (u m) - u m‖ ≤ D := fun m =>
    le_ciSup (f := fun m => ‖φ (u m) - u m‖) (Finite.bddAbove_range _) m
  have hD0 : 0 ≤ D := Real.iSup_nonneg fun _ => norm_nonneg _
  have hDc : D ≤ c₀ := Real.iSup_le (fun m => (hφ' (u m)).trans
    (by simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_orthoPB hu m) hc₀0)) hc₀0
  have hD1 : D < 1 := lt_of_le_of_lt hDc hc₀1
  obtain ⟨T, hTT, -⟩ := hT E (Fin j) u hu
  obtain ⟨φ'', h1, h2, -⟩ :=
    (hU E (Fin j) u hu E (RingHom.id E) (fun x => le_rfl)).2 inferInstance T hTT
      (fun m => φ (u m) - u m) D hD0 hD1 hzm
  have hn : ∀ x, ‖φ'' x‖ ≤ ‖x‖ := fun x => by
    have : φ'' x = (φ'' x - x) + x := by ring
    rw [this]
    refine (norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    have := h2 x
    simp only [RingHom.id_apply] at this
    exact this.trans (by nlinarith [norm_nonneg x])
  have heq : φ = φ'' := (hU E (Fin j) u hu E φ'' hn).1 φ c₀ hc₀1 (fun x => by
      have e : φ x - φ'' x = (φ x - x) - (φ'' x - x) := by ring
      rw [e]
      refine (norm_sub_le_max _ _).trans (max_le (hφ' x) ?_)
      have := h2 x
      simp only [RingHom.id_apply] at this
      exact this.trans (mul_le_mul_of_nonneg_right hDc (norm_nonneg _)))
    (fun m => by simp [h1 m])
  have := h2 x
  simp only [RingHom.id_apply] at this
  rw [heq]; exact this

theorem iSup_norm_apply_sub_le_iSup_of_orthoPB [Fact p.Prime] [CharP E p] [CompleteSpace E] (hU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p)
    (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (u u' : Fin j → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hu' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u')
    (φ : E →+* E) {c : ℝ} (hc : c < 1) (hφ : ∀ x, ‖φ x - x‖ ≤ c * ‖x‖) :
    (⨆ m, ‖φ (u' m) - u' m‖) ≤ ⨆ m, ‖φ (u m) - u m‖ := by
  have hD0 : 0 ≤ ⨆ m, ‖φ (u m) - u m‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun m => (norm_apply_sub_le_iSup_mul_norm hU hT u hu φ hc hφ (u' m)).trans ?_) hD0
  simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_orthoPB hu' m) hD0

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction

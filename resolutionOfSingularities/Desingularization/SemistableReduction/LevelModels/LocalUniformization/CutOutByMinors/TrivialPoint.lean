import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
universe u

namespace TorusPresentationChart
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def trivialPoint (L : Type u) [Field L] [Algebra k L] : SeminormPoint vk L := by
  classical
  exact
  { R := ⊤
    v := fun x => if x = 0 then 0 else 1
    junk := fun x hx => absurd Algebra.mem_top hx
    nonneg := fun x => by split_ifs <;> norm_num
    one := by simp
    mul := fun x _ y _ => by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    add := fun x _ y _ => by
      by_cases hxy : x + y = 0
      · simp only [hxy, if_true]; split_ifs <;> norm_num
      · rw [if_neg hxy]
        by_cases hx : x = 0
        · subst hx; simp at hxy; simp [hxy]
        · simp [hx]
    triv := Or.inr fun c hc => if_neg ((map_ne_zero (algebraMap k L)).2 hc)
    supp := fun x _ => by
      constructor
      · intro h hu; split_ifs at h with hx
        · exact hu.2.1 hx
        · norm_num at h
      · intro h; split_ifs with hx
        · rfl
        · exact absurd ⟨Algebra.mem_top, hx, Algebra.mem_top⟩ h }

theorem isPurelyTranscendentalBy_map_snocCoords (hG : GaussExtensionProperties vk) {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {i : K →ₐ[k] K'} {u : K'}
    (hV₀ : IsPurelyTranscendentalBy K₀.val χ) (hV : IsPurelyTranscendentalBy i ![u]) : IsPurelyTranscendentalBy (K₀.map i).val (snocCoords i χ u) := by
  have h := (hG.trans (c'' := fun _ => (1 : ℝ)) (η := trivialPoint (k := k) K₀) (η' := trivialPoint (k := k) K) (η'' := trivialPoint (k := k) K') finSumFinEquiv hV₀ hV (v'' := snocCoords i χ u)
    (fun a => by show snocCoords i χ u (Fin.castSucc a) = _; simp) (fun a => by fin_cases a; show snocCoords i χ u (Fin.last j) = _; simp) (fun _ => one_pos)).1
  have hR : Set.range (i.comp K₀.val) = Set.range (K₀.map i).val := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨i y, (IntermediateField.mem_map _).2 ⟨y, y.2, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, hy⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
      exact ⟨⟨z, hz⟩, rfl⟩
  have hF : (i.comp K₀.val).fieldRange = (K₀.map i).val.fieldRange :=
    SetLike.coe_injective (by rw [AlgHom.coe_fieldRange, AlgHom.coe_fieldRange, hR])
  obtain ⟨h1, h2⟩ := h
  rw [hF] at h1
  rw [hR] at h2
  exact ⟨h1, h2⟩

theorem trdeg_map {K₀ : IntermediateField k K} (i : K →ₐ[k] K') :
    Algebra.trdeg k (K₀.map i) = Algebra.trdeg k K₀ :=
  (IntermediateField.equivMap K₀ i).trdeg_eq.symm

end
end TorusPresentationChart

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

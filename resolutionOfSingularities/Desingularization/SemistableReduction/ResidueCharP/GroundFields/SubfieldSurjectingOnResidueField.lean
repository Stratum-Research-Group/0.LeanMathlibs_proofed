import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.ValuedAlgClosure
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.RootApproximation
noncomputable section
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u

theorem exists_subfield_surjecting_on_residueField : ExistsSubfieldSurjectingOnResidueField.{u} := by
  intro Eb _ _ v F₀ π hπF hπ0 hπ1 halg hdisc
  classical
  have hr0 : 0 < v π := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hπ0)
  let S : Set (Subfield Eb) := {E | F₀ ≤ E ∧ ∀ x ∈ E, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n}
  obtain ⟨E₀, -, hmax⟩ := zorn_le_nonempty₀ S (by
    intro c hc hch y hy
    refine ⟨sSup c, ⟨(hc hy).1.trans (le_sSup hy), ?_⟩, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨E, hE, hxE⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).mp hx
    exact (hc hE).2 x hxE hx0) F₀ ⟨le_rfl, hdisc⟩
  obtain ⟨hF, hP⟩ := hmax.prop
  refine ⟨E₀, hF, ?_, ?_⟩
  · intro x hx hx1
    by_cases hx0 : x = 0
    · exact ⟨0, E₀.zero_mem, by simp, by simp [hx0]⟩
    · obtain ⟨n, hn⟩ := hP x hx hx0
      have hn1 : 0 < n := by
        rw [hn] at hx1; exact (zpow_lt_one_iff_right_of_lt_one₀ hr0 hπ1).mp hx1
      refine ⟨π⁻¹ * x, E₀.mul_mem (E₀.inv_mem (hF hπF)) hx, ?_, ?_⟩
      · rw [map_mul, map_inv₀, hn, ← zpow_neg_one, ← zpow_add₀ hr0.ne']
        exact (zpow_le_one_iff_right_of_lt_one₀ hr0 hπ1).mpr (by omega)
      · rw [mul_inv_cancel_left₀ hπ0]
  · intro x hx
    have halg' : IsAlgebraic E₀ x := by
      obtain ⟨p, hp0, hpx⟩ := halg x
      refine ⟨p.map (Subfield.inclusion hF), (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hp0, ?_⟩
      rw [aeval_def, eval₂_map]
      exact hpx
    obtain ⟨a, hxa, hPa⟩ := exists_near_valuation_aeval_eq_zpow (K := E₀) (L := Eb) (v := v) (v π)
      (fun c hc => hP c c.2 (by simpa using hc)) hx halg'
    let E₁ : Subfield Eb := (IntermediateField.adjoin E₀ {a}).toSubfield
    have h01 : E₀ ≤ E₁ := fun c hc => (IntermediateField.adjoin E₀ {a}).algebraMap_mem ⟨c, hc⟩
    have hE₁ : E₁ ∈ S := by
      refine ⟨hF.trans h01, ?_⟩
      intro y hy hy0
      obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_simple_iff E₀ y).mp hy
      have hp : aeval a p ≠ 0 := by
        intro h; rw [h, zero_div] at e; exact hy0 e
      have hq : aeval a q ≠ 0 := by
        intro h; rw [h, div_zero] at e; exact hy0 e
      obtain ⟨n, hn⟩ := hPa p hp
      obtain ⟨m, hm⟩ := hPa q hq
      exact ⟨n - m, by rw [e, map_div₀, hn, hm, zpow_sub₀ hr0.ne']⟩
    exact ⟨a, hmax.le_of_ge hE₁ h01 (IntermediateField.mem_adjoin_simple_self E₀ a), hxa⟩

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure

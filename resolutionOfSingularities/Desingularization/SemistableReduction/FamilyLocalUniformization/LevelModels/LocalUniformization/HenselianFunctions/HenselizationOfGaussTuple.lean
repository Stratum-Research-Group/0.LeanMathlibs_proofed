import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PointCompFamilyExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem mem_of_mem_henselization_of_isGaussTuple {L : IntermediateField k Ω} {u : Ω} {ru : ℝ≥0} (hru : 0 < ru)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val ![u] ![ru]) {z : Ω} (hz : z ∈ L ⊔ adjoin k (range ![u]))
    (hzh : z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) : z ∈ L := by
  classical
  let E := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.henselizationField (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L
  have hLE : L ≤ E := fun x hx => Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L hx
  have hGE : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) E.val ![u] ![ru] := by
    refine Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_dense hG fun y hy ε hε => ?_
    obtain ⟨c, hc, hlt⟩ := ((Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.mem_henselization_iff (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L).1 hy).2 ⟨ε, hε.le⟩ hε
    refine ⟨c, hc, ?_⟩
    have := (NNReal.coe_lt_coe.2 hlt)
    simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation, NormedField.valuation_apply, coe_nnnorm] at this
    exact this
  let M : IntermediateField k Ω := L ⊔ adjoin k (range ![u])
  have hM2 : ∀ i, (![u] : Fin 1 → Ω) i ∈ M := fun i => (le_sup_right : adjoin k (range ![u]) ≤ M)
    (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨P, R, hPR⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.exists_eq_evalTupleHom_div (le_sup_left : L ≤ M) hM2 le_rfl ⟨z, hz⟩
  have hv := congrArg Subtype.val hPR
  simp only [IntermediateField.coe_div, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.coe_evalTupleHom] at hv
  by_cases hR : eval₂ (L.val : L →+* Ω) ![u] R = 0
  · rw [hR, div_zero] at hv
    rw [hv]
    exact zero_mem L
  have hinj := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂Hom_injective_of_isGaussTuple hGE (fun i => by fin_cases i; simpa using hru)
  let ι : L →+* E := ((IntermediateField.inclusion hLE : L →ₐ[k] E) : L →+* E)
  have hι : (E.val : E →+* Ω).comp ι = (L.val : L →+* Ω) := by ext; rfl
  have key : MvPolynomial.map ι P = C ⟨z, hzh⟩ * MvPolynomial.map ι R := by
    apply hinj
    simp only [coe_eval₂Hom, eval₂_map, eval₂_mul, eval₂_C, hι]
    show _ = z * _
    rw [hv, div_mul_cancel₀ _ hR]
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact hR (by simp)
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hR0
  have hc := congrArg (fun q => ((q.coeff d : E) : Ω)) key
  simp only [coeff_map, coeff_C_mul] at hc
  change ((P.coeff d : L) : Ω) = z * ((R.coeff d : L) : Ω) at hc
  have hd' : ((R.coeff d : L) : Ω) ≠ 0 := fun h0 => hd (Subtype.ext h0)
  have : z = ((P.coeff d : L) : Ω) / ((R.coeff d : L) : Ω) := by
    rw [hc, mul_div_cancel_right₀ _ hd']
  rw [this]
  exact L.div_mem (P.coeff d).2 (R.coeff d).2

theorem exists_eq_div_ring_sup_adjoin_of_mem_adjoinParams {K : IntermediateField k Ω} {N : ℕ} (a : Fin N → Ω) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) :
    ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a, ∃ y ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a), ∃ z ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a),
      z ≠ 0 ∧ x = y / z := by
  classical
  let B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a)
  let F' : IntermediateField k Ω :=
    { carrier := {x | ∃ y ∈ B', ∃ z ∈ B', z ≠ 0 ∧ x = y / z}
      mul_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * y', mul_mem hy hy', z * z', mul_mem hz hz', mul_ne_zero hz0 hz0',
          by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * z' + z * y', add_mem (mul_mem hy hz') (mul_mem hz hy'), z * z', mul_mem hz hz',
          mul_ne_zero hz0 hz0', by rw [div_add_div _ _ hz0 hz0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => by
        by_cases hc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c) ≤ 1
        · exact ⟨algebraMap k Ω c, (B').algebraMap_mem (⟨c, hc⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)), 1,
            one_mem _, one_ne_zero, by simp⟩
        · have hc' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c⁻¹) ≤ 1 := by
            rw [map_inv₀, map_inv₀]
            exact inv_le_one_of_one_le₀ (not_le.1 hc).le
          have hc0 : algebraMap k Ω c⁻¹ ≠ 0 := by
            intro h0
            apply hc
            rw [map_inv₀, inv_eq_zero] at h0
            rw [h0, map_zero]
            exact zero_le_one
          exact ⟨1, one_mem _, algebraMap k Ω c⁻¹,
            (B').algebraMap_mem (⟨c⁻¹, hc'⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)), hc0, by
            rw [map_inv₀, one_div, inv_inv]⟩
      inv_mem' := by
        rintro _ ⟨y, hy, z, hz, hz0, rfl⟩
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hy0]⟩
        · exact ⟨z, hz, y, hy, hy0, by rw [inv_div]⟩ }
  have hK : K ≤ F' := by
    intro x hx
    obtain ⟨B, hB, hR⟩ := C.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
    have hBR : ∀ y ∈ B, y ∈ B' := fun y hy => (le_sup_left : C.R ≤ B') (by
      rw [← SetLike.mem_coe, hR]
      exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
    · exact ⟨g, hBR g hg, h, hBR h hh, h0, rfl⟩
  have ha : adjoin k (range a) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ B')
      (Algebra.subset_adjoin ⟨i, rfl⟩), 1, one_mem _, one_ne_zero, by simp⟩
  intro x hx
  exact sup_le hK ha hx

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies

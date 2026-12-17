import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationRestrictSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NonunitValuationBoundSpan
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangeSubalgebraMonotone
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem nonunitNormBoundOverForm : NonunitNormBoundOverForm.{u} := by
  intro kk _ g K _ _ L A p hA hp hch w hw
  set R := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
  have := isNoetherianRing_restrictSubalgebra L A hA hch
  set q : Ideal (L.restrictSubalgebra A) := p.comap (L.restrictSubalgebraHom A)
  obtain ⟨m, s, hs⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp (IsNoetherian.noetherian q)
  have hsq : ∀ i, s i ∈ q := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  have hpn : ∀ a : A, a ∈ p → (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun a ha =>
    mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase hp (mem_localizationAt_of_mem_rankOneBase p a.2) (b := 1) (Ideal.ne_top_iff_one p |>.1 hp.ne_top) ha (by simp)
  have hnon : ∀ y : L.FormField, L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R → y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := fun y hy =>
    ⟨hy.1, fun ⟨_, hy0, hi⟩ => hy.2 ⟨hy.1, fun h0 => hy0 (by rwa [map_eq_zero] at h0), by
      have : L.incl y⁻¹ ∈ R := hi
      rwa [map_inv₀] at this⟩⟩
  refine L.exists_lt_one_forall_nonunitsIn_le_of_span R w hw (gs := fun i => (s i : L.FormField)) (fun i => hnon _ (hpn _ (hsq i))) ?_
  intro x hx
  obtain ⟨a, d, hdA, haA, hdp, hxd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp hx.1
  have hap : (⟨L.incl a, haA⟩ : A) ∈ p := by
    by_contra hna
    apply hx.2
    have ha0 : L.incl a ≠ 0 := fun h0 => hna (by
      have : (⟨L.incl a, haA⟩ : A) = 0 := Subtype.ext h0
      rw [this]; exact p.zero_mem)
    have hd0 : L.incl d ≠ 0 := fun h0 => hdp (by
      have : (⟨L.incl d, hdA⟩ : A) = 0 := Subtype.ext h0
      rw [this]; exact p.zero_mem)
    refine ⟨hx.1, fun h0 => ?_, ?_⟩
    · apply ha0; rw [← hxd, h0, zero_mul, map_zero]
    · show L.incl x⁻¹ ∈ R
      have hxe : x⁻¹ = d * a⁻¹ := by
        rw [← hxd, mul_inv, mul_comm d, mul_assoc, inv_mul_cancel₀ (fun h => hd0 (by rw [h, map_zero])), mul_one]
      rw [hxe, map_mul, map_inv₀]
      exact R.mul_mem (mem_localizationAt_of_mem_rankOneBase p hdA) (inv_mem_localizationAt_rankOneBase (b := ⟨L.incl a, haA⟩) hna)
  have haq : (⟨a, haA⟩ : L.restrictSubalgebra A) ∈ q := hap
  rw [← hs] at haq
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (L.restrictSubalgebra A)).mp haq
  have hd0 : d ≠ 0 := fun h => hdp (by
    have : (⟨L.incl d, hdA⟩ : A) = 0 := Subtype.ext (by show L.incl d = 0; rw [h, map_zero])
    rw [this]; exact p.zero_mem)
  refine ⟨fun i => (c i : L.FormField) * d⁻¹, fun i => ?_, ?_⟩
  · show L.incl ((c i : L.FormField) * d⁻¹) ∈ R
    rw [map_mul, map_inv₀]
    exact R.mul_mem (mem_localizationAt_of_mem_rankOneBase p (c i).2) (inv_mem_localizationAt_rankOneBase (b := ⟨L.incl d, hdA⟩) hdp)
  · have hx' : x = a * d⁻¹ := by rw [← hxd, mul_assoc, mul_inv_cancel₀ hd0, mul_one]
    have ha' : a = ∑ i, (c i : L.FormField) * (s i : L.FormField) := by
      have := congrArg Subtype.val hc
      simpa [AddSubmonoidClass.coe_finsetSum, smul_eq_mul] using this.symm
    rw [hx', ha', Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

end Desingularization.SemistableReduction.LevelIdeals

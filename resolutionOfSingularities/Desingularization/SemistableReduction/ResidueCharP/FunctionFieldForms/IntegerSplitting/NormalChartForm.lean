import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.ResiduallyAdaptedCoordinates
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem formNormalOfNormalChartOverSubfield : FormNormalOfNormalChartOverSubfield.{u} := by
  intro kk _ g B K _ _ L A hA hN
  have hroot : ∀ (b : K) (m : ℕ), 0 < m → ∀ c : g.Eb, g.vE c < 1 →
      b ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c} →
      ∃ c' : g.Eb, g.vE c' < 1 ∧ ∃ a' ∈ A, b = algebraMap g.Eb K c' * a' := by
    intro b m hm c hc hbm
    have hbm' : b ^ m ∈ Submodule.span A {algebraMap g.Eb K c} := hbm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hbm'
    haveI : IsAlgClosed g.Eb := g.ground.1
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hm
    have hv : g.vE c' < 1 := by
      by_contra hcon
      push_neg at hcon
      have h1 : 1 ≤ g.vE c' ^ m := one_le_pow₀ hcon
      rw [← map_pow, hc'] at h1
      exact absurd hc (not_lt.mpr h1)
    by_cases h0 : c' = 0
    · refine ⟨0, by simp, 0, A.zero_mem, ?_⟩
      have hc0 : c = 0 := by rw [← hc', h0, zero_pow hm.ne']
      rw [hc0, map_zero, smul_zero] at hr
      simpa using (pow_eq_zero_iff hm.ne').mp hr.symm
    · have hne : algebraMap g.Eb K c' ≠ 0 := (map_ne_zero _).mpr h0
      have hr' : (r : K) * algebraMap g.Eb K c' ^ m = b ^ m := by
        rw [← map_pow, hc']; exact hr
      refine ⟨c', hv, (algebraMap g.Eb K c')⁻¹ * b, hN _ ?_, by rw [mul_inv_cancel_left₀ hne]⟩
      refine ⟨Polynomial.X ^ m - Polynomial.C r, Polynomial.monic_X_pow_sub_C r hm.ne', ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      show ((algebraMap g.Eb K c')⁻¹ * b) ^ m - (r : K) = 0
      rw [mul_pow, ← hr', inv_pow, mul_comm (r : K),
        inv_mul_cancel_left₀ (pow_ne_zero m hne), sub_self]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    show L.incl y ∈ A
    apply hN
    obtain ⟨P, hPm, hP⟩ := hy
    refine ⟨P.map (L.restrictSubalgebraHom A), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap A K).comp (L.restrictSubalgebraHom A) =
        L.incl.comp (algebraMap (L.restrictSubalgebra A) L.FormField) := RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  · rintro b m _ hm ⟨c, hc, hbm⟩
    obtain ⟨c', hv, a', ha', hb⟩ := hroot b m hm c hc hbm
    refine ⟨c', hv, ?_⟩
    show b ∈ Submodule.span A {algebraMap g.Eb K c'}
    refine Submodule.mem_span_singleton.mpr ⟨⟨a', ha'⟩, ?_⟩
    rw [hb, mul_comm]; rfl
  · intro y m hy hm hym
    have hym' : y ^ m ∈ Submodule.span (L.restrictSubalgebra A) {L.uniformizerForm} := hym
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hym'
    have h1 : L.incl y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K L.ϖ} := by
      show L.incl y ^ m ∈ Submodule.span A {algebraMap g.Eb K L.ϖ}
      refine Submodule.mem_span_singleton.mpr ⟨L.restrictSubalgebraHom A r, ?_⟩
      rw [← map_pow, ← hr, ← L.inclusion_uniformizerForm]
      show L.incl (r : L.FormField) * L.incl L.uniformizerForm = L.incl ((r : L.FormField) * L.uniformizerForm)
      rw [map_mul]
    obtain ⟨c', hv, a', ha', hb⟩ := hroot (L.incl y) m hm L.ϖ L.lt h1
    obtain ⟨n, c, u, hc, hu, hrep⟩ := exists_sum_restrictSet_of_mem hA (isIdealDefinedOverForm_self L A) (x := a') ha'
    have hlt : ∀ p, g.vE (c' * c p) < 1 := fun p => by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hc p)) hv
    have hy2 : L.incl y = ∑ p, algebraMap g.Eb K (c' * c p) * L.incl (u p) := by
      rw [hb, hrep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, mul_assoc]
    obtain ⟨b, _, hbp, hyb⟩ := exists_sum_integerImage_of_inclusion_eq_sum L (fun p => c' * c p) (fun p => (hlt p).le) u y hy2
    choose b' hb'O hb' using fun p => hbp p (hlt p)
    show y ∈ Submodule.span (L.restrictSubalgebra A) {L.uniformizerForm}
    have hmem : ∑ p, b' p * u p ∈ L.restrictSubalgebra A :=
      sum_mem fun p _ => mul_mem (integerImage_subset_restrictSubalgebra L A (hb'O p)) (hu p)
    refine Submodule.mem_span_singleton.mpr ⟨⟨_, hmem⟩, ?_⟩
    show (∑ p, b' p * u p) * L.uniformizerForm = y
    rw [hyb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hb' p]; ring

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealFormVerticalPoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.QuotientPowUniformizer
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinSingleton
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K)

theorem FunctionFieldForm.isIdealDefinedOverForm_inter_of_pow_uniformizer_mem (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (hK : QuotientPowUniformizerEqForm.{u})
    (R R' : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hV' : IsVertical g R') (hP : IsPointDefinedOverForm L R) (hP' : IsPointDefinedOverForm L R')
    (hRR' : R ≤ R') (I' : Set K) (n : ℕ) (hI'R : I' ⊆ R') (hI' : IsIdealDefinedOverForm L R' I')
    (hpi : algebraMap g.Eb K (L.ϖ ^ n) ∈ I') : IsIdealDefinedOverForm L R (I' ∩ R) := by
  have hw : L.incl (L.uniformizerForm ^ n) = algebraMap g.Eb K (L.ϖ ^ n) := by rw [map_pow, L.inclusion_uniformizerForm, map_pow]
  have hO : L.integerImage ⊆ L.restrictSubalgebra R := by
    rintro y ⟨x, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x, hle⟩ : g.vE.integer)
  have hwR : algebraMap g.Eb K (L.ϖ ^ n) ∈ R := by
    rw [← hw, map_pow]; exact R.pow_mem (hO L.uniformizerForm_mem_integerImage) n
  have hwR' : algebraMap g.Eb K (L.ϖ ^ n) ∈ R' := hRR' hwR
  have hiff := L.mem_iff_mem_span_restrictSet R' hI'
  have hXI := L.isSubmoduleSet_restrictSet R' hI'
  have hmulI : ∀ a ∈ R', ∀ z ∈ I', a * z ∈ I' := fun a ha z hz => by
    rw [hiff] at hz ⊢
    have := Submodule.smul_mem _ (⟨a, ha⟩ : R') hz
    simpa [Subalgebra.smul_def] using this
  have hsubR' : ∀ a b : Subalgebra L.valuation.integer L.FormField, a ≤ b → L.baseChangeSubalgebra a ≤ L.baseChangeSubalgebra b := fun a b hab =>
    Algebra.adjoin_mono (Set.image_mono hab)
  have hdnRR' : L.restrictSubalgebra R ≤ L.restrictSubalgebra R' := fun t ht => hRR' ht
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨y, hy, hxy⟩ := (hK kk g K L R hV hP n).1 x hx.2
    have hxy' : x - y ∈ Submodule.span R {algebraMap g.Eb K (L.ϖ ^ n)} := hxy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxy'
    simp only [Subalgebra.smul_def, smul_eq_mul] at ha
    have hyR : y ∈ R := by
      have : y = x - (a : K) * algebraMap g.Eb K (L.ϖ ^ n) := by rw [ha]; ring
      rw [this]; exact R.sub_mem hx.2 (R.mul_mem a.2 hwR)
    have hyI : y ∈ I' := by
      have : y = x + (-(a : K)) * algebraMap g.Eb K (L.ϖ ^ n) := by rw [neg_mul, ha]; ring
      rw [this, hiff]
      exact Submodule.add_mem _ ((hiff x).1 hx.1) ((hiff _).1 (hmulI _ (R'.neg_mem (hRR' a.2)) _ hpi))
    have hwrep : L.HasIntegralRepresentation (L.restrictSet I') (algebraMap g.Eb K (L.ϖ ^ n)) :=
      ⟨1, fun _ => 1, fun _ => L.uniformizerForm ^ n, fun _ => by simp, fun _ => by show L.incl _ ∈ I'; rw [hw]; exact hpi,
        by simp [hw]⟩
    have step : ∀ z ∈ Submodule.span R' (L.incl '' L.restrictSet I'), ∃ u ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R'), L.HasIntegralRepresentation (L.restrictSet I') u ∧
        z - u ∈ Submodule.span R' {algebraMap g.Eb K (L.ϖ ^ n)} := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        refine ⟨L.incl t, Algebra.subset_adjoin ⟨t, hI'R ht, rfl⟩, ⟨1, fun _ => 1, fun _ => t, fun _ => by simp,
          fun _ => ht, by simp⟩, by simp⟩
      | zero => exact ⟨0, (L.baseChangeSubalgebra _).zero_mem, L.hasIntegralRepresentation_zero, by simp⟩
      | add z1 z2 _ _ h1 h2 =>
        obtain ⟨u1, hu1, r1, s1⟩ := h1
        obtain ⟨u2, hu2, r2, s2⟩ := h2
        refine ⟨u1 + u2, (L.baseChangeSubalgebra _).add_mem hu1 hu2, L.hasIntegralRepresentation_add r1 r2, ?_⟩
        have := Submodule.add_mem _ s1 s2
        convert this using 1; ring
      | smul a z hz h =>
        obtain ⟨u, hu, r, s⟩ := h
        have hzR' : z ∈ R' := hI'R ((hiff z).2 hz)
        obtain ⟨sa, hsa, hasa⟩ := (hK kk g K L R' hV' hP' n).1 a a.2
        have hasa' : (a : K) - sa ∈ Submodule.span R' {algebraMap g.Eb K (L.ϖ ^ n)} := hasa
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hasa'
        simp only [Subalgebra.smul_def, smul_eq_mul] at hb
        have hsaR' : sa ∈ R' := by
          have : sa = a - (b : K) * algebraMap g.Eb K (L.ϖ ^ n) := by rw [hb]; ring
          rw [this]; exact R'.sub_mem a.2 (R'.mul_mem b.2 hwR')
        refine ⟨sa * u, (L.baseChangeSubalgebra _).mul_mem hsa hu, L.hasIntegralRepresentation_mul (L.restrictSubalgebra R') hXI.2.2 r hsa, ?_⟩
        rw [Subalgebra.smul_def, smul_eq_mul]
        have e : (a : K) * z - sa * u = sa * (z - u) + z * ((a : K) - sa) := by ring
        rw [e]
        refine Submodule.add_mem _ ?_ ?_
        · have := Submodule.smul_mem _ (⟨sa, hsaR'⟩ : R') s
          simpa [Subalgebra.smul_def] using this
        · have := Submodule.smul_mem _ (⟨z, hzR'⟩ : R') hasa'
          simpa [Subalgebra.smul_def] using this
    obtain ⟨u, hu, hur, hyu⟩ := step y ((hiff y).1 hyI)
    have hyu2 : y - u ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R') :=
      (L.baseChangeSubalgebra _).sub_mem (hsubR' _ _ hdnRR' hy) hu
    have hk := (hK kk g K L R' hV' hP' n).2 (y - u) hyu2 hyu
    have hk' : y - u ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R')) {algebraMap g.Eb K (L.ϖ ^ n)} := hk
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hk'
    simp only [Subalgebra.smul_def, smul_eq_mul] at hc
    have h2 : L.HasIntegralRepresentation (L.restrictSet I') y := by
      have : y = u + (c : K) * algebraMap g.Eb K (L.ϖ ^ n) := by rw [hc]; ring
      rw [this]; exact L.hasIntegralRepresentation_add hur (L.hasIntegralRepresentation_mul (L.restrictSubalgebra R') hXI.2.2 hwrep c.2)
    obtain ⟨m, c1, s1, hc1, hs1, hy1⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra (L.restrictSubalgebra R) hy
    have h1 : L.HasIntegralRepresentation (L.restrictSubalgebra R : Set L.FormField) y := ⟨m, c1, s1, hc1, hs1, hy1⟩
    have hXR : IsSubmoduleSet (L.restrictSubalgebra R) (L.restrictSubalgebra R : Set L.FormField) :=
      ⟨(L.restrictSubalgebra R).zero_mem, fun i hi j hj => (L.restrictSubalgebra R).add_mem hi hj, fun s hs i hi => (L.restrictSubalgebra R).mul_mem hs hi⟩
    have hXI' : IsSubmoduleSet (L.restrictSubalgebra R) (L.restrictSet I') := ⟨hXI.1, hXI.2.1, fun s hs i hi => hXI.2.2 s (hdnRR' hs) i hi⟩
    have hy3 := L.mem_span_of_hasIntegralRepresentation R (L.hasIntegralRepresentation_inter hS hL (L.restrictSubalgebra R) hO hXR hXI' h1 h2)
    have hyS : y ∈ Submodule.span R (L.incl '' L.restrictSet (I' ∩ R)) :=
      Submodule.span_mono (Set.image_mono fun t (ht : t ∈ (L.restrictSubalgebra R : Set L.FormField) ∩ L.restrictSet I') =>
        (show L.incl t ∈ I' ∩ R from ⟨ht.2, ht.1⟩)) hy3
    have hwS : algebraMap g.Eb K (L.ϖ ^ n) ∈ Submodule.span R (L.incl '' L.restrictSet (I' ∩ R)) :=
      Submodule.subset_span (show algebraMap g.Eb K (L.ϖ ^ n) ∈ L.incl '' L.restrictSet (I' ∩ R) from
        ⟨L.uniformizerForm ^ n, ⟨by show L.incl _ ∈ I'; rw [hw]; exact hpi, by show L.incl _ ∈ R; rw [hw]; exact hwR⟩, hw⟩)
    show x ∈ (Submodule.span R (L.incl '' L.restrictSet (I' ∩ R)) : Set K)
    have : x = y + (a : K) * algebraMap g.Eb K (L.ϖ ^ n) := by rw [ha]; ring
    rw [this]
    refine Submodule.add_mem _ hyS ?_
    have := Submodule.smul_mem _ a hwS
    simpa [Subalgebra.smul_def] using this
  · have hx' : x ∈ Submodule.span R (L.incl '' L.restrictSet (I' ∩ R)) := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem z hz => obtain ⟨t, ht, rfl⟩ := hz; exact ht
    | zero => exact ⟨(hiff 0).2 (Submodule.zero_mem _), R.zero_mem⟩
    | add z1 z2 _ _ h1 h2 =>
      exact ⟨(hiff _).2 (Submodule.add_mem _ ((hiff _).1 h1.1) ((hiff _).1 h2.1)), R.add_mem h1.2 h2.2⟩
    | smul a z _ h =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨hmulI _ (hRR' a.2) _ h.1, R.mul_mem a.2 h.2⟩
end

theorem idealFormComapOfPowUniformizerMem : IdealFormComapOfPowUniformizerMem.{u} := by
  intro kk _ g K _ _ L R R' hV hV' hP hP' hRR' I' n hI'R hI' hpi
  exact L.isIdealDefinedOverForm_inter_of_pow_uniformizer_mem integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField quotientPowUniformizerEqForm R R' hV hV' hP hP' hRR' I' n hI'R hI' hpi

end Desingularization.SemistableReduction.LevelIdeals

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem existsPrimeLyingOverOverSubfield : ExistsPrimeLyingOverOverSubfield.{u} := by
  intro kk _ g B K _ _ L A hA q hq
  set S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) q with hSdef
  set R := L.baseChangeSubalgebra S with hRdef
  have hSR : ∀ y ∈ S, L.incl y ∈ R := fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩
  have hdn : L.restrictSubalgebra R = S := by
    ext x
    constructor
    · intro hx; exact mem_of_inclusion_mem_baseChangeSubalgebra L S x hx
    · intro hx; exact hSR x hx
  have hAR : A ≤ R := by
    intro x hx
    rw [hA] at hx
    exact Algebra.adjoin_mono (Set.image_mono fun y hy => mem_localizationAt_of_mem q hy) hx
  have hRc : IsChartDefinedOverForm L R := by
    show R = L.baseChangeSubalgebra (L.restrictSubalgebra R)
    rw [hdn]
  have hspan : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ Submodule.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) := hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem x hx => exact hx
      | zero => exact zero_mem_nonunitsIn_of_integer S
      | add x y _ _ hx hy => exact add_mem_nonunitsIn_localizationAt hq x hx y hy
      | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_nonunitsIn_left S r.2 hx
    · intro x hx; exact Submodule.subset_span hx
  have hff := restrictSet_extendIdeal_eq integersSplitOverLevelIntegersOverSubfield linearIndepOverFieldFormOverSubfield L R hRc (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) (by rw [hdn]; exact hspan)
  have hone : (1 : K) ∉ L.extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) := by
    intro h1
    have h2 : (1 : L.FormField) ∈ L.restrictSet (L.extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)) := by
      simp only [FunctionFieldFormOver.restrictSet, Set.mem_preimage, map_one]; exact h1
    rw [hff] at h2
    exact one_notMem_nonunitsIn S h2
  let M0 : Ideal R :=
    { carrier := {r | (r : K) ∈ L.extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)}
      add_mem' := fun {a b} ha hb => by
        show (a : K) + (b : K) ∈ (Submodule.span R (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : Set K)
        exact Submodule.add_mem _ ha hb
      zero_mem' := by
        show (0 : K) ∈ (Submodule.span R (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : Set K)
        exact Submodule.zero_mem _
      smul_mem' := fun c x hx => by
        show (c : K) * (x : K) ∈ (Submodule.span R (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : Set K)
        have := Submodule.smul_mem (Submodule.span R (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)) c hx
        rwa [Subalgebra.smul_def] at this }
  have hne : M0 ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ M0 := by rw [htop]; exact Submodule.mem_top
    exact hone h1
  obtain ⟨M, hM, hM0⟩ := Ideal.exists_le_maximal M0 hne
  let ι : A →+* R := (Subalgebra.inclusion hAR).toRingHom
  refine ⟨M.comap ι, ?_, ?_⟩
  · have := hM.isPrime; exact Ideal.comap_isPrime _ _
  · ext c
    rw [Ideal.mem_comap, Ideal.mem_comap]
    constructor
    · intro hcM
      by_contra hc
      have hinv := inv_mem_localizationAt hc
      have hc0 : (c : L.FormField) ≠ 0 := fun h0 => hc (by rw [show c = 0 from Subtype.ext h0]; exact q.zero_mem)
      apply hM.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : ι (L.restrictSubalgebraHom A c) * ⟨L.incl ((c : L.FormField))⁻¹, hSR _ hinv⟩ = 1 := by
        apply Subtype.ext
        show L.incl (c : L.FormField) * L.incl ((c : L.FormField))⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
      rw [← h1]; exact M.mul_mem_right _ hcM
    · intro hc
      apply hM0
      show L.incl (c : L.FormField) ∈ (Submodule.span R (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : Set K)
      exact Submodule.subset_span ⟨(c : L.FormField), mem_nonunitsIn_localizationAt_of_mul_mem hq (mem_localizationAt_of_mem q c.2) (a := c) (b := 1)
        ((Ideal.ne_top_iff_one q).1 hq.ne_top) hc (by simp), rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

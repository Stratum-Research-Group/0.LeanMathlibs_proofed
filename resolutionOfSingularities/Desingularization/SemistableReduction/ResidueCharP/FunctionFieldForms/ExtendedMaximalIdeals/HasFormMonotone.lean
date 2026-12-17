import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangeSubalgebraMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {L L' : FunctionFieldForm g K}

theorem FunctionFieldForm.coe_mem_nonunitsIn_baseChangePoint_of_mem_extendedMaxIdeal (h : L ≤ L') (S : Subalgebra L.valuation.integer L.FormField) (hmax : (L.extendedMaxIdeal S).IsMaximal)
    (z : L'.baseChangeSubalgebra (L'.restrictSubalgebra (L.baseChangePoint S))) (hz : z ∈ L'.extendedMaxIdeal (L'.restrictSubalgebra (L.baseChangePoint S))) :
    (z : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint S) := by
  have hP := hmax.isPrime
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaxIdeal S := (Ideal.ne_top_iff_one _).1 hmax.ne_top
  obtain ⟨n, c, t, h1', h2, h3, hze⟩ := L'.hasMaximalRepresentation_of_mem_extendedMaxIdeal _ z hz
  rw [hze]
  refine Finset.sum_induction _ (· ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint S))
    (fun a b ha hb => add_mem_nonunitsIn_localizationAt_rankOneBase (A := L.baseChangeSubalgebra S) (P := L.extendedMaxIdeal S) hP ha hb)
    ⟨Subalgebra.zero_mem _, fun hu => hu.2.1 rfl⟩ fun i _ => ?_
  have hcR : algebraMap g.Eb K (c i) ∈ L.baseChangePoint S := L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S (L.algebraMap_mem_baseChangeSubalgebra S (h1' i))
  rcases h3 i with hn | hlt
  · have ht : L'.incl (t i) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint S) := by
      refine ⟨hn.1, fun ⟨_, h0, hi⟩ => hn.2 ⟨hn.1, fun h0' => h0 (by rw [h0', map_zero]), ?_⟩⟩
      show L'.incl (t i)⁻¹ ∈ L.baseChangePoint S
      rw [map_inv₀]; exact hi
    exact mul_mem_nonunitsIn_of_left_mem_of_right_mem_nonunitsIn _ hcR ht
  · have hc : algebraMap g.Eb K (c i) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint S) :=
      mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase (A := L.baseChangeSubalgebra S) (P := L.extendedMaxIdeal S) hP hcR (a := ⟨_, L.algebraMap_mem_baseChangeSubalgebra S (h1' i)⟩) (b := 1) h1
        (L.algebraMap_mem_extendedMaxIdeal S hlt) (by simp)
    rw [mul_comm]
    exact mul_mem_nonunitsIn_of_left_mem_of_right_mem_nonunitsIn _ (h2 i) hc

theorem FunctionFieldForm.baseChangePoint_eq_of_le_of_isMaximal (h : L ≤ L') (S : Subalgebra L.valuation.integer L.FormField) (hmax : (L.extendedMaxIdeal S).IsMaximal) :
    L.baseChangePoint S = L'.baseChangePoint (L'.restrictSubalgebra (L.baseChangePoint S)) := by
  have hP := hmax.isPrime
  have hSR : ∀ y ∈ S, L.incl y ∈ L.baseChangePoint S := fun y hy => L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S (L.inclusion_mem_baseChangeSubalgebra S hy)
  have hup := FunctionFieldForm.baseChangeSubalgebra_le_of_le h S (L.baseChangePoint S) hSR
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact L'.mem_baseChangePoint_of_mem_baseChangeSubalgebra _ (hup hx)
    · have hbR : (b : K) ∈ L.baseChangePoint S := L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S b.2
      have hbinv : (b : K)⁻¹ ∈ L.baseChangePoint S := inv_mem_localizationAt_rankOneBase (p := L.extendedMaxIdeal S) hb
      have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
      have hn : (⟨b, hup b.2⟩ : L'.baseChangeSubalgebra _) ∉ L'.extendedMaxIdeal (L'.restrictSubalgebra (L.baseChangePoint S)) := fun hn =>
        (L.coe_mem_nonunitsIn_baseChangePoint_of_mem_extendedMaxIdeal h S hmax _ hn).2 ⟨hbR, hb0, hbinv⟩
      exact Algebra.subset_adjoin (Or.inr ⟨_, hn, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact L'.baseChangeSubalgebra_restrictSubalgebra_le _ hx
    · obtain ⟨s, hs, hd⟩ := L'.exists_sub_mem_extendedMaxIdeal _ b
      have hsn : s ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L'.restrictSubalgebra (L.baseChangePoint S)) := fun hn =>
        hb (by simpa using Ideal.add_mem _ hd (L'.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn _ hn))
      obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn _ hs hsn
      have hnR := L.coe_mem_nonunitsIn_baseChangePoint_of_mem_extendedMaxIdeal h S hmax _ hd
      push_cast at hnR
      have hbR : (b : K) ∈ L.baseChangePoint S := L'.baseChangeSubalgebra_restrictSubalgebra_le _ b.2
      have hbU : (b : K) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint S) := by
        intro hbn
        have h2 := add_mem_nonunitsIn_localizationAt_rankOneBase (A := L.baseChangeSubalgebra S) (P := L.extendedMaxIdeal S) hP hbn
          (mul_mem_nonunitsIn_of_left_mem_of_right_mem_nonunitsIn (L.baseChangePoint S) ((L.baseChangePoint S).neg_mem (L.baseChangePoint S).one_mem) hnR)
        have : (b : K) + -1 * ((b : K) - L'.incl s) = L'.incl s := by ring
        rw [this] at h2
        exact h2.2 ⟨hs, (map_ne_zero _).2 hs0, by rw [← map_inv₀]; exact hsi⟩
      have : (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ L.baseChangePoint S := by
        by_contra hc
        exact hbU ⟨hbR, fun ⟨_, h0, hi⟩ => hc ⟨h0, hi⟩⟩
      exact this.2

theorem FunctionFieldForm.baseChangePoint_eq_of_le_of_eq_top (h : L ≤ L') (S : Subalgebra L.valuation.integer L.FormField) (hS : ∀ y, L.incl y ∈ L.baseChangePoint S → y ∈ S)
    (htop : L.extendedMaxIdeal S = ⊤) : L.baseChangePoint S = L'.baseChangePoint (L'.restrictSubalgebra (L.baseChangePoint S)) := by
  have hS' : ∀ y, L.incl y ∈ L.baseChangeSubalgebra S → y ∈ S := fun y hy => hS y (L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S hy)
  rw [L.baseChangePoint_eq_of_extendedMaxIdeal_eq_top S htop]
  have hSR : ∀ y ∈ S, L.incl y ∈ L.baseChangeSubalgebra S := fun y hy => L.inclusion_mem_baseChangeSubalgebra S hy
  have hup := FunctionFieldForm.baseChangeSubalgebra_le_of_le h S (L.baseChangeSubalgebra S) hSR
  have heq : L.baseChangeSubalgebra S = L'.baseChangeSubalgebra (L'.restrictSubalgebra (L.baseChangeSubalgebra S)) := le_antisymm hup (L'.baseChangeSubalgebra_restrictSubalgebra_le _)
  have htop' : L'.extendedMaxIdeal (L'.restrictSubalgebra (L.baseChangeSubalgebra S)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : L.baseChangeSubalgebra S) ∈ L.extendedMaxIdeal S := by rw [htop]; exact Submodule.mem_top
    obtain ⟨n, c, t, h1', h2, h3, he⟩ := L.hasMaximalRepresentation_of_mem_extendedMaxIdeal S 1 h1
    choose t' ht' using fun i => FunctionFieldForm.exists_inclusion_eq_of_le h (t i)
    have hmr : L'.HasMaximalRepresentation (L'.restrictSubalgebra (L.baseChangeSubalgebra S)) 1 := by
      refine ⟨n, c, t', h1', fun i => ?_, fun i => ?_, ?_⟩
      · show L'.incl (t' i) ∈ L.baseChangeSubalgebra S
        rw [ht']; exact hSR _ (h2 i)
      · refine (h3 i).imp (fun hn => ⟨?_, fun ⟨_, h0, hi⟩ => hn.2 ⟨hn.1, ?_, ?_⟩⟩) id
        · show L'.incl (t' i) ∈ L.baseChangeSubalgebra S
          rw [ht']; exact hSR _ hn.1
        · intro h0'; apply h0; apply L'.incl.injective; rw [ht', h0', map_zero, map_zero]
        · apply hS'; rw [map_inv₀, ← ht', ← map_inv₀]; exact hi
      · simpa [ht'] using he
    exact L'.mem_extendedMaxIdeal_of_hasMaximalRepresentation _ (L'.baseChangeSubalgebra _).one_mem hmr
  rw [L'.baseChangePoint_eq_of_extendedMaxIdeal_eq_top _ htop']
  exact heq
end

theorem hasFormMonotone : HasFormMonotone.{u} := by
  intro kk _ g K _ _ L L' h
  refine ⟨fun A hA => ?_, fun R _ hP => ?_, fun R I hI => ?_⟩
  · have hSR : ∀ y ∈ L.restrictSubalgebra A, L.incl y ∈ A := fun y hy => hy
    exact le_antisymm (fun x hx => FunctionFieldForm.baseChangeSubalgebra_le_of_le h (L.restrictSubalgebra A) A hSR (by rw [← hA]; exact hx)) (L'.baseChangeSubalgebra_restrictSubalgebra_le A)
  · have hS : ∀ y, L.incl y ∈ L.baseChangePoint (L.restrictSubalgebra R) → y ∈ L.restrictSubalgebra R := fun y hy => by
      show L.incl y ∈ R
      rw [hP]; exact hy
    have key : L.baseChangePoint (L.restrictSubalgebra R) = L'.baseChangePoint (L'.restrictSubalgebra (L.baseChangePoint (L.restrictSubalgebra R))) := by
      by_cases htop : L.extendedMaxIdeal (L.restrictSubalgebra R) = ⊤
      · exact FunctionFieldForm.baseChangePoint_eq_of_le_of_eq_top h _ hS htop
      · exact FunctionFieldForm.baseChangePoint_eq_of_le_of_isMaximal h _ (L.extendedMaxIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1))
    unfold IsPointDefinedOverForm
    rw [← hP] at key
    exact key
  · unfold IsIdealDefinedOverForm at hI ⊢
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · rw [hI] at hx
      have hsub : L.incl '' L.restrictSet I ⊆ L'.incl '' L'.restrictSet I := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨y', hy'⟩ := FunctionFieldForm.exists_inclusion_eq_of_le h y
        exact ⟨y', show L'.incl y' ∈ I by rw [hy']; exact hy, hy'⟩
      exact Submodule.span_mono hsub hx
    · have hsub : L'.incl '' L'.restrictSet I ⊆ (Submodule.span R (L.incl '' L.restrictSet I) : Set K) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy2 : L'.incl y ∈ I := hy
        rw [hI] at hy2
        exact hy2
      have hx' : x ∈ L.extendIdeal R (L.restrictSet I) := Submodule.span_le.2 hsub hx
      rw [← hI] at hx'
      exact hx'

end Desingularization.SemistableReduction.LevelIdeals

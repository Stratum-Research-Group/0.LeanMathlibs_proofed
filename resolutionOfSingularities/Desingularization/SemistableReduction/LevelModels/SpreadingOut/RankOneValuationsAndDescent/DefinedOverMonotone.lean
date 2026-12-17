import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {L L' : FunctionFieldForm g K}

theorem FunctionFieldForm.mem_nonunitsIn_of_mem_extendedMaximalIdeal (h : L ≤ L') (S : Subalgebra kk L.formField) (hmax : (L.extendedMaximalIdeal S).IsMaximal)
    (z : L'.baseChangeSubalgebra (L'.comapSubalgebra (L.baseChangeLocalization S))) (hz : z ∈ L'.extendedMaximalIdeal (L'.comapSubalgebra (L.baseChangeLocalization S))) :
    (z : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) := by
  have hP := hmax.isPrime
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S := (Ideal.ne_top_iff_one _).1 hmax.ne_top
  obtain ⟨n, c, t, h1', h2, h3, hze⟩ := L'.memMaximalIdealBaseChange_of_mem_extendedMaximalIdeal _ z hz
  rw [hze]
  refine Finset.sum_induction _ (· ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S))
    (fun a b ha hb => add_mem_nonunitsIn_localizationAt (A := L.baseChangeSubalgebra S) (P := L.extendedMaximalIdeal S) hP ha hb)
    ⟨Subalgebra.zero_mem _, fun hu => hu.2.1 rfl⟩ fun i _ => ?_
  have hcR : algebraMap g.Eb K (c i) ∈ L.baseChangeLocalization S := L.mem_baseChangeLocalization_of_mem S (L.algebraMap_mem_baseChangeSubalgebra S (h1' i))
  rcases h3 i with hn | hlt
  · have ht : L'.incl (t i) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) := by
      refine ⟨hn.1, fun ⟨_, h0, hi⟩ => hn.2 ⟨hn.1, fun h0' => h0 (by rw [h0', map_zero]), ?_⟩⟩
      show L'.incl (t i)⁻¹ ∈ L.baseChangeLocalization S
      rw [map_inv₀]; exact hi
    exact mul_mem_nonunitsIn _ hcR ht
  · have hc : algebraMap g.Eb K (c i) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) :=
      mem_nonunitsIn_localizationAt_of_mul_eq (A := L.baseChangeSubalgebra S) (P := L.extendedMaximalIdeal S) hP hcR (a := ⟨_, L.algebraMap_mem_baseChangeSubalgebra S (h1' i)⟩) (b := 1) h1
        (L.algebraMap_mem_extendedMaximalIdeal S hlt) (by simp)
    rw [mul_comm]
    exact mul_mem_nonunitsIn _ (h2 i) hc

theorem FunctionFieldForm.baseChangeLocalization_eq_of_le_of_isMaximal (h : L ≤ L') (S : Subalgebra kk L.formField) (hmax : (L.extendedMaximalIdeal S).IsMaximal) :
    L.baseChangeLocalization S = L'.baseChangeLocalization (L'.comapSubalgebra (L.baseChangeLocalization S)) := by
  have hP := hmax.isPrime
  have hSR : ∀ y ∈ S, L.incl y ∈ L.baseChangeLocalization S := fun y hy => L.mem_baseChangeLocalization_of_mem S (L.embedding_mem_baseChangeSubalgebra S hy)
  have hup := FunctionFieldForm.baseChangeSubalgebra_le_of_le h S (L.baseChangeLocalization S) hSR
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact L'.mem_baseChangeLocalization_of_mem _ (hup hx)
    · have hbR : (b : K) ∈ L.baseChangeLocalization S := L.mem_baseChangeLocalization_of_mem S b.2
      have hbinv : (b : K)⁻¹ ∈ L.baseChangeLocalization S := inv_mem_localizationAt_of_not_mem_ideal (p := L.extendedMaximalIdeal S) hb
      have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
      have hn : (⟨b, hup b.2⟩ : L'.baseChangeSubalgebra _) ∉ L'.extendedMaximalIdeal (L'.comapSubalgebra (L.baseChangeLocalization S)) := fun hn =>
        (L.mem_nonunitsIn_of_mem_extendedMaximalIdeal h S hmax _ hn).2 ⟨hbR, hb0, hbinv⟩
      exact Algebra.subset_adjoin (Or.inr ⟨_, hn, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact L'.baseChangeSubalgebra_comapSubalgebra_le _ hx
    · obtain ⟨s, hs, hd⟩ := L'.exists_sub_mem_extendedMaximalIdeal _ b
      have hsn : s ∉ Desingularization.LogRegularModels.nonUnits (L'.comapSubalgebra (L.baseChangeLocalization S)) := fun hn =>
        hb (by simpa using Ideal.add_mem _ hd (L'.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits _ hn))
      obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonUnits _ hs hsn
      have hnR := L.mem_nonunitsIn_of_mem_extendedMaximalIdeal h S hmax _ hd
      push_cast at hnR
      have hbR : (b : K) ∈ L.baseChangeLocalization S := L'.baseChangeSubalgebra_comapSubalgebra_le _ b.2
      have hbU : (b : K) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangeLocalization S) := by
        intro hbn
        have h2 := add_mem_nonunitsIn_localizationAt (A := L.baseChangeSubalgebra S) (P := L.extendedMaximalIdeal S) hP hbn
          (mul_mem_nonunitsIn (L.baseChangeLocalization S) ((L.baseChangeLocalization S).neg_mem (L.baseChangeLocalization S).one_mem) hnR)
        have : (b : K) + -1 * ((b : K) - L'.incl s) = L'.incl s := by ring
        rw [this] at h2
        exact h2.2 ⟨hs, (map_ne_zero _).2 hs0, by rw [← map_inv₀]; exact hsi⟩
      have : (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ L.baseChangeLocalization S := by
        by_contra hc
        exact hbU ⟨hbR, fun ⟨_, h0, hi⟩ => hc ⟨h0, hi⟩⟩
      exact this.2

theorem FunctionFieldForm.baseChangeLocalization_eq_of_le_of_eq_top (h : L ≤ L') (S : Subalgebra kk L.formField) (hS : ∀ y, L.incl y ∈ L.baseChangeLocalization S → y ∈ S)
    (htop : L.extendedMaximalIdeal S = ⊤) : L.baseChangeLocalization S = L'.baseChangeLocalization (L'.comapSubalgebra (L.baseChangeLocalization S)) := by
  have hS' : ∀ y, L.incl y ∈ L.baseChangeSubalgebra S → y ∈ S := fun y hy => hS y (L.mem_baseChangeLocalization_of_mem S hy)
  rw [L.baseChangeLocalization_eq_of_eq_top S htop]
  have hSR : ∀ y ∈ S, L.incl y ∈ L.baseChangeSubalgebra S := fun y hy => L.embedding_mem_baseChangeSubalgebra S hy
  have hup := FunctionFieldForm.baseChangeSubalgebra_le_of_le h S (L.baseChangeSubalgebra S) hSR
  have heq : L.baseChangeSubalgebra S = L'.baseChangeSubalgebra (L'.comapSubalgebra (L.baseChangeSubalgebra S)) := le_antisymm hup (L'.baseChangeSubalgebra_comapSubalgebra_le _)
  have htop' : L'.extendedMaximalIdeal (L'.comapSubalgebra (L.baseChangeSubalgebra S)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : L.baseChangeSubalgebra S) ∈ L.extendedMaximalIdeal S := by rw [htop]; exact Submodule.mem_top
    obtain ⟨n, c, t, h1', h2, h3, he⟩ := L.memMaximalIdealBaseChange_of_mem_extendedMaximalIdeal S 1 h1
    choose t' ht' using fun i => FunctionFieldForm.exists_embedding_eq_of_le h (t i)
    have hmr : L'.MemMaximalIdealBaseChange (L'.comapSubalgebra (L.baseChangeSubalgebra S)) 1 := by
      refine ⟨n, c, t', h1', fun i => ?_, fun i => ?_, ?_⟩
      · show L'.incl (t' i) ∈ L.baseChangeSubalgebra S
        rw [ht']; exact hSR _ (h2 i)
      · refine (h3 i).imp (fun hn => ⟨?_, fun ⟨_, h0, hi⟩ => hn.2 ⟨hn.1, ?_, ?_⟩⟩) id
        · show L'.incl (t' i) ∈ L.baseChangeSubalgebra S
          rw [ht']; exact hSR _ hn.1
        · intro h0'; apply h0; apply L'.incl.injective; rw [ht', h0', map_zero, map_zero]
        · apply hS'; rw [map_inv₀, ← ht', ← map_inv₀]; exact hi
      · simpa [ht'] using he
    exact L'.mem_extendedMaximalIdeal_of_memMaximalIdealBaseChange _ (L'.baseChangeSubalgebra _).one_mem hmr
  rw [L'.baseChangeLocalization_eq_of_eq_top _ htop']
  exact heq
end

theorem definedOver_mono : DefinedOverMono.{u} := by
  intro kk _ g K _ _ L L' h
  refine ⟨fun A hA => ?_, fun R _ hP => ?_, fun R I hI => ?_⟩
  · have hSR : ∀ y ∈ L.comapSubalgebra A, L.incl y ∈ A := fun y hy => hy
    exact le_antisymm (fun x hx => FunctionFieldForm.baseChangeSubalgebra_le_of_le h (L.comapSubalgebra A) A hSR (by rw [← hA]; exact hx)) (L'.baseChangeSubalgebra_comapSubalgebra_le A)
  · have hS : ∀ y, L.incl y ∈ L.baseChangeLocalization (L.comapSubalgebra R) → y ∈ L.comapSubalgebra R := fun y hy => by
      show L.incl y ∈ R
      rw [hP]; exact hy
    have key : L.baseChangeLocalization (L.comapSubalgebra R) = L'.baseChangeLocalization (L'.comapSubalgebra (L.baseChangeLocalization (L.comapSubalgebra R))) := by
      by_cases htop : L.extendedMaximalIdeal (L.comapSubalgebra R) = ⊤
      · exact FunctionFieldForm.baseChangeLocalization_eq_of_le_of_eq_top h _ hS htop
      · exact FunctionFieldForm.baseChangeLocalization_eq_of_le_of_isMaximal h _ (L.extendedMaximalIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1))
    unfold IsPointDefinedOver
    rw [← hP] at key
    exact key
  · unfold IsIdealDefinedOver at hI ⊢
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · rw [hI] at hx
      have hsub : L.incl '' L.comapSet I ⊆ L'.incl '' L'.comapSet I := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨y', hy'⟩ := FunctionFieldForm.exists_embedding_eq_of_le h y
        exact ⟨y', show L'.incl y' ∈ I by rw [hy']; exact hy, hy'⟩
      exact Submodule.span_mono hsub hx
    · have hsub : L'.incl '' L'.comapSet I ⊆ (Submodule.span R (L.incl '' L.comapSet I) : Set K) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy2 : L'.incl y ∈ I := hy
        rw [hI] at hy2
        exact hy2
      have hx' : x ∈ L.spanImage R (L.comapSet I) := Submodule.span_le.2 hsub hx
      rw [← hI] at hx'
      exact hx'

end Desingularization.SemistableReduction.LevelSubrings

import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModuleFiniteDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isIntegral_of_mem_normalization_over_integer (A : Subalgebra g.vE.integer K) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) : IsIntegral A x := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r =>
    have h := isIntegral_algebraMap (R := A) (A := K) (x := (⟨algebraMap g.vE.integer K r, A.algebraMap_mem r⟩ : A))
    exact h
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

end

theorem normalizationFormEqIntegralClosure : NormalizationFormEqIntegralClosure.{u} := by
  intro kk _ g K _ _ L A hA _ y
  constructor
  · intro hy
    have hz : IsIntegral A (L.incl y) := isIntegral_of_mem_normalization_over_integer A hy
    set T : Subalgebra kk L.formField := Algebra.adjoin kk ((L.comapSubalgebra A : Set L.formField) ∪ {y}) with hT
    set B := L.baseChangeSubalgebra T with hBdef
    have hAB : A ≤ B := by
      rw [hA]
      apply Algebra.adjoin_mono
      apply Set.image_mono
      intro t ht
      exact Algebra.subset_adjoin (Or.inl ht)
    have hAB' : ∀ x ∈ A, x ∈ B := fun x hx => hAB hx
    set C : Subalgebra A K := Algebra.adjoin A {L.incl y} with hC
    have hAC : ∀ x ∈ A, x ∈ C := fun x hx => C.algebraMap_mem (⟨x, hx⟩ : A)
    have hBC : (B : Set K) = (C : Set K) := by
      apply Set.Subset.antisymm
      · intro x hx
        change x ∈ Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.formField)) at hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨t, ht, rfl⟩ := hx
          change t ∈ Algebra.adjoin kk ((L.comapSubalgebra A : Set L.formField) ∪ {y}) at ht
          induction ht using Algebra.adjoin_induction with
          | mem t ht =>
            rcases ht with ht | ht
            · exact hAC _ ht
            · rw [Set.mem_singleton_iff] at ht; subst ht
              exact Algebra.subset_adjoin (Set.mem_singleton _)
          | algebraMap c => exact hAC _ ((L.comapSubalgebra A).algebraMap_mem c)
          | add a b _ _ ha hb => rw [map_add]; exact C.add_mem ha hb
          | mul a b _ _ ha hb => rw [map_mul]; exact C.mul_mem ha hb
        | algebraMap r => exact hAC _ (A.algebraMap_mem r)
        | add a b _ _ ha hb => exact C.add_mem ha hb
        | mul a b _ _ ha hb => exact C.mul_mem ha hb
      · intro x hx
        change x ∈ Algebra.adjoin A {L.incl y} at hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
          rw [Set.mem_singleton_iff] at hx; subst hx
          exact Algebra.subset_adjoin ⟨y, Algebra.subset_adjoin (Or.inr (Set.mem_singleton _)), rfl⟩
        | algebraMap a => exact hAB' _ a.2
        | add a b _ _ ha hb => exact B.add_mem ha hb
        | mul a b _ _ ha hb => exact B.mul_mem ha hb
    have hfg := hz.fg_adjoin_singleton
    obtain ⟨s, hs⟩ := hfg
    have hfin : ∃ s : Finset K, (B : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (s : Set K) := by
      refine ⟨s, ?_⟩
      rw [hBC, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, hs]
      rfl
    obtain ⟨s', hs'⟩ := (moduleFiniteIffFormModuleFinite kk g K L A B hA (isChartDefinedOver_baseChangeSubalgebra L T) hAB).mp hfin
    have hyB : y ∈ L.comapSubalgebra B := Algebra.subset_adjoin ⟨y, Algebra.subset_adjoin (Or.inr (Set.mem_singleton _)), rfl⟩
    have hmem : ∀ n, n ∈ Submodule.span (L.comapSubalgebra A) (s' : Set L.formField) ↔ n ∈ L.comapSubalgebra B := by
      intro n
      have := congrArg (fun S : Set L.formField => n ∈ S) hs'
      simp only [Desingularization.LogRegularModels.spanIn] at this
      exact (propext_iff.mp this).symm
    refine isIntegral_of_smul_mem_submodule (Submodule.span (L.comapSubalgebra A) (s' : Set L.formField)) ?_ ⟨s', rfl⟩ y ?_
    · intro h
      have h1 : (1 : L.formField) ∈ Submodule.span (L.comapSubalgebra A) (s' : Set L.formField) := (hmem 1).mpr (L.comapSubalgebra B).one_mem
      rw [h, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · intro n hn
      rw [hmem] at hn ⊢
      rw [smul_eq_mul]
      exact (L.comapSubalgebra B).mul_mem hyB hn
  · intro hy
    have h := IsIntegral.map_of_comp_eq (L.comapSubalgebraHom A) L.incl (by ext; rfl) hy
    exact Algebra.subset_adjoin h

end Desingularization.SemistableReduction.LevelSubrings

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finite_span_eq_span_range_of_mul_restrict (L : FunctionFieldForm g K) (A R : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) (hAR : A ≤ R)
    {ι : Type} (c : ι → K)
    (hfr : ∀ i, ∃ a : L.restrictSubalgebra A, ∃ u ∈ R, L.incl a ∈ Submodule.span R (Set.range c) ∧ c i = u * L.incl a) :
    ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range c) := by
  classical
  let T : Submodule R K := Submodule.span R (Set.range c)
  let J : Ideal (L.restrictSubalgebra A) :=
    { carrier := {a | L.incl a ∈ T}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at *; exact T.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]; exact T.zero_mem
      smul_mem' := fun r a ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
        exact T.smul_mem (⟨L.incl r, hAR r.2⟩ : R) ha }
  have := isNoetherianRing_restrictSubalgebra L A hA hch
  obtain ⟨n, h, hs⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp (IsNoetherian.noetherian J)
  have hhT : ∀ j, L.incl (h j) ∈ T := fun j => (show h j ∈ J from hs ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose Tj hTj hTj' using fun j => Submodule.mem_span_finite_of_mem_span (hhT j)
  refine ⟨⋃ j, (Tj j : Set K), Set.finite_iUnion fun j => (Tj j).finite_toSet, ?_⟩
  have hJ0 : ∀ a ∈ J, L.incl a ∈ Submodule.span R (⋃ j, (Tj j : Set K)) := fun a ha => by
    rw [← hs] at ha
    obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (L.restrictSubalgebra A)).mp ha
    simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, Subalgebra.coe_mul, map_sum, map_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ (⟨L.incl (cc j), hAR (cc j).2⟩ : R)
      (Submodule.span_mono (Set.subset_iUnion (fun j => (Tj j : Set K)) j) (hTj' j))
  show ((Submodule.span R (⋃ j, (Tj j : Set K)) : Submodule R K) : Set K) = ((T : Submodule R K) : Set K)
  congr 1
  refine le_antisymm (Submodule.span_mono (Set.iUnion_subset fun j => hTj j)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, u, hu, haT, hi⟩ := hfr i
  rw [hi]
  exact Submodule.smul_mem _ (⟨u, hu⟩ : R) (hJ0 a haT)

end

end Desingularization.SemistableReduction.LevelIdeals

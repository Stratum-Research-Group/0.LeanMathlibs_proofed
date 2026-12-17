import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.SimpleRootResidueSeparable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MaximalIdealSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots

theorem standardPresentationIsChart_of_isAdmissibleBase {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω w) :
    StandardPresentationIsChart k Ω w := by
  intro K r c s π x0 x y W θ G hK hπ0 hπ1 hprod hx0lt hxlt hylt hval hres hGm hGc hG0 hG1 hr hs hdim
  set T := Sum.elim x (Sum.elim y W) with hTdef
  set B := Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range T)))
  have hT1 : ∀ i, w (T i) ≤ 1 := by
    rintro (i | i | i)
    · exact (hxlt i).le
    · exact (hylt i).le
    · exact (ResidueIndependence.valuation_eq_one hres i).le
  have hcoef : ∀ i, w (G.coeff i) ≤ 1 := fun i =>
    ValuationLeOneSubalgebra.valuation_le_one_of_mem_adjoin (by rintro z (rfl | ⟨j, rfl⟩); exacts [hx0lt.le, hT1 j]) _ (hGc i)
  have hθ1 : w θ ≤ 1 := valuation_le_one_of_monic_of_eval_eq_zero hGm hcoef hG0
  have hB1 : ∀ g ∈ B, w g ≤ 1 :=
    ValuationLeOneSubalgebra.valuation_le_one_of_mem_adjoin (by rintro z (rfl | rfl | ⟨i, rfl⟩); exacts [hθ1, hx0lt.le, hT1 i])
  have hfin : (insert θ (insert x0 (Set.range T))).Finite :=
    ((Set.finite_range T).insert x0).insert θ
  have hx0K : x0 ∈ K := by
    have hne : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hval.1 i
    rw [eq_div_of_mul_eq hne hprod]
    refine div_mem (K.algebraMap_mem π) (prod_mem fun i _ => ?_)
    rw [hK]; exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨.inl i, rfl⟩)
  have hKe : IntermediateField.adjoin k (insert θ (insert x0 (Set.range T))) = K := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) ?_
    · rintro z (rfl | rfl | hz)
      · rw [hK]; exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
      · exact hx0K
      · rw [hK]; exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hz)
    · rw [hK]
      exact IntermediateField.adjoin.mono _ _ _ (Set.insert_subset_insert (Set.subset_insert _ _))
  have haff : IsAffineModel w K B :=
    ⟨(⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩ :
        ∃ t : Finset Ω, Algebra.adjoin (groundValuationRing k w) (t : Set Ω) = B), hB1,
      ValuationLeOneSubalgebra.forall_mem_iff_exists_div_iff_adjoin_eq.mpr (by rw [ValuationLeOneSubalgebra.adjoin_algebraAdjoin, hKe])⟩
  have hmemB : ∀ i, T i ∈ localizationAtCenterSubalgebra w B := fun i =>
    le_centerSubalgebra (w := w) _
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  let C : ValuationChart w K := {
    r := r
    c := c
    s := s
    π := π
    x0 := x0
    x := x
    y := y
    W := W
    R := localizationAtCenterSubalgebra w B
    aff := ⟨B, haff, rfl⟩
    pi_ne := hπ0
    pi_lt := hπ1
    prod_eq := hprod
    x0_mem := ⟨le_centerSubalgebra (w := w) _
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))), hx0lt⟩
    x_mem := fun i => ⟨hmemB (.inl i), hxlt i⟩
    y_mem := fun j => ⟨hmemB (.inr (.inl j)), hylt j⟩
    W_mem := fun l => hmemB (.inr (.inr l))
    max_eq := fun f hf h1 => by
      obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, e⟩ :=
        memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators hx0lt hxlt hylt hres hθ1 hGm hGc hG0 hG1 hf h1
      refine ⟨ϖ, a₀, a (.inl ()), fun i => a (.inr (.inl i)), fun j => a (.inr (.inr j)), hϖ,
        ha₀, ha _, fun i => ha _, fun j => ha _, ?_⟩
      rw [e]; simp [maxIdealGenerators, Fintype.sum_sum_type, add_assoc]
    valIndep := hval
    resIndep := hres
    res_sep := residueSeparableOver_of_isSimpleRoot hx0lt hxlt hylt hres hθ1 hGc hG0 hG1
    r_eq := hr
    s_eq := hs
    dim_eq := hdim }
  exact ⟨C, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, ⟨rfl, fun l => rfl⟩, ⟨rfl, rfl⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

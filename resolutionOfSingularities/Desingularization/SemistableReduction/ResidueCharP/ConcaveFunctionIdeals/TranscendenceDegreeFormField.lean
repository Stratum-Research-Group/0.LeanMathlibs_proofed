import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

theorem trdeg_eq_of_isAlgebraic_of_mem_span {E Eb Ks K : Type u} [Field E] [Field Eb] [Field Ks] [Field K] [Algebra E Eb] [Algebra E Ks] [Algebra Eb K] [Algebra Ks K]
    [Algebra E K] [IsScalarTower E Eb K] [IsScalarTower E Ks K] [Algebra.IsAlgebraic E Eb]
    (hgen : ∀ x : K, x ∈ Submodule.span Eb (Set.range (algebraMap Ks K))) : Algebra.trdeg E Ks = Algebra.trdeg Eb K := by
  have hc : ∀ c : Eb, IsAlgebraic Ks (algebraMap Eb K c) := fun c =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := E) c).algebraMap (A := K)).tower_top Ks
  have halg : Algebra.IsAlgebraic Ks K := ⟨fun x => by
    induction hgen x using Submodule.span_induction with
    | mem x hx => obtain ⟨f, rfl⟩ := hx; exact isAlgebraic_algebraMap f
    | zero => exact isAlgebraic_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => rw [Algebra.smul_def]; exact (hc a).mul hx⟩
  have h1 := trdeg_add_eq (A := K) E Ks
  have h2 := trdeg_add_eq (A := K) E Eb
  rw [trdeg_eq_zero (R := Ks) (A := K), add_zero] at h1
  rw [trdeg_eq_zero (R := E) (A := Eb), zero_add] at h2
  rw [h1, h2]

theorem trdeg_formField_eq_trdeg_valuedField {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) :
    Algebra.trdeg L.E L.FormField = Algebra.trdeg g.Eb K := by
  let _ : Algebra L.FormField K := L.incl.toAlgebra
  have : IsScalarTower L.E L.FormField K := IsScalarTower.of_algebraMap_eq fun c => (L.compat c).symm
  have : Algebra.IsAlgebraic L.E g.Eb := ⟨fun x => by
    obtain ⟨q, hq, hx⟩ := g.isAlgebraic_discreteSubfield x
    refine ⟨q.map (Subfield.inclusion L.le), (Polynomial.map_ne_zero_iff (Subfield.inclusion L.le).injective).2 hq, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hx⟩
  refine trdeg_eq_of_isAlgebraic_of_mem_span fun x => ?_
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i, rfl⟩)

end Desingularization.SemistableReduction.LevelIdeals

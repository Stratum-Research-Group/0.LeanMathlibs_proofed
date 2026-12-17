import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialAssociates
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_radical_of_le {R R' : Subalgebra k K} (h : R ≤ R') {m f : K} (hf : f ∈ Desingularization.LogRegularModels.radical R {m}) : f ∈ Desingularization.LogRegularModels.radical R' {m} := by
  obtain ⟨hf, n, hn⟩ := hf
  refine ⟨h hf, n, ?_⟩
  change f ^ n ∈ Submodule.span R' {m}
  change f ^ n ∈ Submodule.span R {m} at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  exact Submodule.mem_span_singleton.2 ⟨⟨a, h a.2⟩, by rw [← ha, Subalgebra.smul_def, Subalgebra.smul_def]⟩

theorem monomials_subset_of_spanIn_eq {π : Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (h : R ≤ R') (hπ : π R' = Desingularization.LogRegularModels.spanIn R' (π R)) :
    Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.monomials π R' := by
  rintro m ⟨hm, hm0, hrad⟩
  refine ⟨h hm, hm0, ?_⟩
  rw [hπ]
  intro x hx
  apply Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialSpanIdeals.spanIn_radical_subset R' m
  exact Submodule.span_mono (fun y hy => mem_radical_of_le h (hrad hy)) hx

theorem isOpenIn_self {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => NormalVarietyProperties.exists_chart_of_mem_variety hW hR⟩

theorem isIdealSheaf_pullback (hI : CoherentIdealProperties k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (hO : LiesOver V X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) :=
  (hI.pull_idl hX (isOpenIn_self hV) hO hπ).1

theorem monomials_subset_of_le (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal V π)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (h : R ≤ R') : Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.monomials π R' :=
  monomials_subset_of_spanIn_eq h (hI.gen hV hπ hR hR' h)

theorem monomials_subset_of_dominates (hI : CoherentIdealProperties k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (hO : LiesOver V X) {R S : Subalgebra k K} (hR : R ∈ V) (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R) :
    Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) S := by
  apply monomials_subset_of_spanIn_eq hd.1
  rw [← hI.pull_pull hX hV hO hS ⟨R, hR, hd⟩, hI.pull_at hV hR hS hd]

theorem apply_subset_of_mem (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal V π)
    {R : Subalgebra k K} (hR : R ∈ V) : π R ⊆ R :=
  (hI.at_pt (isOpenIn_self hV) hπ hR).1

theorem one_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, Submodule.mem_span_singleton.2
    ⟨⟨f, h hf⟩, by rw [Subalgebra.smul_def]; simp⟩⟩⟩

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {1} := by
  show (Submodule.span R S : Set K) = (Submodule.span R ({1} : Set K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_span_singleton.2 ⟨⟨s, hS hs⟩, by rw [Subalgebra.smul_def]; simp⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)

theorem starIdeal_eq_spanIn_one_of_not_le {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ}
    (hR : ¬ R ≤ η) (h : π R ⊆ R) : starIdeal V π η w N R = Desingularization.LogRegularModels.spanIn R {1} := by
  unfold starIdeal
  apply spanIn_eq_spanIn_one_of_one_mem
  · exact ⟨one_mem_monomials h, fun h' => absurd h' hR⟩
  · intro m hm
    exact hm.1.1

theorem one_mem_starIdeal_of_not_le {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ}
    (hR : ¬ R ≤ η) (h : π R ⊆ R) : (1 : K) ∈ starIdeal V π η w N R := by
  rw [starIdeal_eq_spanIn_one_of_not_le hR h]
  exact Submodule.subset_span rfl

theorem mem_of_le_of_mem_of_mem (hVr : NormalVarietyProperties k) {V W : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R ξ : Subalgebra k K}
    (hRV : R ∈ V) (hRW : R ∈ W) (hξ : ξ ∈ W) (h : R ≤ ξ) : ξ ∈ V :=
  ((hVr.gen hV hRV).1 ((hVr.gen hW hRW).2 ⟨hξ, h⟩)).1

theorem components_eq_of_not_le (hVr : NormalVarietyProperties k) {V W : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η R : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V)
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ W) (hRV : R ∈ V) (hRW : R ∈ W) (hR : ¬ R ≤ η) :
    components W π R = components V π R := by
  ext ξ
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mem_of_le_of_mem_of_mem hVr hV hW hRV hRW h1 h2, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hoff ξ h1 (fun h => hR (h2.trans h)), h2, h3⟩

theorem isSimplicial_congr {V W : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : components W π R = components V π R) :
    IsSimplicial W π R ↔ IsSimplicial V π R := by
  unfold IsSimplicial monomialLattice tropicalization
  rw [h]

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices

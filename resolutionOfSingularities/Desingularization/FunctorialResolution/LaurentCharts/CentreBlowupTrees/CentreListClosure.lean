import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainShape
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListLevels
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListClosure
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

section

variable (n b₀ : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par parT : ℕ → ℕ → ℕ × ℕ)
  (L0 : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_le (hlen : L0.length = mc n) (t : ℕ) (ht : t ≤ n) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t = mc t := by
  by_cases h : t < n
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt mc L0 h
  · have e : t = n + 0 := by omega
    rw [e, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add]
    exact hlen

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.parent_lt_extended (hlen : L0.length = mc n)
    (hpre : ∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
    (hT : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L0 parT) :
    ∀ t < n + (b₀ - 1), ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 (t + 1), (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i).1 < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i).2 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i).1).length := by
  intro t _ i hi
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_le n b₀ mc L0 hlen (t + 1) (by omega)] at hi
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn]
    exact hpre t htn i hi
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    rw [show n + d + 1 = n + (d + 1) by omega, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
    have hp := hT d i hi
    have hd := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.lt_of_lt_length_children b₀ d _ _ hp.2.1
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add]
    refine ⟨hp.1, ?_⟩
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList, List.length_map]
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.length_children b₀ d hd]
    exact hp.2.1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.parent_surjective_extended (hlen : L0.length = mc n)
    (hpre : ∀ t < n, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l))
    (hsurj : ∀ d, ∀ j < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length, ∀ l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[j]!).length,
      ∃ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (d + 1)).length, parT d i = (j, l)) :
    ∀ t < n + (b₀ - 1), ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t, ∀ l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i).length,
      ∃ i' < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 (t + 1), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT t i' = (i, l) := by
  intro t ht i hi l hl
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt _ _ htn] at hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn] at hl
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_le n b₀ mc L0 hlen (t + 1) (by omega)]
    refine (hpre t htn i hi l hl).elim fun i' hi' => ⟨i', hi'.1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_of_lt _ _ htn]
    exact hi'.2
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d + 1 < b₀ := by omega
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add] at hl
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList, List.length_map] at hl
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.length_children b₀ d hd] at hl
    rw [show n + d + 1 = n + (d + 1) by omega, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add]
    refine (hsurj d i hi l hl).elim fun i' hi' => ⟨i', hi'.1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_add]
    exact hi'.2

variable (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
  (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.squaredGenerators_ne_nil_and_mem {b : ℕ} {N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} (hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N)
    {L : List (FractionRing A × (Fin r → ℤ))} (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L ≠ [] ∧ ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L, g ∈ N.baseSubalgebra ∧ g ∈ nonZeroDivisors (FractionRing A) := by
  have hτI := hN.2.2.1.2.2.2.2.2.2.2.2.1
  refine ⟨by simpa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList] using hL.1, fun g hg => ?_⟩
  refine (List.mem_map.1 hg).elim fun p hp => ?_
  have hp' := hL.2.1 p hp.1
  refine hp'.2.elim fun hR _ => ?_
  have hR2 : (single (2 • p.2) (p.1 ^ 2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N.chart := by
    have := N.chart.pow_mem hR 2
    rwa [single_pow, show (2 : ℕ) • p.2 = 2 • p.2 from rfl] at this
  have hz := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_mul_prod_mem_degreeZeroPart (Dset := Finset.univ) (τ := N.coordinateScales)
    (fun D _ => ⟨(hτI D).2.1, (hτI D).2.2.1⟩) p.2 (fun D hD => absurd (Finset.mem_univ D) hD) (p.1 ^ 2) hR2
  have hz' : single 0 (p.1 ^ 2 * ∏ D, N.coordinateScales D ^ (-p.2 D)) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := hz
  rw [hN.2.1] at hz'
  refine hz'.elim fun c hc => ?_
  have hcg : c = g := by
    have h1 := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) hc.2
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero] at h1
    rw [h1, ← hp.2]
  refine ⟨hcg ▸ hc.1, mem_nonZeroDivisors_of_ne_zero ?_⟩
  rw [← hp.2]
  exact mul_ne_zero (pow_ne_zero _ hp'.1) (Finset.prod_ne_zero_iff.mpr fun D _ => zpow_ne_zero _ (hτI D).1)

variable (hCL : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists.{u})
  (hinv : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!)
  (hchart : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) (n + d) i = ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!).baseSubalgebra)
  (hpfx : ∀ t ≤ n, ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i)

include hCL hinv hchart hpfx in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_extended
    (hpre : ∀ t < n, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i ∧
      g ∈ nonZeroDivisors (FractionRing A)) :
    ∀ t < n + (b₀ - 1), ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i ≠ [] ∧ ∀ g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i,
      g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i ∧ g ∈ nonZeroDivisors (FractionRing A) := by
  intro t ht i hi
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt _ _ htn] at hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn, hpfx t (le_of_lt htn) i]
    exact hpre t htn i hi
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hb : 2 ≤ b₀ - d := by omega
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, hchart d i hi]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.squaredGenerators_ne_nil_and_mem Sj IW pw CI Dom cidx (hinv d i hi) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d i hi))

include hCL hinv hchart hpfx in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.exists_cosupport_exponent_extended (hCo : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListCosupport.{u})
    (hpre : ∃ e : ℕ, ∀ t < n, 0 < t → ∀ i < mc t, ∀ a ∈ Sj ^ e,
      algebraMap A (FractionRing A) a ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i) {g | g ∈ gens t i}) :
    ∃ e : ℕ, ∀ t < n + (b₀ - 1), 0 < t → ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t, ∀ a ∈ Sj ^ e,
      algebraMap A (FractionRing A) a ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i} := by
  have hmono : ∀ (X : Submodule A (FractionRing A)) (e e' : ℕ), e ≤ e' →
      (∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈ X) → ∀ a ∈ Sj ^ e', algebraMap A (FractionRing A) a ∈ X :=
    fun X e e' he h a ha => h a (Ideal.pow_le_pow_right he ha)
  have hnode : ∀ d, d + 1 < b₀ → ∃ e, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length, ∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈
      Submodule.span ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.baseSubalgebra) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!)} := by
    intro d hd
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_range (fun i e => ∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈
      Submodule.span ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.baseSubalgebra) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!)})
      (fun i e e' he h => hmono ((Submodule.span ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.baseSubalgebra)
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!)}).restrictScalars A) e e' he h) _ ?_
    intro i hi
    have hb : 2 ≤ b₀ - d := by omega
    exact hCo k A r Sj IW pw CI Dom cidx (b₀ - d) _ hb (hinv d i hi) _
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d i hi))
  have hall := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_range (fun d e => d + 1 < b₀ → ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length, ∀ a ∈ Sj ^ e,
      algebraMap A (FractionRing A) a ∈
        Submodule.span ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.baseSubalgebra) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!)})
    (fun d e e' he h hd i hi => hmono ((Submodule.span ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.baseSubalgebra)
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!)}).restrictScalars A) e e' he (h hd i hi))
    b₀ (fun d _ => by
      by_cases hd : d + 1 < b₀
      · exact (hnode d hd).elim fun e he => ⟨e, fun _ => he⟩
      · exact ⟨0, fun h => absurd h hd⟩)
  refine hpre.elim fun e₀ he₀ => hall.elim fun E hE => ⟨e₀ + E, fun t ht ht0 i hi a ha => ?_⟩
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt _ _ htn] at hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn, hpfx t (le_of_lt htn) i]
    exact he₀ t htn ht0 i hi a (Ideal.pow_le_pow_right (Nat.le_add_right _ _) ha)
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d + 1 < b₀ := by omega
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, hchart d i hi]
    exact hE d (by omega) hd i hi a (Ideal.pow_le_pow_right (Nat.le_add_left _ _) ha)

variable (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))

include hCL hinv hchart hpfx hkA in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.span_eq_extended (hOv : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupOverlapStep.{u})
    (hov : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length, ∀ i' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i]!.toInversionNode (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[i']!.toInversionNode)
    (hpre : ∀ t < n, ∀ i < mc t, ∀ i' < mc t,
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i'))
          {g | g ∈ gens t i} =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i'))
          {g | g ∈ gens t i'}) :
    ∀ t < n + (b₀ - 1), ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t, ∀ i' < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t,
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i : Set (FractionRing A)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i')) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i} =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i : Set (FractionRing A)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i')) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i'} := by
  intro t ht i hi i' hi'
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt _ _ htn] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn, hpfx t (le_of_lt htn) i, hpfx t (le_of_lt htn) i']
    exact hpre t htn i hi i' hi'
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d + 1 < b₀ := by omega
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, hchart d i hi, hchart d i' hi']
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_span_eq Sj IW pw CI Dom cidx b₀ L0 hCL hinv hkA hOv hov d hd i hi i' hi'

include hCL hinv hchart hpfx hkA in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.agreeNear_extended (hCan : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupCanonicalStep.{u}) (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (P' : Ideal A') [P'.IsPrime] (b₁ b₂ : A →+* A') (hb₁ : b₁.Smooth) (hb₂ : b₂.Smooth)
    (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (hφb₁ : ∀ x, φ₁ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b₁ x))
    (hφb₂ : ∀ x, φ₂ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b₂ x))
    (hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (hcan : ∀ d, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel A' P' φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d))
    (hpre : ∀ t < n, ∀ i < mc t, ∀ i' < mc t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A))) ∪
          φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i' : Set (FractionRing A))))
          (φ₁ '' {g | g ∈ gens t i})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i : Set (FractionRing A))) ∪
          φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i' : Set (FractionRing A))))
          (φ₂ '' {g | g ∈ gens t i'})).restrictScalars A')) :
    ∀ t < n + (b₀ - 1), ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t, ∀ i' < _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0 t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i :
            Set (FractionRing A))) ∪ φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i' : Set (FractionRing A))))
          (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i :
            Set (FractionRing A))) ∪ φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) t i' : Set (FractionRing A))))
          (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0 t i'})).restrictScalars A') := by
  intro t ht i hi i' hi'
  by_cases htn : t < n
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt _ _ htn] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt _ _ htn, hpfx t (le_of_lt htn) i, hpfx t (le_of_lt htn) i']
    exact hpre t htn i hi i' hi'
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_eq_add_of_not_lt n t htn).elim fun d hd => ?_
    subst hd
    have hd : d + 1 < b₀ := by omega
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi hi'
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_add, hchart d i hi, hchart d i' hi']
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_agreeNear Sj IW pw CI Dom cidx b₀ L0 hCL hinv A' P' b₁ b₂ hb₁ hb₂ φ₁ φ₂ hkA' hφb₁ hφb₂ hφ₁ hφ₂ hkA hCan
      d hd (hcan d) i hi i' hi'

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListClosure

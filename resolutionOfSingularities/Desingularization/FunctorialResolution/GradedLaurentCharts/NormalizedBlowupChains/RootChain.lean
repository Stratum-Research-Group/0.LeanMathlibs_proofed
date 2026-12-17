import Desingularization.FunctorialResolution.BlowupChartFiniteness.IntegrallyClosedSubalgebras
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.RootChain
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.mem_normalizedBlowup_of_mem {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ X) : x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.normalizedBlowup_isIntegrallyClosed (X G : Set (FractionRing A)) (g : FractionRing A) : IsIntegrallyClosed (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g) :=
  _root_.Desingularization.FunctorialResolution.BlowupChartFiniteness.isIntegrallyClosed_of_closed (R := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g) (fun z hz => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed (A := A) X G g z hz)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.mem_span_of_le_subalgebra {K : Type u} [CommRing K] [Algebra A K] {S S' : Subalgebra A K} (h : S ≤ S') {X : Set K}
    {x : K} (hx : x ∈ Submodule.span S X) : x ∈ Submodule.span S' X := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨a, h a.2⟩ : S') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.span_singleton_eq_of_le {K : Type u} [CommRing K] [Algebra A K] {S S' : Subalgebra A K} (h : S ≤ S') {X : Set K}
    {t : K} (hX : Submodule.span S X = Submodule.span S {t}) : Submodule.span S' X = Submodule.span S' {t} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span S {t} := by
      rw [← hX]
      exact Submodule.subset_span hx
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.mem_span_of_le_subalgebra h hx'
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have ht : t ∈ Submodule.span S X := by
      rw [hX]
      exact Submodule.mem_span_singleton_self t
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.mem_span_of_le_subalgebra h ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_parent_le (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ) (t i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t (par t i).1 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par (t + 1) i :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.mem_normalizedBlowup_of_mem hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_principal (𝔞 : Ideal A) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ) (mc : ℕ → ℕ)
    (n : ℕ) (hpar : ∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
    (h1 : ∀ i < mc 1, ∃ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i, t ∈ nonZeroDivisors (FractionRing A) ∧
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i) ((Algebra.ofId A (FractionRing A)) '' (𝔞 : Set A)) =
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i) {t}) :
    ∀ t, 1 ≤ t → t ≤ n → ∀ i < mc t, ∃ T ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i, T ≠ 0 ∧
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i) (algebraMap A (FractionRing A) '' (𝔞 : Set A)) =
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i) {T} := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _ i hi
    have h := h1 i hi
    exact h.elim fun T hT => ⟨T, hT.1, nonZeroDivisors.ne_zero hT.2.1, hT.2.2⟩
  | succ t ht ih =>
    intro htn i hi
    have hp := (hpar t (by omega) i hi).1
    have h := ih (by omega) _ hp
    exact h.elim fun T hT => ⟨T, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_parent_le gens par t i hT.1, hT.2.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.span_singleton_eq_of_le (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_parent_le gens par t i) hT.2.2⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_principal_last (𝔞 : Ideal A) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ) (mc : ℕ → ℕ)
    (n : ℕ) (hn : 0 < n)
    (hpar : ∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
    (h1 : ∀ i < mc 1, ∃ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i, t ∈ nonZeroDivisors (FractionRing A) ∧
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i) ((Algebra.ofId A (FractionRing A)) '' (𝔞 : Set A)) =
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i) {t}) :
    ∀ i < mc n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par n i) := by
  intro i hi
  have hP := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_principal 𝔞 gens par mc n hpar h1 n hn le_rfl i hi
  refine ⟨?_, hP⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.normalizedBlowup_isIntegrallyClosed _ _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.hasFullConstantField_of_degreeZeroPart {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}
    {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)}
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set (FractionRing A))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField R := by
  intro x
  have hd := IsFractionRing.div_surjective (A := A) x
  refine hd.elim fun a ha => ha.elim fun b hb => ?_
  have hb0 : algebraMap A (FractionRing A) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb.1
  refine ⟨AddMonoidAlgebra.single 0 (algebraMap A _ a), ?_, AddMonoidAlgebra.single 0 (algebraMap A _ b), ?_, ?_, ?_⟩
  · show _ ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    rw [hz]
    exact ⟨_, C.algebraMap_mem a, rfl⟩
  · show _ ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    rw [hz]
    exact ⟨_, C.algebraMap_mem b, rfl⟩
  · exact AddMonoidAlgebra.single_ne_zero.2 hb0
  · rw [AddMonoidAlgebra.single_mul_single, add_zero, ← hb.2, div_mul_cancel₀ _ hb0]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.RootChain

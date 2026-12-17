import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafColumns
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.RingEquivLocalization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafRegularity
universe u

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

set_option maxHeartbeats 1200000 in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.regular_clause (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hZ : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A)))
    (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N.chart)
    (hwt : ∀ f ∈ N.chart, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ≠ 0 →
      ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0)
    (hGood : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes N.chart N.generatorSets ∅ N.divisorGenerators) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ)
    (Q : Ideal N.constants) [Q.IsPrime] :
    let NC : Finset (ℕ ⊕ ℕ) := (Finset.univ.image (fun D : Fin r => Sum.inl (cidx D))) ∪
      ((Finset.range N.numGeneratorSets).image Sum.inr)
    let colId : ℕ ⊕ ℕ → Ideal N.constants := fun c => Ideal.span {x | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx c}
    IsRegularLocalRing (Localization.AtPrime Q) ∧
    (∃ (d : ℕ) (y : Fin d → N.constants), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
      ∃ σ : {c : NC // colId c.1 ≤ Q} → Fin d, Function.Injective σ ∧
        ∀ c, (colId c.1.1).map (algebraMap N.constants (Localization.AtPrime Q)) =
          Ideal.span {algebraMap N.constants (Localization.AtPrime Q) (y (σ c))}) := by
  intro NC colId
  let e := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hgr hwt
  let P : Ideal N.chart := Q.comap e.symm
  have hPQ : ∀ x, x ∈ Q ↔ e x ∈ P := fun x => by
    simp only [P, Ideal.mem_comap, RingEquiv.symm_apply_apply]
  have hG := hGood P (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.isHomogeneousIdeal_of_weight_zero N hgr hwt P)
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.isRegularLocalRing_transport e Q P hPQ hG.1, ?_⟩
  obtain ⟨d, y, hy⟩ := hG.2
  refine ⟨d, fun j => e.symm (y j), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.regularParameters_transport e Q P hPQ y hy.2.1, ?_⟩
  obtain ⟨σ, hσ⟩ := hy.2.2
  let κ : ({i : Fin N.numGeneratorSets // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i) ≤ P} ⊕
      {D : Fin r // D ∉ (∅ : Finset (Fin r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D) ≤ P}) → ℕ ⊕ ℕ :=
    fun t => Sum.elim (fun i => Sum.inr i.1.val) (fun D => Sum.inl (cidx D.1)) t
  have hInl : ∀ D : Fin r, colId (Sum.inl (cidx D)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D)).comap e := by
    intro D
    show Ideal.span {x : N.constants | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inl (cidx D))} = _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inl, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantContraction_eq_comap]
  have hInr : ∀ i : Fin N.numGeneratorSets, colId (Sum.inr i.val) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i)).comap e := by
    intro i
    show Ideal.span {x : N.constants | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inr i.val)} = _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inr, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantContraction_eq_comap]
  have hmap : ∀ t, (colId (κ t)).map (algebraMap N.constants (Localization.AtPrime Q)) =
      Ideal.span {algebraMap N.constants (Localization.AtPrime Q) (e.symm (y (σ t)))} := by
    intro t
    rcases t with i | D
    · have h1 : colId (κ (Sum.inl i)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i.1)).comap e := hInr i.1
      rw [h1]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.map_comap_span_eq e Q P hPQ _ _ (hσ.2.1 i)
    · have h1 : colId (κ (Sum.inr D)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D.1)).comap e := hInl D.1
      rw [h1]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.map_comap_span_eq e Q P hPQ _ _ (hσ.2.2 D)
  have hsurj : ∀ c : {c : NC // colId c.1 ≤ Q}, ∃ t, κ t = c.1.1 := by
    intro c
    have hc := c.1.2
    have hle := c.2
    rcases Finset.mem_union.mp hc with h | h
    · obtain ⟨D, hD⟩ := Finset.mem_image.mp h
      have hle' : colId (Sum.inl (cidx D)) ≤ Q := by rw [hD.2]; exact hle
      have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D) ≤ P := by
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.comap_le_iff e Q P hPQ, ← hInl D]
        exact hle'
      exact ⟨Sum.inr ⟨D, Finset.notMem_empty D, h2⟩, hD.2⟩
    · obtain ⟨i, hi⟩ := Finset.mem_image.mp h
      have hi' : i < N.numGeneratorSets := Finset.mem_range.mp hi.1
      have hle' : colId (Sum.inr (⟨i, hi'⟩ : Fin N.numGeneratorSets).val) ≤ Q := by
        show colId (Sum.inr i) ≤ Q
        rw [hi.2]; exact hle
      have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets ⟨i, hi'⟩) ≤ P := by
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.comap_le_iff e Q P hPQ, ← hInr ⟨i, hi'⟩]
        exact hle'
      exact ⟨Sum.inl ⟨⟨i, hi'⟩, h2⟩, hi.2⟩
  refine ⟨fun c => σ (Classical.choose (hsurj c)), ?_, ?_⟩
  · intro c₁ c₂ h
    have h1 := hσ.1 h
    have h2 : c₁.1.1 = c₂.1.1 := by
      rw [← Classical.choose_spec (hsurj c₁), ← Classical.choose_spec (hsurj c₂), h1]
    exact Subtype.ext (Subtype.ext h2)
  · intro c
    have h1 := hmap (Classical.choose (hsurj c))
    rw [Classical.choose_spec (hsurj c)] at h1
    exact h1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafRegularity

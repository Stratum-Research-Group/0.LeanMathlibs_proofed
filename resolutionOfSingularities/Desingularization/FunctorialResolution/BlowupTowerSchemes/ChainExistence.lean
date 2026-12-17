import Desingularization.FunctorialResolution.BlowupTowerSchemes.RefiningCharts
import Desingularization.FunctorialResolution.BlowupTowerSchemes.SpecFractionRing
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

open Desingularization.FunctorialResolution

theorem normalizedBlowup_chain_exists : Desingularization.FunctorialResolution.Ingredients.BlowupTowerChartsGlue.{u} := by
  intro k _ _ A _ _ _ _ m cc mn nnG mJ JG K ι X X' Xp hm hmn hmJ hcc hnn hJG hcn hcJ
  let G1 : PUnit.{u+1} → Fin m → FractionRing A := fun _ l => algebraMap A (FractionRing A) (cc l)
  obtain ⟨I1, hI1, XX, π₁, D1, hqs1, hnbl1, hη1, hR1, hU1⟩ := exists_normalizedBlowup_refining_charts k (chartsOfSpec A) (fun _ => m) (fun _ => hm) G1
    (fun _ l => Algebra.mem_bot.mpr ⟨cc l, rfl⟩)
    (fun _ l => (IsLocalization.map_units (FractionRing A) (⟨cc l, hcc l⟩ : nonZeroDivisors A)).mem_nonZeroDivisors)
    (fun i j => by cases i; cases j; rfl)
  have hX : ∀ i, X i = D1.ring ⟨PUnit.unit, i⟩ := by
    intro i
    rw [hR1]
    have h1 : (Set.range ι : Set K) = (((⊥ : Subalgebra A K)) : Set K) := by
      rw [Algebra.coe_bot]; rfl
    show normalizedBlowupSubalgebra (Set.range ι) (Set.range (ι ∘ cc)) (ι (cc i)) = normalizedBlowupSubalgebra ((⊥ : Subalgebra A K) : Set K) _ _
    rw [h1]
    rfl
  let n2 : (Σ _ : PUnit.{u+1}, Fin m) → ℕ := fun p => mn p.2
  let G2 : ∀ p, Fin (n2 p) → FractionRing A := fun p => nnG p.2
  obtain ⟨I2, hI2, X₂, π₂, D2, hqs2, hnbl2, hη2, hR2, hU2⟩ := exists_normalizedBlowup_refining_charts k D1 n2 (fun p => hmn p.2) G2
    (fun p l => by
      obtain ⟨u, i⟩ := p
      cases u
      rw [← hX i]
      exact (hnn i l).1)
    (fun p l => (hnn p.2 l).2)
    (fun p q => by
      obtain ⟨u, i⟩ := p
      obtain ⟨u', i'⟩ := q
      cases u; cases u'
      rw [← hX i, ← hX i']
      exact hcn i i')
  have hX' : ∀ i l, X' i l = D2.ring ⟨⟨PUnit.unit, i⟩, l⟩ := by
    intro i l
    rw [hR2]
    show normalizedBlowupSubalgebra (X i) (Set.range (nnG i)) (nnG i l) = normalizedBlowupSubalgebra (D1.ring ⟨PUnit.unit, i⟩) (Set.range (nnG i)) (nnG i l)
    rw [hX i]
  let n3 : (Σ p : (Σ _ : PUnit.{u+1}, Fin m), Fin (n2 p)) → ℕ := fun q => mJ q.1.2 q.2
  let G3 : ∀ q, Fin (n3 q) → FractionRing A := fun q => JG q.1.2 q.2
  obtain ⟨I3, hI3, X₃, π₃, D3, hqs3, hnbl3, hη3, hR3, hU3⟩ := exists_normalizedBlowup_refining_charts k D2 n3 (fun q => hmJ q.1.2 q.2) G3
    (fun q l' => by
      obtain ⟨⟨u, i⟩, l⟩ := q
      cases u
      rw [← hX' i l]
      exact (hJG i l l').1)
    (fun q l' => (hJG q.1.2 q.2 l').2)
    (fun q q' => by
      obtain ⟨⟨u, i⟩, l⟩ := q
      obtain ⟨⟨u', i'⟩, l'⟩ := q'
      cases u; cases u'
      rw [← hX' i l, ← hX' i' l']
      exact hcJ i l i' l')
  have hXp : ∀ i l l', Xp i l l' = D3.ring ⟨⟨⟨PUnit.unit, i⟩, l⟩, l'⟩ := by
    intro i l l'
    rw [hR3]
    show normalizedBlowupSubalgebra (X' i l) (Set.range (JG i l)) (JG i l l') =
      normalizedBlowupSubalgebra (D2.ring ⟨⟨PUnit.unit, i⟩, l⟩) (Set.range (JG i l)) (JG i l l')
    rw [hX' i l]
  have r1 : ∀ i x, x ∈ X i ↔ ∃ y, genericSection D1.genericPoint (D1.chartOpen ⟨PUnit.unit, i⟩) (D1.preimage_chartOpen _) y = x := fun i x => by
    rw [hX i]; exact D1.mem_ring_iff _ x
  have r2 : ∀ i l x, x ∈ X' i l ↔ ∃ y, genericSection D2.genericPoint (D2.chartOpen ⟨⟨PUnit.unit, i⟩, l⟩) (D2.preimage_chartOpen _) y = x := fun i l x => by
    rw [hX' i l]; exact D2.mem_ring_iff _ x
  have r3 : ∀ i l l' x, x ∈ Xp i l l' ↔
      ∃ y, genericSection D3.genericPoint (D3.chartOpen ⟨⟨⟨PUnit.unit, i⟩, l⟩, l'⟩) (D3.preimage_chartOpen _) y = x := fun i l l' x => by
    rw [hXp i l l']; exact D3.mem_ring_iff _ x
  let e₁ := fun i => chartEmbedding D1.genericPoint (D1.chartOpen ⟨PUnit.unit, i⟩) (D1.preimage_chartOpen _) (X i) (D1.inj _) (r1 i)
  let e₂ := fun i l => chartEmbedding D2.genericPoint (D2.chartOpen ⟨⟨PUnit.unit, i⟩, l⟩) (D2.preimage_chartOpen _) (X' i l) (D2.inj _) (r2 i l)
  let e₃ := fun i l l' => chartEmbedding D3.genericPoint (D3.chartOpen ⟨⟨⟨PUnit.unit, i⟩, l⟩, l'⟩) (D3.preimage_chartOpen _) (Xp i l l') (D3.inj _) (r3 i l l')
  refine ⟨XX, π₁, D1.genericPoint, e₁, ?_, fun i => inferInstance, ?_, hη1, fun i => spec_map_comp_chartEmbedding _ _ _ _ _ _,
    fun i => chartEmbedding_comp_eq_specMap π₁ D1.genericPoint hη1 _ _ _ _ _, I2, ?_, X₂, π₂, D2.genericPoint, e₂, hnbl2, fun i l => inferInstance, ?_, hη2,
    fun i l => spec_map_comp_chartEmbedding _ _ _ _ _ _,
    fun i l => chartEmbedding_comp π₂ D1.genericPoint D2.genericPoint hη2 _ _ (hU2 _) _ _ _ _ _ _ _ _ _, I3, ?_, X₃, π₃, D3.genericPoint, e₃, hnbl3,
    fun i l l' => inferInstance, ?_, hη3, fun i l l' => spec_map_comp_chartEmbedding _ _ _ _ _ _,
    fun i l l' => chartEmbedding_comp π₃ D2.genericPoint D3.genericPoint hη3 _ _ (hU3 _) _ _ _ _ _ _ _ _ _⟩
  · rw [← eq_specIdealSheaf_span cc I1 (hI1 PUnit.unit)]
    exact hnbl1
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, e₁]
    have hx : x ∈ (⊤ : XX.Opens) := trivial
    rw [← D1.iSup_chartOpen] at hx
    obtain ⟨⟨u, i⟩, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    cases u
    refine ⟨i, ?_⟩
    have h := range_chartEmbedding D1.genericPoint (D1.chartOpen ⟨PUnit.unit, i⟩) (D1.preimage_chartOpen _) (X i) (D1.inj _) (r1 i)
    erw [h]
    exact hi
  · intro i
    show I2.comap (e₁ i) = _
    rw [comap_chartEmbedding, hI2 ⟨PUnit.unit, i⟩, map_chartRingEquiv_span_preimage]
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, e₂]
    have hx : x ∈ (⊤ : X₂.Opens) := trivial
    rw [← D2.iSup_chartOpen] at hx
    obtain ⟨⟨⟨u, i⟩, l⟩, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    cases u
    refine ⟨i, l, ?_⟩
    have h := range_chartEmbedding D2.genericPoint (D2.chartOpen ⟨⟨PUnit.unit, i⟩, l⟩) (D2.preimage_chartOpen _) (X' i l) (D2.inj _) (r2 i l)
    erw [h]
    exact hi
  · intro i l
    show I3.comap (e₂ i l) = _
    rw [comap_chartEmbedding, hI3 ⟨⟨PUnit.unit, i⟩, l⟩, map_chartRingEquiv_span_preimage]
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, e₃]
    have hx : x ∈ (⊤ : X₃.Opens) := trivial
    rw [← D3.iSup_chartOpen] at hx
    obtain ⟨⟨⟨⟨u, i⟩, l⟩, l'⟩, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    cases u
    refine ⟨i, l, l', ?_⟩
    have h := range_chartEmbedding D3.genericPoint (D3.chartOpen ⟨⟨⟨PUnit.unit, i⟩, l⟩, l'⟩) (D3.preimage_chartOpen _) (Xp i l l') (D3.inj _) (r3 i l l')
    erw [h]
    exact hi

end Desingularization.FunctorialResolution.BlowupTowerSchemes

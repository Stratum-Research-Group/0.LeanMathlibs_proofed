import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeBaseChangeSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafDivisorColumns
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) : Prop :=
  ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A))) ∧
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N.chart ∧
  (∀ f ∈ N.chart, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ≠ 0 →
    ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0) ∧
  (∀ i, N.generatorSets i ⊆ (N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∧ (∀ D, N.divisorGenerators D ⊆ (N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isLeafNode_of_nodeInvariant_empty {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N :=
  ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.degreeZeroPart_eq_of_nodeInvariant h, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant h).1, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant h).2.2.2.2.2.2.2.2.2.2.1, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant h).2.2.2.2.2.1,
    fun D => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant h).2.2.2.2.2.2.1 D (Finset.notMem_empty D)⟩

section

variable {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_isLeafNode {A₀ : Type u} [CommRing A₀] [Algebra A₀ K'] (N₁ N₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (h₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N₁)
    (h₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N₂) (G₁ G₂ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hG₂ : G₂ ⊆ N₂.chart) (col₁ col₂ : List (FractionRing A))
    (hC₁ : ∀ g ∈ col₁, g ∈ N₁.constants)
    (hcol₁ : Ideal.span {x : N₁.constants | (x : FractionRing A) ∈ col₁} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N₁ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N₁.chart G₁))
    (hcol₂ : Ideal.span {x : N₂.constants | (x : FractionRing A) ∈ col₂} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N₂.chart G₂))
    (φ₁ φ₂ : FractionRing A →+* K') (Φ₁ Φ₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (hΦ₁ : ∀ c, Φ₁ (single 0 c) = single 0 (φ₁ c)) (hΦ₂ : ∀ c, Φ₂ (single 0 c) = single 0 (φ₂ c))
    (T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (S : Subalgebra A₀ K') (hR1T : ∀ x ∈ N₁.chart, Φ₁ x ∈ T)
    (hTW : ∀ t ∈ T, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K' r) (hTS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) = (fun x => single 0 x) '' (S : Set K'))
    (hC2S : ∀ c ∈ N₂.constants, φ₂ c ∈ S) (hGG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T (Φ₁ '' G₁) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T (Φ₂ '' G₂)) :
    ∀ c ∈ col₁, φ₁ c ∈ Submodule.span S (φ₂ '' {g | g ∈ col₂}) := by
  intro c hcm
  have hc := hC₁ c hcm
  have h1 : (⟨c, hc⟩ : N₁.constants) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N₁ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N₁.chart G₁) := by rw [← hcol₁]; exact Ideal.subset_span hcm
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantContraction_eq_comap N₁ h₁.1 h₁.2.1 h₁.2.2.1, Ideal.mem_comap] at h1
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.map_mem_idealOfSet_image Φ₁ hR1T G₁ _ h1
  rw [hGG] at h2
  have h3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_chart_of_mem_idealOfSet N₂ h₂.1 h₂.2.1 h₂.2.2.1 G₂ hG₂ col₂ hcol₂ φ₂ Φ₂ hΦ₂ T S hTW hTS hC2S _ h2
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K' r (Φ₁ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N₁ h₁.1 h₁.2.1 h₁.2.2.1 ⟨c, hc⟩ : N₁.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = φ₁ c := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coe_constantsEquiv, hΦ₁, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single]
  rw [← e]; exact h3

end

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_overlap (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N) (h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N')
    (hTS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants) : Set _))
    (G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hG : G ⊆ N.chart) (hG' : G' ⊆ N'.chart)
    (hGG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) G =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) G')
    (col col' : List (FractionRing A)) (hC : ∀ g ∈ col, g ∈ N.constants) (hC' : ∀ g ∈ col', g ∈ N'.constants)
    (hcol : Ideal.span {x : N.constants | (x : FractionRing A) ∈ col} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart G))
    (hcol' : Ideal.span {x : N'.constants | (x : FractionRing A) ∈ col'} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N'.chart G')) :
    Submodule.span (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants)) {g | g ∈ col} =
      Submodule.span (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants)) {g | g ∈ col'} := by
  have hTW : ∀ t ∈ Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart), t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r := by
    intro t ht
    have hle : Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_of_weights h.2.1 h.2.2.1 x hx
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_of_weights h'.2.1 h'.2.2.1 x hx
    exact hle ht
  have hid : ∀ X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), (RingHom.id (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' X = X := by
    intro X; simp
  have hidK : ∀ X : Set (FractionRing A), (RingHom.id (FractionRing A)) '' X = X := by
    intro X; simp
  apply le_antisymm
  · rw [Submodule.span_le]
    intro c hcm
    have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_isLeafNode N N' h h' G G' hG' col col' hC hcol hcol' (RingHom.id _) (RingHom.id _) (RingHom.id _)
      (RingHom.id _) (fun _ => rfl) (fun _ => rfl) _ (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants))
      (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hTW hTS
      (fun c hc => Algebra.subset_adjoin (Or.inr hc)) (by rw [hid, hid]; exact hGG) c hcm
    rw [hidK] at this
    exact this
  · rw [Submodule.span_le]
    intro c hcm
    have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_isLeafNode N' N h' h G' G hG col' col hC' hcol' hcol (RingHom.id _) (RingHom.id _) (RingHom.id _)
      (RingHom.id _) (fun _ => rfl) (fun _ => rfl) _ (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants))
      (fun x hx => Algebra.subset_adjoin (Or.inr hx)) hTW hTS
      (fun c hc => Algebra.subset_adjoin (Or.inl hc)) (by rw [hid, hid]; exact hGG.symm) c hcm
    rw [hidK] at this
    exact this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafDivisorColumns

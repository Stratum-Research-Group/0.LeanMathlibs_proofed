import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafColumns
universe u

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators (C : Subalgebra A (FractionRing A)) (hN : IsNoetherianRing C) (I : Ideal C) :
    List (FractionRing A) :=
  (Classical.choose (@IsNoetherian.noetherian C C _ _ _ hN I)).toList.map (fun x : C => (x : FractionRing A))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.mem_of_mem_idealGenerators (C : Subalgebra A (FractionRing A)) (hN : IsNoetherianRing C) (I : Ideal C)
    {g : FractionRing A} (hg : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators C hN I) : g ∈ C := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators at hg
  rw [List.mem_map] at hg
  obtain ⟨x, _, hx⟩ := hg
  rw [← hx]
  exact x.2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators_set_eq (C : Subalgebra A (FractionRing A)) (hN : IsNoetherianRing C) (I : Ideal C) :
    {x : C | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators C hN I} =
      ((Classical.choose (@IsNoetherian.noetherian C C _ _ _ hN I) : Finset C) : Set C) := by
  ext x
  simp only [Set.mem_ofPred_eq, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators, List.mem_map, Finset.mem_toList, Finset.mem_coe]
  constructor
  · intro h
    obtain ⟨x', h1, h2⟩ := h
    have : x' = x := Subtype.ext h2
    rw [← this]
    exact h1
  · intro h
    exact ⟨x, h, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_idealGenerators (C : Subalgebra A (FractionRing A)) (hN : IsNoetherianRing C) (I : Ideal C) :
    Ideal.span {x : C | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators C hN I} = I := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators_set_eq]
  exact Classical.choose_spec (@IsNoetherian.noetherian C C _ _ _ hN I)

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ) :
    ℕ ⊕ ℕ → List (FractionRing A)
  | Sum.inl m => if h : ∃ D, cidx D = m then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators N.constants hN (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators h.choose))) else []
  | Sum.inr i => if h : i < N.numGeneratorSets then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators N.constants hN (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets ⟨i, h⟩))) else []

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators_inl (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inl (cidx D)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators N.constants hN (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D))) := by
  have h : ∃ D', cidx D' = cidx D := ⟨D, rfl⟩
  have hc : h.choose = D := cidx.injective h.choose_spec
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators, dif_pos h]
  rw [hc]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators_inr (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ) (i : Fin N.numGeneratorSets) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inr i.val) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.idealGenerators N.constants hN (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i))) := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators, dif_pos i.2]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.mem_constants_of_mem_columnGenerators (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ) (c : ℕ ⊕ ℕ)
    {g : FractionRing A} (hg : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx c) : g ∈ N.constants := by
  rcases c with m | i
  · by_cases h : ∃ D, cidx D = m
    · simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators, dif_pos h] at hg
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.mem_of_mem_idealGenerators _ _ _ hg
    · simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators, dif_neg h] at hg
  · by_cases h : i < N.numGeneratorSets
    · simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators, dif_pos h] at hg
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.mem_of_mem_idealGenerators _ _ _ hg
    · simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators, dif_neg h] at hg

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inl (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ) (D : Fin r) :
    Ideal.span {x : N.constants | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inl (cidx D))} =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D)) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators_inl]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_idealGenerators _ _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inr (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hN : IsNoetherianRing N.constants) (cidx : Fin r ↪ ℕ) (i : Fin N.numGeneratorSets) :
    Ideal.span {x : N.constants | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inr i.val)} =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i)) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators_inr]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_idealGenerators _ _ _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafColumns

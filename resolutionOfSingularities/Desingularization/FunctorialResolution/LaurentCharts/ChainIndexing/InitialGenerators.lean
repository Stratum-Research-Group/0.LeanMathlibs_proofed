import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs (La Ls : List A) : List (A × A) := La.flatMap fun a => Ls.map fun s => (a, s)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators (La Ls : List A) : List (FractionRing A) :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs La Ls).map fun p => algebraMap A (FractionRing A) (p.1 * p.2)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt (La Ls : List A) (l : ℕ) : A × A := (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs La Ls).getD l (1, 1)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_generatorPairs {La Ls : List A} {p : A × A} : p ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs La Ls ↔ p.1 ∈ La ∧ p.2 ∈ Ls := by
  obtain ⟨a, s⟩ := p
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.length_firstGenerators (La Ls : List A) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs La Ls).length := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem {La Ls : List A} {l : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 ∈ La ∧ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2 ∈ Ls := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.length_firstGenerators] at hl
  have : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs La Ls := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt; rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_generatorPairs.1 this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators_getD {La Ls : List A} {l : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD l 1 = algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2) := by
  have hl' : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairs La Ls).length := by rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.length_firstGenerators] at hl
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl']
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators {La Ls : List A} {g : FractionRing A} :
    g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls ↔ ∃ a ∈ La, ∃ s ∈ Ls, algebraMap A (FractionRing A) (a * s) = g := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_generatorPairs.1 hp).1, p.2, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_generatorPairs.1 hp).2, rfl⟩
  · rintro ⟨a, ha, s, hs, rfl⟩; exact ⟨(a, s), _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_generatorPairs.2 ⟨ha, hs⟩, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators_ne_nil {La Ls : List A} (ha : La ≠ []) (hs : Ls ≠ []) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil La ha
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil Ls hs
  exact List.ne_nil_of_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.2 ⟨a, ha, s, hs, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_zero_of_mem_firstGenerators {La Ls : List A} (ha : ∀ x ∈ La, x ≠ 0) (hs : ∀ x ∈ Ls, x ≠ 0) {g : FractionRing A}
    (hg : g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) : g ≠ 0 := by
  obtain ⟨a, ha', s, hs', rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.1 hg
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  exact mul_ne_zero (ha a ha') (hs s hs')

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_firstGenerators (La Ls : List A) :
    Ideal.span {a | algebraMap A (FractionRing A) a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls} =
      Ideal.span {x | x ∈ La} * Ideal.span {x | x ∈ Ls} := by
  rw [Ideal.span_mul_span']
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, hx, y, hy, IsFractionRing.injective A (FractionRing A) h⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_of_firstGenerators_chart {La Ls : List A} (hs0 : ∀ x ∈ Ls, x ≠ 0) (ha0 : ∀ x ∈ La, x ≠ 0) (X : Set (FractionRing A))
    {l : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll (algebraMap A (FractionRing A)) (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls} ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD l 1)).toSubring
        (Ideal.span {x | x ∈ La}) (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll (algebraMap A (FractionRing A)) (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls} ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD l 1)).toSubring
        (Ideal.span {x | x ∈ Ls}) (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2) := by
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hl
  have hne : ∀ x ∈ La, ∀ y ∈ Ls, algebraMap A (FractionRing A) x ≠ 0 ∧ algebraMap A (FractionRing A) y ≠ 0 :=
    fun x hx y hy => ⟨by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact ha0 x hx,
      by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hs0 y hy⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators_getD hl]
  refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (fun a => Subalgebra.algebraMap_mem _ a) fun c hc => ?_,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (fun a => Subalgebra.algebraMap_mem _ a) fun c hc => ?_⟩
  · have hmem : algebraMap A (FractionRing A) (c * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.2 ⟨c, hc, _, hm.2, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra (X := X) (G := {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls})
      (g := algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2)) hmem
    have e : algebraMap A (FractionRing A) (c * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2) *
        (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2))⁻¹ =
        algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1)⁻¹ := by
      rw [map_mul, map_mul, mul_inv]
      field_simp [(hne _ hm.1 _ hm.2).2]
    rw [← e]; exact this
  · have hmem : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * c) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.2 ⟨_, hm.1, c, hc, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra (X := X) (G := {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls})
      (g := algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2)) hmem
    have e : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * c) *
        (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2))⁻¹ =
        algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2)⁻¹ := by
      rw [map_mul, map_mul, mul_inv]
      field_simp [(hne _ hm.1 _ hm.2).1]
    rw [← e]; exact this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_eq_span_singleton_of_dividesAll {C : Subalgebra A (FractionRing A)} {J : Ideal A} {a : A} (ha : a ∈ J)
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll (algebraMap A (FractionRing A)) C.toSubring J (algebraMap A (FractionRing A) a))
    (ha0 : a ≠ 0) :
    Submodule.span C (algebraMap A (FractionRing A) '' (J : Set A)) =
      Submodule.span C {algebraMap A (FractionRing A) a} := by
  have hne : algebraMap A (FractionRing A) a ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact ha0
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, hc, rfl⟩
    have hm := h c hc
    have e : algebraMap A (FractionRing A) c =
        (⟨_, hm⟩ : C) • algebraMap A (FractionRing A) a := by
      show _ = algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) a)⁻¹ * algebraMap A (FractionRing A) a
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    exact Submodule.subset_span ⟨a, ha, rfl⟩

section

variable {La Ls : List A} {gens : ℕ → ℕ → List (FractionRing A)} {par : ℕ → ℕ → ℕ × ℕ} {mc : ℕ → ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.iteratedChart_one_eq (h00 : gens 0 0 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) (hmc : mc 0 = 1) {i : ℕ} (hpi : (par 0 i).1 < mc 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i = _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A))
      {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls} ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD (par 0 i).2 1) := by
  have h0 : (par 0 i).1 = 0 := by omega
  show _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 0 (par 0 i).1 : Set (FractionRing A)) {g | g ∈ gens 0 (par 0 i).1}
    ((gens 0 (par 0 i).1).getD (par 0 i).2 1) = _
  rw [h0, h00]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStep_chart_properties (𝔞 Sj : Ideal A) (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hane : La ≠ []) (hsne : Ls ≠ [])
    (h00 : gens 0 0 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) (hmc : mc 0 = 1)
    (hpar : ∀ i < mc 1, (par 0 i).1 < mc 0 ∧ (par 0 i).2 < (gens 0 (par 0 i).1).length) :
    (gens 0 0 ≠ [] ∧ ∀ g ∈ gens 0 0, g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 0 0 ∧ g ∈ nonZeroDivisors (FractionRing A)) ∧
    (∀ g ∈ gens 0 0, ∃ a : A, algebraMap A (FractionRing A) a = g) ∧
    Ideal.span {a | algebraMap A (FractionRing A) a ∈ gens 0 0} = 𝔞 * Sj ∧
    (∀ i < mc 1, ∃ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i, t ∈ nonZeroDivisors (FractionRing A) ∧
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i) (algebraMap A (FractionRing A) '' (𝔞 : Set A)) =
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par 1 i) {t}) := by
  rw [h00]
  refine ⟨⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators_ne_nil hane hsne, fun g hg => ⟨?_, mem_nonZeroDivisors_of_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_zero_of_mem_firstGenerators ha0 hs0 hg)⟩⟩,
    fun g hg => ?_, by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_firstGenerators, hLa, hLs], fun i hi => ?_⟩
  · obtain ⟨a, -, s, -, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.1 hg
    exact Subalgebra.algebraMap_mem _ _
  · obtain ⟨a, -, s, -, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.1 hg
    exact ⟨_, rfl⟩
  · have hp := hpar i hi
    have h0 : (par 0 i).1 = 0 := by omega
    have hl : (par 0 i).2 < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length := by have := hp.2; rw [h0, h00] at this; exact this
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.iteratedChart_one_eq h00 hmc hp.1]
    have hd := (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_of_firstGenerators_chart hs0 ha0 ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A)) hl).1
    have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hl
    have hne : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls (par 0 i).2).1 ≠ 0 := ha0 _ hm.1
    refine ⟨algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls (par 0 i).2).1, Subalgebra.algebraMap_mem _ _, ?_, ?_⟩
    · exact mem_nonZeroDivisors_of_ne_zero (by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hne)
    · rw [← hLa]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_eq_span_singleton_of_dividesAll (Ideal.subset_span hm.1) hd hne

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators

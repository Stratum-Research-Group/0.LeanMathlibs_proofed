import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator (La Ls : List A) (N l : ℕ) : FractionRing A :=
  algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 ^ N * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators (La Ls Lb Le : List A) (N l : ℕ) : List (FractionRing A) :=
  (Lb.map fun b => algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹) ++ Le.map (algebraMap A (FractionRing A))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart (La Ls : List A) (l : ℕ) : Subalgebra A (FractionRing A) :=
  _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A)) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls} ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD l 1)

variable {La Ls Lb Le : List A} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators {l : ℕ} {g : FractionRing A} : g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l ↔
    (∃ b ∈ Lb, algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ = g) ∨ ∃ z ∈ Le, algebraMap A (FractionRing A) z = g := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator_ne_zero (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) {l : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l ≠ 0 := by
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hl
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator, Ne, IsFractionRing.to_map_eq_zero_iff]
  exact mul_ne_zero (pow_ne_zero _ (ha0 _ hm.1)) (hs0 _ hm.2)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_secondStepDenominator (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) {l : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DividesAll (algebraMap A (FractionRing A)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l).toSubring
      (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l) := by
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_of_firstGenerators_chart hs0 ha0 ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A)) hl
  have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l = algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).1 ^ N *
      algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls l).2 := by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator, map_mul, map_pow]
  rw [e]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_pow (fun a => Subalgebra.algebraMap_mem _ a) h.1 N) h.2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators_mem_firstStepChart (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0)
    (he0 : ∀ x ∈ Le, x ≠ 0) (hicl : ∀ b ∈ Lb, b ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}))
    {l : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    ∀ g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l, g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l ∧ g ∈ nonZeroDivisors (FractionRing A) := by
  intro g hg
  rcases _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.1 hg with ⟨b, hb, rfl⟩ | ⟨z, hz, rfl⟩
  · refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra_of_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_secondStepDenominator ha0 hs0 hl) (hicl b hb), mem_nonZeroDivisors_of_ne_zero ?_⟩
    refine mul_ne_zero ?_ (inv_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator_ne_zero ha0 hs0 hl))
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hb0 b hb
  · refine ⟨Subalgebra.algebraMap_mem _ _, mem_nonZeroDivisors_of_ne_zero ?_⟩
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact he0 z hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators_ne_nil (hene : Le ≠ []) {l : ℕ} : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l ≠ [] := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil Le hene
  exact List.ne_nil_of_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inr ⟨z, hz, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mem_of_mem_span {C : Subalgebra A (FractionRing A)} {M : Submodule C (FractionRing A)} {T : Set A}
    (hT : ∀ z ∈ T, algebraMap A (FractionRing A) z ∈ M) : ∀ a ∈ Ideal.span T, algebraMap A (FractionRing A) a ∈ M := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x z _ _ hx hz => rw [map_add]; exact M.add_mem hx hz
  | smul c x _ hx =>
    have e : algebraMap A (FractionRing A) (c • x) =
        (⟨algebraMap A (FractionRing A) c, C.algebraMap_mem c⟩ : C) • algebraMap A (FractionRing A) x := by
      show algebraMap A (FractionRing A) (c * x) = algebraMap A (FractionRing A) c * algebraMap A (FractionRing A) x
      rw [map_mul]
    rw [e]; exact M.smul_mem _ hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mem_span_secondGenerators (Sje : Ideal A) (hLe : Ideal.span {x : A | x ∈ Le} = Sje) {l : ℕ} :
    ∀ a ∈ Sje, algebraMap A (FractionRing A) a ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l} := by
  rw [← hLe]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mem_of_mem_span fun z hz => Submodule.subset_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inr ⟨z, hz, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_secondGenerators_le (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) {l l' : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hl' : l' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) {B : Subalgebra A (FractionRing A)} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l ≤ B) :
    Submodule.span B {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l} ≤ Submodule.span B {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l'} := by
  refine Submodule.span_le.2 fun g hg => ?_
  rcases _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.1 hg with ⟨b, hb, rfl⟩ | ⟨z, hz, rfl⟩
  · have hm' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hl'
    have hr : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l' * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l := by
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_secondStepDenominator ha0 hs0 hl _ (Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (Ideal.subset_span (s := {x : A | x ∈ La}) hm'.1) N)
        (Ideal.subset_span (s := {x : A | x ∈ Ls}) hm'.2))
    have e : algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ =
        (⟨_, hB hr⟩ : B) • (algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l')⁻¹) := by
      show _ = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l' * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l)⁻¹ * (algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N l')⁻¹)
      have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator_ne_zero (N := N) ha0 hs0 hl'
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inl ⟨b, hb, rfl⟩)))
  · exact Submodule.subset_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inr ⟨z, hz, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_secondGenerators_eq (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) {l l' : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hl' : l' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l : Set (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l'))
        {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l} =
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l : Set (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l'))
        {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l'} :=
  le_antisymm
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_secondGenerators_le ha0 hs0 hl hl' fun _ hx => Algebra.subset_adjoin (Or.inl hx))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_secondGenerators_le ha0 hs0 hl' hl fun _ hx => Algebra.subset_adjoin (Or.inr hx))

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators

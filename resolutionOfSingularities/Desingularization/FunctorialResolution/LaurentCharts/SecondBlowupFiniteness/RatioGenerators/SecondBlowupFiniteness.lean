import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
namespace Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.SecondBlowupFiniteness
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.isIntegral_of_forall_mem {B₁ B₂ L : Type*} [CommRing B₁] [CommRing B₂] [Field L] [Algebra B₁ L]
    [Algebra B₂ L] {T₁ : Subalgebra B₁ L} {T₂ : Subalgebra B₂ L} (h : ∀ x ∈ T₁, x ∈ T₂) {x : L}
    (hx : IsIntegral T₁ x) : IsIntegral T₂ x := by
  let φ : T₁ →+* T₂ :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  exact hx.map_of_comp_eq φ (RingHom.id L) (RingHom.ext fun _ => rfl)

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators (La Ls Lb Le : List A) (N i₁ l₁ : ℕ) : Finset (FractionRing A) :=
  ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).map fun g => g * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD i₁ 1)⁻¹).toFinset ∪
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).map fun g => g * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹).toFinset

variable {La Ls Lb Le : List A} {N i₁ l₁ : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.first_ratio_mem_ratioGenerators {g : FractionRing A} (hg : g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) :
    g * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).getD i₁ 1)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁ := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators
  exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨g, hg, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.second_ratio_mem_ratioGenerators {g : FractionRing A} (hg : g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁) :
    g * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁ := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators
  exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨g, hg, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators_subset : ((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁ : Finset (FractionRing A)) : Set (FractionRing A)) ⊆
    _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
  classical
  intro y hy
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators at hy
  rcases Finset.mem_union.1 hy with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.firstChart_le_secondBlowupChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra hg)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra hg

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.mem_secondBlowupChart_iff (x : FractionRing A) : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ↔
    IsIntegral (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁ : Finset (FractionRing A)) : Set (FractionRing A))) x := by
  set R := ((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁ : Finset (FractionRing A)) : Set (FractionRing A))
  constructor
  · intro hx
    let T := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra R ∅ 1
    have hT : ∀ z : FractionRing A, IsIntegral T z → z ∈ T := fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral hz
    have hRT : R ⊆ T := fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hz
    have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls i₁ ≤ T := by
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le hT ?_ fun g hg => hRT (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.first_ratio_mem_ratioGenerators hg)
      rintro _ ⟨z, rfl⟩; exact T.algebraMap_mem z
    have h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ≤ T := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le hT h1 fun g hg => hRT (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.second_ratio_mem_ratioGenerators hg)
    have h3 := h2 hx
    unfold T _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra at h3
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, Set.image_empty, Set.union_empty] at h3
    exact h3
  · intro hx
    have hle : Algebra.adjoin A R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := Algebra.adjoin_le _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators_subset
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegral_of_le hle hx)

end

variable {k : Type u} [Field k] [PerfectField k] [Algebra k (FractionRing A)]
variable {La Ls Lb Le : List A} {N i₁ l₁ : ℕ}

open Classical in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.fg_secondBlowupChart (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (hfin : ∃ T : Finset A, ∀ a : A, algebraMap A (FractionRing A) a ∈
      Algebra.adjoin k (algebraMap A (FractionRing A) '' (T : Set A)))
    (hk'' : ∀ c : k, algebraMap k (FractionRing A) c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) hk'').FG := by
  obtain ⟨T, hT⟩ := hfin
  set R := ((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁ : Finset (FractionRing A)) : Set (FractionRing A))
  set G : Finset (FractionRing A) := T.image (algebraMap A (FractionRing A)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators La Ls Lb Le N i₁ l₁
  set Sk : Subalgebra k (FractionRing A) := Algebra.adjoin k (G : Set (FractionRing A))
  have hAS : ∀ x ∈ Algebra.adjoin A R, x ∈ Sk := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) (fun y hy => Algebra.subset_adjoin ?_) (fun a => ?_)
      (fun _ _ _ _ h1 h2 => Sk.add_mem h1 h2) (fun _ _ _ _ h1 h2 => Sk.mul_mem h1 h2)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hy))
    · refine Algebra.adjoin_mono ?_ (hT a)
      rintro _ ⟨b, hb, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hb)))
  have hSA : ∀ x ∈ Sk, x ∈ Algebra.adjoin A R := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) (fun y hy => ?_) (fun c => ?_)
      (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2) (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2)
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h | h
      · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
        exact Subalgebra.algebraMap_mem _ b
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 h)
    · obtain ⟨a, ha⟩ := hk c; rw [ha]; exact Subalgebra.algebraMap_mem _ a
  have hiff : ∀ x, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ↔ IsIntegral Sk x := fun x =>
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.mem_secondBlowupChart_iff x).trans ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.isIntegral_of_forall_mem hAS, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.isIntegral_of_forall_mem hSA⟩
  have hFG : Sk.FG := ⟨G, rfl⟩
  have hFrac : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField Sk := by
    intro x
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    refine ⟨algebraMap A (FractionRing A) p, hAS _ (Subalgebra.algebraMap_mem _ p),
      algebraMap A (FractionRing A) q, hAS _ (Subalgebra.algebraMap_mem _ q), ?_, rfl⟩
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)
  obtain ⟨Y, hYi, hY⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.exists_finset_span_integralClosure_of_fg hFG hFrac
  refine ⟨G ∪ Y, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le fun y hy => ?_
    show y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h | h
    · rcases Finset.mem_union.1 h with h' | h'
      · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h'
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart b
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.ratioGenerators_subset (Finset.mem_coe.2 h')
    · exact (hiff y).2 (hYi y h)
  · intro x hx
    have hx' : x ∈ Submodule.span Sk (Y : Set (FractionRing A)) := hY x ((hiff x).1 hx)
    have hSkle : Sk ≤ Algebra.adjoin k ((G ∪ Y : Finset (FractionRing A)) : Set (FractionRing A)) :=
      Algebra.adjoin_mono (by intro z hz; exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hz)))
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ hy))
    | zero => exact Subalgebra.zero_mem _
    | add y z _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
    | smul s y _ h1 => exact Subalgebra.mul_mem _ (hSkle s.2) h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.fg_and_fractionField_adjoinInv (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (hfin : ∃ T : Finset A, ∀ a : A, algebraMap A (FractionRing A) a ∈
      Algebra.adjoin k (algebraMap A (FractionRing A) '' (T : Set A))) (F : FractionRing A)
    (hk' : ∀ c : k, algebraMap k (FractionRing A) c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk').FG ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk') := by
  have hk'' : ∀ c : k, algebraMap k (FractionRing A) c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := fun c => by
    obtain ⟨a, ha⟩ := hk c; rw [ha]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a
  have hX := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.fg_secondBlowupChart (La := La) (Ls := Ls) (Lb := Lb) (Le := Le) (N := N) (i₁ := i₁) (l₁ := l₁) hk hfin hk''
  have heq : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk' =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) hk'' ⊔ Algebra.adjoin k {F⁻¹} := by
    apply SetLike.ext'
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_toFieldSubalgebra]
    have e1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) hk'' ⊔ Algebra.adjoin k {F⁻¹} =
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ : Set (FractionRing A)) ∪ {F⁻¹}) := by
      rw [Algebra.adjoin_union]
      congr 1
      exact (Algebra.adjoin_eq (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) hk'')).symm
    rw [e1, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_adjoin_field_eq_adjoin_base hk _ _ (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a)]
    rfl
  have hfg : (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk').FG := by
    rw [heq]; exact hX.sup ⟨{F⁻¹}, by rw [Finset.coe_singleton]⟩
  refine ⟨hfg, fun x => ?_⟩
  · obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hq0 : algebraMap A (FractionRing A) q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    have hp : algebraMap A (FractionRing A) p ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk' :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra.2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart p))
    have hq' : algebraMap A (FractionRing A) q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk' :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra.2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart q))
    refine ⟨algebraMap A (FractionRing A) p, hp, algebraMap A (FractionRing A) q, hq', hq0, ?_⟩
    rw [div_mul_cancel₀ _ hq0]

end

end Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.SecondBlowupFiniteness

import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.Statements
namespace Desingularization.WeakFactorization.GoodToricPoint

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

theorem isUnitIn_mono {O R : Subalgebra k K} (h : O ≤ R) {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn O a) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  obtain ⟨h1, h2, h3⟩ := ha
  exact ⟨h h1, h2, h h3⟩

theorem isUnitIn_one (O : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn O 1 := by
  refine ⟨O.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact O.one_mem

theorem exists_div_of_mem_adjoin {A₀ O : Subalgebra k K} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A₀ O) (S : Set K) {c : K}
    (hc : c ∈ Algebra.adjoin k ((O : Set K) ∪ S)) :
    ∃ a ∈ Algebra.adjoin k ((A₀ : Set K) ∪ S), ∃ t ∈ A₀, _root_.Desingularization.LogRegularModels.IsUnitIn O t ∧ c = a / t := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, t, ht, htu, rfl⟩ := hO.2 x hx
      exact ⟨a, Algebra.subset_adjoin (Or.inl ha), t, ht, htu, rfl⟩
    · exact ⟨x, Algebra.subset_adjoin (Or.inr hx), 1, A₀.one_mem, isUnitIn_one O, (div_one x).symm⟩
  | algebraMap r =>
    exact ⟨algebraMap k K r, Subalgebra.algebraMap_mem _ r, 1, A₀.one_mem, isUnitIn_one O, (div_one _).symm⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, t, ht, htu, rfl⟩ := ihx
    obtain ⟨b, hb, s, hs, hsu, rfl⟩ := ihy
    refine ⟨a * s + b * t, ?_, t * s, A₀.mul_mem ht hs, isUnitIn_mul htu hsu, ?_⟩
    · have ht' : t ∈ Algebra.adjoin k ((A₀ : Set K) ∪ S) := Algebra.subset_adjoin (Or.inl ht)
      have hs' : s ∈ Algebra.adjoin k ((A₀ : Set K) ∪ S) := Algebra.subset_adjoin (Or.inl hs)
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hs') (Subalgebra.mul_mem _ hb ht')
    · rw [div_add_div _ _ htu.2.1 hsu.2.1, mul_comm t b]
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha, t, ht, htu, rfl⟩ := ihx
    obtain ⟨b, hb, s, hs, hsu, rfl⟩ := ihy
    exact ⟨a * b, Subalgebra.mul_mem _ ha hb, t * s, A₀.mul_mem ht hs, isUnitIn_mul htu hsu,
      (div_mul_div_comm a t b s)⟩

theorem mem_spec_adjoin_of_localization (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A₀ O R : Subalgebra k K} (hO : O ∈ _root_.Desingularization.LogRegularModels.spec A₀) (S : Set K)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((O : Set K) ∪ S))) :
    R ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A₀ : Set K) ∪ S)) := by
  have hO' := (hB.spec_iff.1 hO).2
  obtain ⟨hRloc, hRle, hRdiv⟩ := hB.spec_iff.1 hR
  have hOR : O ≤ R := fun x hx => hRle (Algebra.subset_adjoin (Or.inl hx))
  have hle : Algebra.adjoin k ((A₀ : Set K) ∪ S) ≤ Algebra.adjoin k ((O : Set K) ∪ S) :=
    Algebra.adjoin_mono (Set.union_subset_union_left S hO'.1)
  refine hB.spec_iff.2 ⟨hRloc, le_trans hle hRle, ?_⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRdiv x hx
  obtain ⟨a', ha', t, ht, htu, rfl⟩ := exists_div_of_mem_adjoin hO' S ha
  obtain ⟨b', hb', s, hs, hsu, hbeq⟩ := exists_div_of_mem_adjoin hO' S hb
  have hsne : s ≠ 0 := hsu.2.1
  have hb'eq : b' = b * s := by rw [hbeq, div_mul_cancel₀ _ hsne]
  have htA : t ∈ Algebra.adjoin k ((A₀ : Set K) ∪ S) := Algebra.subset_adjoin (Or.inl ht)
  have hsA : s ∈ Algebra.adjoin k ((A₀ : Set K) ∪ S) := Algebra.subset_adjoin (Or.inl hs)
  refine ⟨a' * s, Subalgebra.mul_mem _ ha' hsA, t * b', Subalgebra.mul_mem _ htA hb', ?_, ?_⟩
  · rw [hb'eq]
    exact isUnitIn_mul (isUnitIn_mono hOR htu) (isUnitIn_mul hbu (isUnitIn_mono hOR hsu))
  · rw [hbeq, div_div_div_eq]

end Desingularization.WeakFactorization.GoodToricPoint

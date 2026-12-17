import Desingularization.WeakFactorization.ChamberResolution.ChamberPeriod
import Desingularization.WeakFactorization.WeightedModels.GeneratorsAndToricPoints
import Desingularization.WeakFactorization.FreeFactorSplitting.MonomialArithmetic
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels
open scoped Pointwise

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def pointwiseProduct (A B : Set K) : Set K := {f | ∃ a ∈ A, ∃ b ∈ B, f = a * b}

theorem pointwiseProduct_subset {R : Subalgebra k K} {A B : Set K} (hA : A ⊆ R) (hB : B ⊆ R) : pointwiseProduct A B ⊆ R := by
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (hA ha) (hB hb)

theorem idealSpan_pointwiseProduct {R : Subalgebra k K} {A B : Set K} (hA : A ⊆ R) (hB : B ⊆ R) :
    idealOf R (pointwiseProduct A B) = idealOf R A * idealOf R B := by
  show Ideal.span {r : R | (r : K) ∈ pointwiseProduct A B} =
    Ideal.span {r : R | (r : K) ∈ A} * Ideal.span {r : R | (r : K) ∈ B}
  rw [Ideal.span_mul_span']
  congr 1
  ext r
  simp only [pointwiseProduct, Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨⟨a, hA ha⟩, ha, ⟨b, hB hb⟩, hb, ?_⟩
    apply Subtype.ext
    exact hab.symm
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

private theorem mem_idealOf_iff {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) (r : R) :
    r ∈ idealOf R X ↔ (r : K) ∈ Submodule.span R X := by
  have hmap : Submodule.map (Algebra.linearMap R K) (idealOf R X) = Submodule.span R X := by
    show Submodule.map (Algebra.linearMap R K) (Submodule.span R {r : R | (r : K) ∈ X}) = _
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hX hx⟩, hx, rfl⟩
  constructor
  · intro h
    rw [← hmap]
    exact Submodule.mem_map_of_mem h
  · intro h
    rw [← hmap] at h
    obtain ⟨y, hy, hyr⟩ := h
    have hyr' : y = r := Subtype.ext hyr
    rw [← hyr']
    exact hy

private theorem aux_mem_radical_iff {R : Subalgebra k K} {Z : Set K} (hZ : Z ⊆ R) (r : R) :
    (r : K) ∈ _root_.Desingularization.LogRegularModels.radical R Z ↔ r ∈ (idealOf R Z).radical := by
  show ((r : K) ∈ R ∧ ∃ n : ℕ, (r : K) ^ n ∈ (Submodule.span R Z : Set K)) ↔ ∃ n : ℕ, r ^ n ∈ idealOf R Z
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, (mem_idealOf_iff hZ (r ^ n)).2 (by simpa using hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨r.2, n, by simpa using (mem_idealOf_iff hZ (r ^ n)).1 hn⟩

private theorem radical_eq_iff {R : Subalgebra k K} {X Y : Set K} (hX : X ⊆ R) (hY : Y ⊆ R) :
    _root_.Desingularization.LogRegularModels.radical R X = _root_.Desingularization.LogRegularModels.radical R Y ↔ (idealOf R X).radical = (idealOf R Y).radical := by
  constructor
  · intro h
    ext r
    rw [← aux_mem_radical_iff hX, ← aux_mem_radical_iff hY, h]
  · intro h
    ext f
    constructor
    · intro hf
      have hfR : f ∈ R := by
        unfold _root_.Desingularization.LogRegularModels.radical at hf
        exact hf.1
      have h1 := (aux_mem_radical_iff hX ⟨f, hfR⟩).1 hf
      rw [h] at h1
      exact (aux_mem_radical_iff hY ⟨f, hfR⟩).2 h1
    · intro hf
      have hfR : f ∈ R := by
        unfold _root_.Desingularization.LogRegularModels.radical at hf
        exact hf.1
      have h1 := (aux_mem_radical_iff hY ⟨f, hfR⟩).1 hf
      rw [← h] at h1
      exact (aux_mem_radical_iff hX ⟨f, hfR⟩).2 h1

theorem ideal_radical_eq_of_radical_eq {R : Subalgebra k K} {X Y : Set K} (hX : X ⊆ R) (hY : Y ⊆ R) (h : _root_.Desingularization.LogRegularModels.radical R X = _root_.Desingularization.LogRegularModels.radical R Y) :
    (idealOf R X).radical = (idealOf R Y).radical := by
  exact (radical_eq_iff hX hY).1 h

theorem radical_pointwiseProduct_congr {R : Subalgebra k K} {A B A' B' : Set K} (hA : A ⊆ R) (hB : B ⊆ R) (hA' : A' ⊆ R)
    (hB' : B' ⊆ R) (eA : _root_.Desingularization.LogRegularModels.radical R A = _root_.Desingularization.LogRegularModels.radical R A') (eB : _root_.Desingularization.LogRegularModels.radical R B = _root_.Desingularization.LogRegularModels.radical R B') :
    _root_.Desingularization.LogRegularModels.radical R (pointwiseProduct A B) = _root_.Desingularization.LogRegularModels.radical R (pointwiseProduct A' B') := by
  rw [radical_eq_iff (pointwiseProduct_subset hA hB) (pointwiseProduct_subset hA' hB'),
    idealSpan_pointwiseProduct hA hB, idealSpan_pointwiseProduct hA' hB', Ideal.radical_mul,
    Ideal.radical_mul, (radical_eq_iff hA hA').1 eA, (radical_eq_iff hB hB').1 eB]

theorem radical_subset_of_subset {R : Subalgebra k K} {X Y : Set K} (hX : X ⊆ R) (hY : Y ⊆ R) (h : X ⊆ _root_.Desingularization.LogRegularModels.radical R Y) :
    _root_.Desingularization.LogRegularModels.radical R X ⊆ _root_.Desingularization.LogRegularModels.radical R Y := by
  have hle : idealOf R X ≤ (idealOf R Y).radical := by
    show Ideal.span {r : R | (r : K) ∈ X} ≤ _
    rw [Ideal.span_le]
    intro r hr
    exact (aux_mem_radical_iff hY r).1 (h hr)
  intro f hf
  have hfR : f ∈ R := by
    unfold _root_.Desingularization.LogRegularModels.radical at hf
    exact hf.1
  have h1 := (aux_mem_radical_iff hX ⟨f, hfR⟩).1 hf
  have h2 : (⟨f, hfR⟩ : R) ∈ (idealOf R Y).radical := by
    have h3 := Ideal.radical_mono hle h1
    rwa [Ideal.radical_idem] at h3
  exact (aux_mem_radical_iff hY ⟨f, hfR⟩).2 h2

theorem subset_radical {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : X ⊆ _root_.Desingularization.LogRegularModels.radical R X := by
  intro f hf
  show f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R X
  refine ⟨hX hf, 1, ?_⟩
  rw [pow_one]
  exact Submodule.subset_span hf

private theorem aux_span_subset_span_of_le {R1 R : Subalgebra k K} (h : R1 ≤ R) (Y : Set K) :
    (Submodule.span R1 Y : Set K) ⊆ (Submodule.span R Y : Set K) := by
  let N : Submodule R1 K :=
    { carrier := (Submodule.span R Y : Set K)
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun c x hx => Submodule.smul_mem (Submodule.span R Y) (⟨c, h c.2⟩ : R) hx }
  have hle : Submodule.span R1 Y ≤ N := Submodule.span_le.2 Submodule.subset_span
  exact fun x hx => hle hx

theorem radical_eq_of_le {R1 R : Subalgebra k K} (h : R1 ≤ R) {X Y : Set K} (hX : X ⊆ R1) (hY : Y ⊆ R1)
    (e : _root_.Desingularization.LogRegularModels.radical R1 X = _root_.Desingularization.LogRegularModels.radical R1 Y) : _root_.Desingularization.LogRegularModels.radical R X = _root_.Desingularization.LogRegularModels.radical R Y := by
  have hXR : X ⊆ R := fun x hx => h (hX hx)
  have hYR : Y ⊆ R := fun x hx => h (hY hx)
  have mono : ∀ Z : Set K, _root_.Desingularization.LogRegularModels.radical R1 Z ⊆ _root_.Desingularization.LogRegularModels.radical R Z := by
    intro Z f hf
    unfold _root_.Desingularization.LogRegularModels.radical at hf ⊢
    obtain ⟨hf1, n, hn⟩ := hf
    exact ⟨h hf1, n, aux_span_subset_span_of_le h Z hn⟩
  apply Set.Subset.antisymm
  · apply radical_subset_of_subset hXR hYR
    intro x hx
    apply mono
    rw [← e]
    exact subset_radical hX hx
  · apply radical_subset_of_subset hYR hXR
    intro x hx
    apply mono
    rw [e]
    exact subset_radical hY hx

theorem span_eq_one_of_one_mem {R : Subalgebra k K} {X : Set K} (h1 : (1 : K) ∈ X) (hX : X ⊆ R) :
    Submodule.span R X = 1 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact Submodule.mem_one.2 ⟨⟨x, hX hx⟩, rfl⟩
  · rw [Submodule.one_eq_span]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)

theorem coe_one_submodule (R : Subalgebra k K) : (((1 : Submodule R K)) : Set K) = (R : Set K) := by
  ext x
  rw [SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem degreeIdealProd_eq_prod (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S : Finset ℤ) (R : Subalgebra k K) :
    idealProduct a S R = ((∏ l ∈ S, Submodule.span R (a l R) : Submodule R K) : Set K) := by
  rw [Submodule.prod_span]
  unfold idealProduct _root_.Desingularization.LogRegularModels.spanIn
  congr 2
  ext f
  rw [Set.mem_finsetProd]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun hl => hg _ hl, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun l hl => hg hl, rfl⟩

theorem degreeIdealProd_congr {a b : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S : Finset ℤ} {R : Subalgebra k K} (h : ∀ l ∈ S, a l R = b l R) :
    idealProduct a S R = idealProduct b S R := by
  rw [degreeIdealProd_eq_prod, degreeIdealProd_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [h l hl]

theorem degreeIdealProd_empty (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : idealProduct a ∅ R = (R : Set K) := by
  rw [degreeIdealProd_eq_prod, Finset.prod_empty, coe_one_submodule]

theorem degreeIdealProd_insert_of_one_mem {a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S : Finset ℤ} {l0 : ℤ} {R : Subalgebra k K} (hl : l0 ∉ S)
    (h1 : (1 : K) ∈ a l0 R) (hsub : a l0 R ⊆ R) : idealProduct a (insert l0 S) R = idealProduct a S R := by
  rw [degreeIdealProd_eq_prod, degreeIdealProd_eq_prod, Finset.prod_insert hl,
    span_eq_one_of_one_mem h1 hsub, one_mul]

theorem span_products_eq_mul_span (R : Subalgebra k K) (X Y : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} =
      ((Submodule.span R X * Submodule.span R Y : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (C : ToricChart k K)

theorem monomial_sum (S : Finset ℤ) (g : ℤ → (Fin C.dim → ℤ)) : C.monomial (∑ l ∈ S, g l) = ∏ l ∈ S, C.monomial (g l) := by
  simp only [ToricChart.monomial, ofAdd_sum, map_prod, Units.coe_prod]

theorem image_monomial_prodSet (Q : Set (Fin C.dim → ℤ)) (S : Finset ℤ) :
    C.monomial '' C.weightProductExponents Q S = ∏ l ∈ S, C.monomial '' {m | m ∈ Q ∧ C.weight m = l} := by
  classical
  ext f
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨m, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨fun l => C.monomial (g l), fun {l} hl => ⟨g l, hg l hl, rfl⟩, ?_⟩
    rw [monomial_sum]
  · rintro ⟨g, hg, rfl⟩
    choose! e he he' using fun l (hl : l ∈ S) => hg hl
    refine ⟨∑ l ∈ S, e l, ⟨e, fun l hl => he l hl, rfl⟩, ?_⟩
    rw [monomial_sum]
    exact Finset.prod_congr rfl fun l hl => he' l hl

theorem span_image_monomial_prodSet (Q : Set (Fin C.dim → ℤ)) (S : Finset ℤ) (R : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' C.weightProductExponents Q S) =
      idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (C.monomial '' {m | m ∈ Q ∧ C.weight m = l})) S R := by
  rw [degreeIdealProd_eq_prod]
  simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_span]
  rw [image_monomial_prodSet, Submodule.prod_span]

private theorem aux_monomial_add (m n : Fin C.dim → ℤ) :
    C.monomial (m + n) = C.monomial m * C.monomial n := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem image_monomial_boundaryProd (Q : Set (Fin C.dim → ℤ)) (Inv : Finset (Fin C.dim)) (S : Finset ℤ) :
    C.monomial '' C.boundaryWeightProductExponentsOff Q Inv S = pointwiseProduct (C.monomial '' C.boundaryExponentsOff Q Inv) (C.monomial '' C.weightProductExponents Q S) := by
  ext f
  constructor
  · rintro ⟨m, ⟨m1, h1, m2, h2, rfl⟩, rfl⟩
    exact ⟨C.monomial m1, ⟨m1, h1, rfl⟩, C.monomial m2, ⟨m2, h2, rfl⟩, aux_monomial_add C m1 m2⟩
  · rintro ⟨a, ⟨m1, h1, rfl⟩, b, ⟨m2, h2, rfl⟩, rfl⟩
    exact ⟨m1 + m2, ⟨m1, h1, m2, h2, rfl⟩, aux_monomial_add C m1 m2⟩

end

end Desingularization.WeakFactorization.ChamberResolution

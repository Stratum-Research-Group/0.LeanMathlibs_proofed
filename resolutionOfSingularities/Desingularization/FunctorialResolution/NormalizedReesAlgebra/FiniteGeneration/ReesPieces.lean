import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.FinitenessOnMinimalPrimes
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
universe u

section

open Polynomial
open scoped nonZeroDivisors

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (𝔈 : Submodule A K) (IS : Ideal A) (ν : ℕ × ℕ) : Submodule A K := 𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_add (𝔈 : Submodule A K) (IS : Ideal A) (a b : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS (a + b) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS a * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS b := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece, Prod.fst_add, Prod.snd_add, pow_add]; ring

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_one_zero (𝔈 : Submodule A K) (IS : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS (1, 0) = 𝔈 := by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_zero_one (𝔈 : Submodule A K) (IS : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS (0, 1) = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_eq (𝔈 : Submodule A K) (IS : Ideal A) (ν : ℕ × ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS ν = 𝔈 ^ ν.1 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ ν.2 := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece, pow_add, mul_pow]; ring

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.one_le_reesPiece (𝔈 : Submodule A K) (IS : Ideal A) : (1 : Submodule A K) ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS 0 := by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg [IsNoetherianRing A] (I : Ideal A) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) I).FG :=
  (IsNoetherian.noetherian I).map _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.fg_finsetProd {ι : Type*} (s : Finset ι) (X : ι → Submodule A K) (h : ∀ i ∈ s, (X i).FG) :
    (∏ i ∈ s, X i).FG := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Submodule.one_eq_span]; exact Submodule.fg_span_singleton 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule {ι : Type*} (s : Finset ι) (X : ι → Submodule A K) (x : ι → K)
    (h : ∀ i ∈ s, x i ∈ X i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, X i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mul_finsetSup_le {ι : Type*} (X Y : Submodule A K) (s : Finset ι) (f : ι → Submodule A K)
    (h : ∀ i ∈ s, X * f i ≤ Y) : X * s.sup f ≤ Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Submodule.mul_sup]
    exact sup_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings (ν : ℕ × ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (ν.1 + 1) ×ˢ Finset.range (ν.2 + 1)) ×ˢ (Finset.range (ν.1 + 1) ×ˢ Finset.range (ν.2 + 1))).filter
    fun p => p.1 + p.2 = ν

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings {ν : ℕ × ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} : p ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings ν ↔ p.1 + p.2 = ν := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro rfl
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_monomial (ν κ : ℕ × ℕ) (x : K) : (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x).coeff κ = if ν = κ then x else 0 := by
  classical
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_mem_of_mem_adjoin (N : ℕ × ℕ → Submodule A K) (h0 : (1 : Submodule A K) ≤ N 0)
    (hmul : ∀ a b, N a * N b ≤ N (a + b)) (s : Set (AddMonoidAlgebra K (ℕ × ℕ)))
    (hs : ∀ x ∈ s, ∀ κ, x.coeff κ ∈ N κ) : ∀ z ∈ Algebra.adjoin A s, ∀ κ, z.coeff κ ∈ N κ := by
  classical
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a =>
    intro κ
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.algebraMap_eq_bigradedMonomial_zero, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_monomial]
    split_ifs with h
    · subst h; exact h0 (Submodule.mem_one.2 ⟨a, rfl⟩)
    · exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro κ; rw [AddMonoidAlgebra.coeff_add]; exact Submodule.add_mem _ (hx κ) (hy κ)
  | mul x y _ _ hx hy =>
    intro κ
    rw [AddMonoidAlgebra.coeff_mul_antidiag x y κ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings κ) (fun {p} => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings)]
    refine Submodule.sum_mem _ fun p hp => ?_
    have := hmul p.1 p.2 (Submodule.mul_mem_mul (hx p.1) (hy p.2))
    rwa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings.1 hp] at this

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCoefficientSubmodule (N : ℕ × ℕ → Submodule A K) (q : AddMonoidAlgebra K (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    Submodule A K :=
  N q.2.1 * Submodule.span A {q.1.coeff q.2.2}

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound (N : ℕ × ℕ → Submodule A K)
    (T : Finset (AddMonoidAlgebra K (ℕ × ℕ))) (ν : ℕ × ℕ) : Submodule A K :=
  (T ×ˢ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings ν).sup (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCoefficientSubmodule N)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_mem_of_mem_span (N : ℕ × ℕ → Submodule A K)
    (h0 : (1 : Submodule A K) ≤ N 0) (hmul : ∀ a b, N a * N b ≤ N (a + b))
    (R : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) (hR : ∀ z ∈ R, ∀ κ, z.coeff κ ∈ N κ)
    (T : Finset (AddMonoidAlgebra K (ℕ × ℕ))) :
    ∀ z ∈ Submodule.span R (T : Set (AddMonoidAlgebra K (ℕ × ℕ))), ∀ ν, z.coeff ν ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T ν := by
  have hW : ∀ a b, N a * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T b ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T (a + b) := by
    intro a b
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mul_finsetSup_le _ _ _ _ fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    show N a * (N q.2.1 * Submodule.span A {q.1.coeff q.2.2}) ≤ _
    rw [← mul_assoc]
    have hq' : (q.1, (a + q.2.1, q.2.2)) ∈ T ×ˢ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings (a + b) := by
      refine Finset.mem_product.2 ⟨hq1, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings.2 ?_⟩
      have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings.1 hq2
      show a + q.2.1 + q.2.2 = a + b
      rw [add_assoc, this]
    have h1 : N a * N q.2.1 * Submodule.span A {q.1.coeff q.2.2} ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCoefficientSubmodule N (q.1, (a + q.2.1, q.2.2)) :=
      Submodule.mul_le.2 fun x hx s hs => Submodule.mul_mem_mul (hmul _ _ hx) hs
    exact h1.trans (Finset.le_sup (f := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCoefficientSubmodule N) hq')
  intro z hz
  induction hz using Submodule.span_induction with
  | mem t ht =>
    intro ν
    have hq : (t, ((0 : ℕ × ℕ), ν)) ∈ T ×ˢ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings ν :=
      Finset.mem_product.2 ⟨ht, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings.2 (zero_add ν)⟩
    refine Finset.le_sup (f := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCoefficientSubmodule N) hq ?_
    show t.coeff ν ∈ N 0 * Submodule.span A {t.coeff ν}
    have := Submodule.mul_mem_mul (h0 (Submodule.mem_one.2 ⟨1, map_one _⟩))
      (Submodule.mem_span_singleton_self (R := A) (t.coeff ν))
    rwa [one_mul] at this
  | zero => intro ν; rw [AddMonoidAlgebra.coeff_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro ν; rw [AddMonoidAlgebra.coeff_add]; exact Submodule.add_mem _ (hx ν) (hy ν)
  | smul c x _ hx =>
    intro ν
    have e : c • x = (c : AddMonoidAlgebra K (ℕ × ℕ)) * x := rfl
    rw [e, AddMonoidAlgebra.coeff_mul_antidiag _ x ν (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.degreeSplittings ν) (fun {p} => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings)]
    refine Submodule.sum_mem _ fun p hp => ?_
    have := hW p.1 p.2 (Submodule.mul_mem_mul (hR c c.2 p.1) (hx p.2))
    rwa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_degreeSplittings.1 hp] at this

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces

import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace HomogeneousAdjoin

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ}

theorem eq_zero_or_eq_summand_of_mem_piece (G : TorusGrading k L j) {α : Type*} (T : Finset α) (w : α → (Fin j → ℤ))
    (hw : Function.Injective w) (y : α → L) (hy : ∀ e ∈ T, y e ∈ G.pc (w e)) {x : L} {l' : Fin j → ℤ}
    (hx : x ∈ G.pc l') (hs : x = ∑ e ∈ T, y e) :
    x = 0 ∨ ∃ e ∈ T, w e = l' ∧ x = y e := by
  classical
  by_cases h : ∃ e ∈ T, w e = l'
  · obtain ⟨e, he, hwe⟩ := h
    right
    refine ⟨e, he, hwe, ?_⟩
    have h1 : x - y e = ∑ d ∈ T.erase e, y d := by
      rw [hs, ← Finset.add_sum_erase T y he]; ring
    have h2 : x - y e ∈ ⨆ (d) (_ : d ≠ l'), G.pc d := by
      rw [h1]; refine Submodule.sum_mem _ fun d hd => ?_
      have hne : w d ≠ l' := fun h' => (Finset.ne_of_mem_erase hd) (hw (h'.trans hwe.symm))
      exact (le_iSup₂_of_le (w d) hne le_rfl : G.pc (w d) ≤ _) (hy d (Finset.mem_of_mem_erase hd))
    have h3 : x - y e ∈ G.pc l' := Submodule.sub_mem _ hx (hwe ▸ hy e he)
    exact sub_eq_zero.1 ((Submodule.disjoint_def.1 (G.indep l')) _ h3 h2)
  · left
    push Not at h
    have h2 : x ∈ ⨆ (d) (_ : d ≠ l'), G.pc d := by
      rw [hs]; refine Submodule.sum_mem _ fun d hd => ?_
      exact (le_iSup₂_of_le (w d) (h d hd) le_rfl : G.pc (w d) ≤ _) (hy d hd)
    exact (Submodule.disjoint_def.1 (G.indep l')) _ hx h2

theorem mul_mem_iSup_piece_inf (G : TorusGrading k L j) (A : Subalgebra k L) {x y : L}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) (hy : y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) :
    x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := by
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule A)
    (motive := fun x => x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) hx ?_ ?_ ?_
  · intro l x hx
    refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule A)
      (motive := fun y => x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) hy ?_ ?_ ?_
    · intro l' y hy
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
      exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule A) (l + l'))
        (Submodule.mem_inf.2 ⟨G.mul _ _ _ _ hx1 hy1, A.mul_mem hx2 hy2⟩)
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro y₁ y₂ h1 h2; simp only [mul_add]; exact Submodule.add_mem _ h1 h2
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro x₁ x₂ h1 h2; simp only [add_mul]; exact Submodule.add_mem _ h1 h2

theorem isHomogeneous_adjoin (G : TorusGrading k L j) (T : Set L) (hT : ∀ t ∈ T, ∃ d, t ∈ G.pc d)
    (h0 : ∀ r : k, algebraMap k L r ∈ G.pc 0) : G.IsHomogeneous (Algebra.adjoin k T) := by
  intro x hx
  rw [Subalgebra.mem_toSubmodule] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := hT x hx
    exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k T)) d)
      (Submodule.mem_inf.2 ⟨hd, Algebra.subset_adjoin hx⟩)
  | algebraMap r =>
    exact (le_iSup (fun l => G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k T)) 0)
      (Submodule.mem_inf.2 ⟨h0 r, Subalgebra.algebraMap_mem _ r⟩)
  | add x y _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_iSup_piece_inf G _ h1 h2

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem exists_eq_sum_monomial_of_mem_adjoin (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') {x : K'}
    (hx : x ∈ Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v)) :
    ∃ (T : Finset (Fin l →₀ ℕ)) (c : (Fin l →₀ ℕ) → K), (∀ e, c e ∈ A) ∧
      x = ∑ e ∈ T, algebraMap K K' (c e) * ∏ i, v i ^ e i := by
  let φ : MvPolynomial (Fin l) A →+* K' :=
    MvPolynomial.eval₂Hom ((algebraMap K K').comp (A.val : A →+* K)) v
  let T : Subalgebra k K' := { φ.range with
    algebraMap_mem' := fun r => ⟨MvPolynomial.C (algebraMap k A r), by
      show MvPolynomial.eval₂Hom ((algebraMap K K').comp (A.val : A →+* K)) v
        (MvPolynomial.C (algebraMap k A r)) = algebraMap k K' r
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, IsScalarTower.algebraMap_apply k K K' r]
      rfl⟩ }
  have hle : Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v) ≤ T := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hy
      exact ⟨MvPolynomial.C ⟨a, ha⟩, by
        show MvPolynomial.eval₂Hom ((algebraMap K K').comp (A.val : A →+* K)) v (MvPolynomial.C ⟨a, ha⟩) = _
        rw [MvPolynomial.eval₂Hom_C]; rfl⟩
    · rintro y ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, MvPolynomial.eval₂Hom_X' _ _ _⟩
  obtain ⟨q, hq⟩ := hle hx
  refine ⟨q.support, fun e => ((q.coeff e : A) : K), fun e => (q.coeff e).2, ?_⟩
  rw [← hq]
  show MvPolynomial.eval₂ ((algebraMap K K').comp (A.val : A →+* K)) v q = _
  rw [MvPolynomial.eval₂_eq']
  rfl

theorem exists_ne_zero_mul_mem_adjoin_of_mem_adjoin (A : Subalgebra k K) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {l : ℕ}
    (v : Fin l → K') {y : K'} (hy : y ∈ Algebra.adjoin K (Set.range v)) :
    ∃ d ∈ A, d ≠ 0 ∧ algebraMap K K' d * y ∈
      Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v) := by
  set B := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v) with hB
  have hup : ∀ a ∈ A, algebraMap K K' a ∈ B := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1, A.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr hx)⟩
  | algebraMap c =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA c
    refine ⟨b, hb, hb0, ?_⟩
    have e : b * (a / b) = a := by field_simp
    rw [← map_mul, e]; exact hup a ha
  | add x y _ _ h1 h2 =>
    obtain ⟨d1, hd1, hd10, h1⟩ := h1
    obtain ⟨d2, hd2, hd20, h2⟩ := h2
    refine ⟨d1 * d2, A.mul_mem hd1 hd2, mul_ne_zero hd10 hd20, ?_⟩
    have e : algebraMap K K' (d1 * d2) * (x + y) = algebraMap K K' d2 * (algebraMap K K' d1 * x) +
        algebraMap K K' d1 * (algebraMap K K' d2 * y) := by rw [map_mul]; ring
    rw [e]; exact B.add_mem (B.mul_mem (hup _ hd2) h1) (B.mul_mem (hup _ hd1) h2)
  | mul x y _ _ h1 h2 =>
    obtain ⟨d1, hd1, hd10, h1⟩ := h1
    obtain ⟨d2, hd2, hd20, h2⟩ := h2
    refine ⟨d1 * d2, A.mul_mem hd1 hd2, mul_ne_zero hd10 hd20, ?_⟩
    have e : algebraMap K K' (d1 * d2) * (x * y) = (algebraMap K K' d1 * x) * (algebraMap K K' d2 * y) := by
      rw [map_mul]; ring
    rw [e]; exact B.mul_mem h1 h2

end

end HomogeneousAdjoin

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

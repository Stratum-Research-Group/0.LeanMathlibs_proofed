import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransforms
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalWeightZero
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coeff_coordinate_mul (D : Fin r) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h).coeff (m + Pi.single D 1) = h.coeff m := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, mul_comm, coeff_mul_single_apply, add_neg_cancel_right, mul_one]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_weightZeroSubalgebra {D : Fin r} {w : Fin r → ℤ} (hw : w D = 0) (c : K) : (single w c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff]
  intro n hn
  rw [coeff_single] at hn
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hn), hw]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_weightZero_of_coordinate_mul {D D'' : Fin r} (hDD : D'' ≠ D) {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D'' * h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) :
    h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at hu ⊢
  intro m hm
  have h1 : m + Pi.single D'' 1 ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D'' * h).coeff.support := by
    rw [Finsupp.mem_support_iff, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coeff_coordinate_mul]
    exact Finsupp.mem_support_iff.1 hm
  have h2 := hu _ h1
  simpa [Pi.single_apply, Ne.symm hDD] using h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.eq_zero_of_coordinate_mul_mem {D : Fin r} {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hh : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : h = 0 := by
  by_contra hne
  have hc : h.coeff ≠ 0 := fun e => hne (by rw [← coeff_inj, e]; rfl)
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hc
  have hm' : m ∈ h.coeff.support := Finsupp.mem_support_iff.2 hm
  have h1 : m + Pi.single D 1 ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h).coeff.support := by
    rw [Finsupp.mem_support_iff, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coeff_coordinate_mul]
    exact hm
  have h2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff D _).1 hu _ h1
  have h3 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff D _).1 hh _ hm'
  simp [h3] at h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorIdeal_eq_zero_of_weightZero {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} (hY : Y ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) {c : K} {n : Fin r → ℤ}
    (hn : n D = 0) : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D Y c n, (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0 := by
  have hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted Y c n ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D :=
    Algebra.adjoin_le (Set.union_subset hY (Set.singleton_subset_iff.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_weightZeroSubalgebra (by simp [hn]) _)))
  intro z hz
  induction hz using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨N, h, hh, he, hN⟩ := hg
    have hgN : (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := Subalgebra.pow_mem _ (hY g.2) N
    rw [he] at hgN
    have h0 : h = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.eq_zero_of_coordinate_mul_mem (hoff hh) hgN
    rw [h0, mul_zero] at he
    exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hN)).1 he
  | zero => simp
  | add x y _ _ h1 h2 => rw [Subalgebra.coe_add, h1, h2, add_zero]
  | smul c x _ h => rw [smul_eq_mul, Subalgebra.coe_mul, h, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_eq_bot {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hT : ∀ x ∈ T, x = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T = ⊥ := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_eq_bot]
  intro x hx
  exact Subtype.ext (hT _ hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform_iff {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {a : K} {μ : Fin r → ℤ} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hf : single μ a ∈ X) {s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} :
    s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) ↔ s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G ∧ s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
  constructor
  · rintro ⟨h0, hsX, hsI⟩
    exact ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_strictTransformSet_of_mem_idealOfSet hf hsX hsI, ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X s).1 h0).2⟩
  · rintro ⟨hs, hW⟩
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform hs hW

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.monomialPower_neg_natCast {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) (N : ℕ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n (-(N : ℤ)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N := by
  induction N with
  | zero => rw [Nat.cast_zero, neg_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, pow_zero]
  | succ N ih =>
    rw [pow_succ, ← ih, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_eq_monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
    congr 1
    push_cast
    ring

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalWeightZero

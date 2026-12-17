import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff (D : Fin r) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D ↔ ∀ n ∈ f.coeff.support, n D = 0 := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ n hn
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapDomainAlgHom_apply] at hn
    have := Finsupp.mapDomain_support hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 this
    exact x.2
  · intro h
    refine ⟨comapDomain _ Subtype.val_injective f, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapDomainAlgHom_apply]
    apply mapDomain_comapDomain
    intro n hn
    exact ⟨⟨n, h n hn⟩, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous (D : Fin r) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) (hm : m D = 0) :
    f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff]
  intro n hn
  have : n = m := hf (Finset.mem_coe.2 hn)
  rw [this, hm]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R ↔ f ∈ R ∧ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (D : Fin r) (c : ℤ) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hf : f ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f ∈ R := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f)]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_directionProjection]
  split_ifs
  · exact hR f hf n
  · exact Subalgebra.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mem_weightZero (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hc : c = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff]
  intro n hn
  rw [Finsupp.mem_support_iff, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection] at hn
  split_ifs at hn with h
  · rw [h, hc]
  · exact absurd rfl hn

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_of_weightZero (D : Fin r) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 f = f := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at hf
  ext n
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]
  split_ifs with h
  · rfl
  · by_contra h'
    exact h (hf n (Finsupp.mem_support_iff.2 (Ne.symm h')))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mul_weightZero (D : Fin r) {a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 (a * b) = a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 b := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at ha
  rw [mul_comm a, mul_comm a, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component a, Finset.mul_sum, Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D 0 b (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n a), ha n hn, sub_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) := by
  intro f hf n
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff] at hf ⊢
  refine ⟨hR f hf.1 n, ?_⟩
  by_cases h0 : f.coeff n = 0
  · rw [h0, single_zero]
    exact Subalgebra.zero_mem _
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at hf ⊢
    intro q hq
    have : q = n := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single n (f.coeff n) (Finset.mem_coe.2 hq)
    rw [this]
    exact hf.2 n (Finsupp.mem_support_iff.2 h0)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower (cτ : K) (mτ : Fin r → ℤ) (a : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (a • mτ) (cτ ^ a)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add {cτ : K} (hc : cτ ≠ 0) (mτ : Fin r → ℤ) (a b : ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ b = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (a + b) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, single_mul_single, add_smul, zpow_add₀ hc]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero (cτ : K) (mτ : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ 0 = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, zero_smul, zpow_zero, one_def]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower (cτ : K) (mτ : Fin r → ℤ) (a : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ a) (a • mτ) :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} (hc : cτ ≠ 0) {mτ : Fin r → ℤ}
    (h1 : (single mτ cτ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cτ mτ ∈ R) (a : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ a ∈ R := by
  induction a using Int.induction_on with
  | zero =>
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero]
    exact Subalgebra.one_mem _
  | succ i ih =>
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
    refine Subalgebra.mul_mem _ ih ?_
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, one_smul, zpow_one]
  | pred i ih =>
    rw [sub_eq_add_neg, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
    refine Subalgebra.mul_mem _ ih ?_
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, neg_one_smul, zpow_neg_one]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers

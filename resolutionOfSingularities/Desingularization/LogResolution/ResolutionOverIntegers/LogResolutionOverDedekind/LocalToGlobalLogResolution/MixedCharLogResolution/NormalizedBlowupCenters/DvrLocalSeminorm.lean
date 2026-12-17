import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.DominatingDvr
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped WithZero NNReal
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem one_lt_two_nnreal : (1 : ℝ≥0) < 2 := one_lt_two

section
variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K]

noncomputable def realValuation (x : K) : ℝ :=
  ((WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal)
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K x) : ℝ≥0) : ℝ)

variable {A}

theorem realValuation_mul (x y : K) : realValuation (K := K) A (x * y) = realValuation A x * realValuation A y := by
  simp only [realValuation, map_mul, NNReal.coe_mul]

theorem realValuation_one : realValuation (K := K) A 1 = 1 := by
  simp only [realValuation, map_one, NNReal.coe_one]

theorem realValuation_nonneg (x : K) : 0 ≤ realValuation A x := NNReal.coe_nonneg _

theorem realValuation_eq_zero_iff (x : K) : realValuation A x = 0 ↔ x = 0 := by
  simp only [realValuation, NNReal.coe_eq_zero, map_eq_zero]

theorem withZeroMulIntToReal_monotone {a b : ℤᵐ⁰} (h : a ≤ b) :
    ((WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) a : ℝ≥0) : ℝ) ≤
      ((WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) b : ℝ≥0) : ℝ) :=
  NNReal.coe_le_coe.2 ((WithZeroMulInt.toNNReal_strictMono one_lt_two_nnreal).monotone h)

theorem realValuation_add_le_max (x y : K) : realValuation A (x + y) ≤ max (realValuation A x) (realValuation A y) := by
  have h := Valuation.map_add ((IsDiscreteValuationRing.maximalIdeal A).valuation K) x y
  rcases le_total ((IsDiscreteValuationRing.maximalIdeal A).valuation K x)
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K y) with h' | h'
  · rw [max_eq_right h'] at h
    exact (withZeroMulIntToReal_monotone h).trans (le_max_right _ _)
  · rw [max_eq_left h'] at h
    exact (withZeroMulIntToReal_monotone h).trans (le_max_left _ _)

theorem realValuation_le_one_iff (x : K) : realValuation A x ≤ 1 ↔ ∃ a : A, algebraMap A K a = x := by
  constructor
  · intro h
    apply IsDiscreteValuationRing.exists_lift_of_le_one
    have h' : WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal)
        ((IsDiscreteValuationRing.maximalIdeal A).valuation K x) ≤
        WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) 1 := by
      rw [map_one]; exact_mod_cast h
    exact (WithZeroMulInt.toNNReal_strictMono one_lt_two_nnreal).le_iff_le.1 h'
  · rintro ⟨a, rfl⟩
    have := withZeroMulIntToReal_monotone (valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal A) a)
    simpa [realValuation] using this

noncomputable def localSeminormOfDvr (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) : LocalSeminorm k K where
  R := ⊤
  v := realValuation A
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := realValuation_nonneg
  one := realValuation_one
  mul := fun x _ y _ => realValuation_mul x y
  add := fun x _ y _ => realValuation_add_le_max x y
  triv := fun c => (realValuation_le_one_iff _).2 (hk c)
  supp := fun x _ => by
    rw [realValuation_eq_zero_iff]
    exact ⟨fun h hu => hu.2.1 h, fun h => by by_contra h0; exact h ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

theorem localSeminormOfDvr_point (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) : (localSeminormOfDvr hk).R = ⊤ := rfl

theorem localSeminormOfDvr_toFun (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) (x : K) :
    (localSeminormOfDvr hk).v x = realValuation A x := rfl

end

theorem mem_point_of_point_eq_top {w : LocalSeminorm k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; exact Algebra.mem_top

theorem isCentredAt_of_subset {w : LocalSeminorm k K} (hw : w.R = ⊤) {O : Set K} (hO : ∀ x, w.v x ≤ 1 ↔ x ∈ O)
    {R : Subalgebra k K} (hRO : (R : Set K) ⊆ O) (hnon : ∀ f ∈ R, ¬ IsUnitIn R f → f ≠ 0 → f⁻¹ ∉ O) :
    w.IsCentredAt R := by
  refine ⟨by rw [hw]; exact le_top, fun f hf => ⟨(hO f).2 (hRO hf), ?_⟩⟩
  have h1 : ∀ x : K, x ≠ 0 → w.v x * w.v x⁻¹ = 1 := fun x hx => by
    rw [← w.mul _ (mem_point_of_point_eq_top hw _) _ (mem_point_of_point_eq_top hw _), mul_inv_cancel₀ hx, w.one]
  constructor
  · intro hlt hu
    have h2 := (hO _).2 (hRO hu.2.2)
    have h3 := h1 f hu.2.1
    nlinarith [w.nonneg f, w.nonneg f⁻¹]
  · intro hu
    by_cases h0 : f = 0
    · subst h0
      have : w.v 0 = 0 := (w.supp 0 (mem_point_of_point_eq_top hw 0)).2 (fun h => h.2.1 rfl)
      rw [this]; norm_num
    · have hgt : 1 < w.v f⁻¹ := lt_of_not_ge fun h => hnon f hf hu h0 ((hO _).1 h)
      have h3 := h1 f h0
      nlinarith [w.nonneg f, w.nonneg f⁻¹]

theorem exists_localSeminorm_of_dvr_valuationSubring (V : ValuationSubring K) [IsDiscreteValuationRing V] (hk : ∀ c : k, algebraMap k K c ∈ V) :
    ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ V :=
  ⟨localSeminormOfDvr (A := V) (fun c => ⟨⟨_, hk c⟩, rfl⟩), rfl, fun x => (realValuation_le_one_iff x).trans
    ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩⟩

theorem isFractionField_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsFractionField O := fun x => by
  rcases hO x with h | h
  · exact ⟨x, h, 1, O.one_mem, one_ne_zero, (div_one x).symm⟩
  · by_cases hx : x = 0
    · exact ⟨0, O.zero_mem, 1, O.one_mem, one_ne_zero, by simp [hx]⟩
    · exact ⟨1, O.one_mem, x⁻¹, h, inv_ne_zero hx, by rw [one_div, inv_inv]⟩

theorem exists_localSeminorm_of_dvr_subalgebra (O : Subalgebra k K) (hO : IsValuationSubalgebra O) [IsDiscreteValuationRing O] :
    ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ O := by
  have := LocalSubalgebra.isFractionRing_of_isFractionField (isFractionField_of_isValuationSubalgebra hO)
  exact ⟨localSeminormOfDvr (A := O) (fun c => ⟨algebraMap k O c, rfl⟩), rfl, fun x => (realValuation_le_one_iff x).trans
    ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩⟩

def toSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : Subalgebra k K :=
  { V.toSubring.toSubsemiring with algebraMap_mem' := h }

def toSubalgebraRingEquiv (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : V ≃+* toSubalgebra V h where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem toSubalgebra_isDiscreteValuationRing (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) [IsDiscreteValuationRing V] :
    IsDiscreteValuationRing (toSubalgebra V h) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (toSubalgebraRingEquiv V h)

theorem isValuationSubalgebra_toSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : IsValuationSubalgebra (toSubalgebra V h) :=
  fun x => V.mem_or_inv_mem x

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion

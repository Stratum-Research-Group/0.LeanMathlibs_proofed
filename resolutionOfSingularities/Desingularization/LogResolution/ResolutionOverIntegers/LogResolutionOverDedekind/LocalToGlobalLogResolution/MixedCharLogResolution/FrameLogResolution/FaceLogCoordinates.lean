import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartPrimeMonomialsCutBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorChartStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularToricLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def HasFaceLogCoordinatesWithDivisors (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Prop :=
  ∃ C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R), (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ (t : Fin C.r → Fin r → ℤ) (φ : Fin C.r → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) ∧
      (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φ i q = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) ∧
      (∀ a ∈ Q, ∃ (c : Fin C.r → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
        IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) ∧
      (∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i))) ∧
      (∀ i, ∃ j, ∃ O ∈ D j, R ≤ O ∧ unitMonomial e (t i) ∈ nonUnitsIn O ∧ ∀ i', i' ≠ i → IsUnitIn O (unitMonomial e (t i'))) ∧
      ∀ j, ∀ O ∈ D j, R ≤ O → ∃ i, unitMonomial e (t i) ∈ nonUnitsIn O

theorem isUnitIn_inv {R : Subalgebra k K} {w : K} (h : IsUnitIn R w) : IsUnitIn R w⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩

theorem spanIn_unit_mul {R : Subalgebra k K} {w x : K} (hw : IsUnitIn R w) : spanIn R {w * x} = spanIn R {x} := by
  ext z
  rw [mem_spanIn_singleton_iff, mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c * w, R.mul_mem hc hw.1, by ring⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * w⁻¹, R.mul_mem hc hw.2.2, ?_⟩
    rw [mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ hw.2.1, one_mul]

theorem isPrimeElementIn_unit_mul {R : Subalgebra k K} {w x : K} (hw : IsUnitIn R w) (hx : IsPrimeElementIn R x) : IsPrimeElementIn R (w * x) := by
  intro a b ha hb h
  rw [spanIn_unit_mul hw] at h ⊢
  exact hx a b ha hb h

theorem radicalIn_mul_subset {R : Subalgebra k K} {c z : K} (hc : c ∈ R) : radicalIn R {c * z} ⊆ radicalIn R {z} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  obtain ⟨d, hd, e1⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_spanIn_singleton_iff.2 ⟨d * c, R.mul_mem hd hc, by rw [e1]; ring⟩

theorem radicalIn_subset_radicalIn_pow {R : Subalgebra k K} {z : K} (N : ℕ) : radicalIn R {z} ⊆ radicalIn R {z ^ N} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n * N, ?_⟩
  obtain ⟨d, hd, e1⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_spanIn_singleton_iff.2 ⟨d ^ N, R.pow_mem hd N, by rw [pow_mul, e1, mul_pow]⟩

theorem radicalIn_unit_mul {R : Subalgebra k K} {w z : K} (hw : IsUnitIn R w) : radicalIn R {w * z} = radicalIn R {z} := by
  apply le_antisymm (radicalIn_mul_subset hw.1)
  have e1 : z = w⁻¹ * (w * z) := by rw [← mul_assoc, inv_mul_cancel₀ hw.2.1, one_mul]
  intro f hf
  rw [e1] at hf
  exact radicalIn_mul_subset hw.2.2 hf

theorem radicalIn_prod_pow {R : Subalgebra k K} {n : ℕ} (x : Fin n → K) (hx : ∀ i, x i ∈ R) (N : Fin n → ℕ)
    (hN : ∀ i, 1 ≤ N i) : radicalIn R {∏ i, x i ^ N i} = radicalIn R {∏ i, x i} := by
  apply le_antisymm
  · have e1 : ∏ i, x i ^ N i = (∏ i, x i ^ (N i - 1)) * ∏ i, x i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_succ, Nat.sub_add_cancel (hN i)]
    rw [e1]
    exact radicalIn_mul_subset (Subalgebra.prod_mem _ fun i _ => R.pow_mem (hx i) _)
  · let M := ∑ i, N i
    have hM : ∀ i, N i ≤ M := fun i =>
      Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
    have e1 : (∏ i, x i) ^ M = (∏ i, x i ^ (M - N i)) * ∏ i, x i ^ N i := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (hM i)]
    intro f hf
    have h2 := radicalIn_subset_radicalIn_pow M hf
    rw [e1] at h2
    exact radicalIn_mul_subset (Subalgebra.prod_mem _ fun i _ => R.pow_mem (hx i) _) h2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

def HasFaceLogCoordinates {k K : Type u} [CommRing k] [Field K] [Algebra k K] (π : IdealSheaf k K) {m : ℕ}
    (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) :
    Prop :=
  ∃ C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R), (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ (t : Fin C.r → Fin r → ℤ) (φ : Fin C.r → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) ∧
      (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φ i q = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) ∧
      (∀ a ∈ Q, ∃ (c : Fin C.r → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
        IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) ∧
      (∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i)))

def FaceLogCoordinatesWithDivisorsAbove (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (V : PointSpace k K) (A : Subalgebra k K) (p : ℕ) {r : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → IsNormalVariety V → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) →
  (∀ j, ∀ O ∈ D j, IsLocalSubalgebra O) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) → HasFaceLogCoordinatesWithDivisors π D u Q e

def FaceLogCoordinatesAbove (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (V : PointSpace k K) (A : Subalgebra k K) (p : ℕ) {r : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → IsNormalVariety V → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) → HasFaceLogCoordinates π D u Q e

theorem one_le_boundaryMonomial_exponent {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hCQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) {a₀ : Fin C.r → ℤ}
    (hcof : ∀ a ∈ C.Q, ∃ n : ℕ, n • a₀ - a ∈ C.Q) (i : Fin C.r) : 1 ≤ a₀ i := by
  have h1 : (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := (hCQ _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  obtain ⟨n, hn⟩ := hcof _ h1
  have h2 := (hCQ _).1 hn i
  simp only [Pi.sub_apply, Pi.single_eq_same, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h2
  by_contra h3
  push Not at h3
  have h4 : a₀ i ≤ 0 := by omega
  have h5 : (n : ℤ) * a₀ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
  omega

theorem radicalIn_eq_radicalIn_prod_boundaryEquation {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hCQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (hxu : ∀ i, C.boundaryEquation i ∈ R) :
    radicalIn R πR = radicalIn R {∏ i, C.boundaryEquation i} := by
  obtain ⟨a₀, -, hcof, hrad⟩ := C.bdry
  rw [hrad]
  have hpos := one_le_boundaryMonomial_exponent C hCQ hcof
  have hmono : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = ∏ i, C.boundaryEquation i ^ (a₀ i).toNat := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (le_trans zero_le_one (hpos i)), zpow_natCast]
    rfl
  rw [hmono, radicalIn_prod_pow _ hxu _ (fun i => by have := hpos i; omega)]

theorem chartPrimeMonomialsCutBoundary_of_faceLogCoordinatesAbove (k : Type u) [CommRing k] [IsNoetherianRing k] (hP : FaceLogCoordinatesAbove k) :
    DualMonomials.ChartPrimeMonomialsCutBoundary k := by
  intro K _ _ _ π m D V A p r Q e α β hp hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  obtain ⟨C, hCQ, t, φ, ht, -, -, -, -, hCe⟩ :=
    hP K π D V A p Q e α β hp hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  have hpt : IsChartPoint u := (ToricChartComponents.isChartPoint_and_exists_eq_div_of_isNormalVariety hV (hAV hu)).1
  have hS : IsPositiveOrthant C := hCQ
  have hE : ∀ i, unitMonomial e (t i) = ((C.e i : K) / unitMonomial e (t i))⁻¹ * C.boundaryEquation i := fun i => by
    have h0 : unitMonomial e (t i) ≠ 0 := Units.ne_zero _
    have h1 : (C.e i : K) ≠ 0 := Units.ne_zero _
    unfold LogCoordinates.boundaryEquation
    field_simp
  have hxu : ∀ i, C.boundaryEquation i ∈ u := fun i => (boundaryEquation_mem_nonUnitsIn hpt C hS i).1
  refine ⟨C.r, t, ht, fun i => ?_, ?_⟩
  · rw [hE i]
    exact isPrimeElementIn_unit_mul (isUnitIn_inv (hCe i)) (isPrimeElementIn_boundaryEquation hpt C hS i)
  · rw [radicalIn_eq_radicalIn_prod_boundaryEquation C hCQ hxu]
    have hsum : unitMonomial e (∑ i, t i) = ∏ i, unitMonomial e (t i) :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.monomial_sum e Finset.univ t
    rw [hsum]
    have hprod : ∏ i, C.boundaryEquation i = (∏ i, ((C.e i : K) / unitMonomial e (t i))) * ∏ i, unitMonomial e (t i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h0 : unitMonomial e (t i) ≠ 0 := Units.ne_zero _
      unfold LogCoordinates.boundaryEquation
      field_simp
    rw [hprod, radicalIn_unit_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.isUnitIn_prod _ _ fun i _ => hCe i)]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

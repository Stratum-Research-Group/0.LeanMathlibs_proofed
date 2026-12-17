import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

theorem unitMonomial_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem unitMonomial_nsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) :
    unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => unfold unitMonomial; simp
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem notMem_spanIn_of_isUnitIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {x w : K}
    (hx : x ∈ nonUnitsIn R) (hw : IsUnitIn R w) : w ∉ spanIn R {x} := by
  intro h
  obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton_iff.1 h
  have hx0 : x ≠ 0 := by rintro rfl; rw [mul_zero] at e1; exact hw.2.1 e1
  apply hx.2
  refine ⟨hx.1, hx0, ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at e1; exact hw.2.1 e1
  have : x⁻¹ = c * w⁻¹ := by rw [e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [this]; exact R.mul_mem hc hw.2.2

def FaceBasisMonomialsPrime (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (V : PointSpace k K) (A : Subalgebra k K) (p : ℕ) {r : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → IsNormalVariety V → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
  ∀ (n : ℕ) (t : Fin n → Fin r → ℤ) (φ : Fin n → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) →
    (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) → (∀ i, ∀ q ∈ Q, IsUnitIn u (unitMonomial e q) → φ i q = 0) →
    (∀ i j, φ i (t j) = if i = j then 1 else 0) →
    (∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn u (unitMonomial e f₁) ∧
        IsUnitIn u (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) →
    (∀ i, IsPrimeElementIn u (unitMonomial e (t i))) ∧ ∀ i i', i ≠ i' → unitMonomial e (t i) ∉ spanIn u {unitMonomial e (t i')}

theorem faceLogCoordinatesAbove_of_quotientByFaceIsFree (k : Type u) [CommRing k] [IsNoetherianRing k] (hQ : ToricChartComponents.QuotientByFaceIsFree k)
    (hP : FaceBasisMonomialsPrime k) : FaceLogCoordinatesAbove k := by
  intro K _ _ _ π m D V A p r Q e α β hp hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  obtain ⟨n, t, φ, ht, hφ, hφu, hδ, hdec⟩ :=
    hQ K π D V A p Q e α β hp hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  obtain ⟨hpr, hna⟩ := hP K π D V A p Q e α β hp hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
    n t φ ht hφ hφu hδ hdec
  obtain ⟨⟨C, hCQ⟩, -⟩ := hU u hu hαu
  have hpt : IsChartPoint u := (ToricChartComponents.isChartPoint_and_exists_eq_div_of_isNormalVariety hV (hAV hu)).1
  have hS : IsPositiveOrthant C := hCQ
  have hEu : ∀ q ∈ Q, unitMonomial e q ∈ u := fun q hq => MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hu hq
  have hEn : ∀ i, unitMonomial e (t i) ∈ nonUnitsIn u := fun i => ⟨hEu _ (ht i), fun hU' => by
    have := hφu i (t i) (ht i) hU'; rw [hδ i i, if_pos rfl] at this; exact one_ne_zero this⟩
  have hxu : ∀ i, C.boundaryEquation i ∈ u := fun i => (boundaryEquation_mem_nonUnitsIn hpt C hS i).1
  have hx0 : ∀ j, C.boundaryEquation j ≠ 0 := fun j => by unfold LogCoordinates.boundaryEquation; exact Units.ne_zero _
  have hrad : radicalIn u {unitMonomial e β} = radicalIn u {∏ i, C.boundaryEquation i} := by rw [← (hBd u hu).2]; exact radicalIn_eq_radicalIn_prod_boundaryEquation C hCQ hxu
  have hxy : ∀ i, ∃ j, C.boundaryEquation j ∈ spanIn u {unitMonomial e (t i)} := by
    intro i
    have h1 : ∏ j, C.boundaryEquation j ∈ radicalIn u {unitMonomial e β} := by
      rw [hrad]; exact ⟨Subalgebra.prod_mem _ fun j _ => hxu j, 1, by rw [pow_one]; exact mem_spanIn_singleton_self _⟩
    obtain ⟨-, N, hN⟩ := h1
    obtain ⟨n', hn'⟩ := T.βint.2 (t i) (ht i)
    have h2 : unitMonomial e β ^ n' = unitMonomial e (n' • β - t i) * unitMonomial e (t i) := by
      rw [← unitMonomial_nsmul, ← unitMonomial_add, sub_add_cancel]
    obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton_iff.1 hN
    have h3 : (∏ j, C.boundaryEquation j) ^ (N * n') ∈ spanIn u {unitMonomial e (t i)} :=
      mem_spanIn_singleton_iff.2 ⟨c ^ n' * unitMonomial e (n' • β - t i), u.mul_mem (u.pow_mem hc _) (hEu _ hn'),
        by rw [pow_mul, e1, mul_pow, h2]; ring⟩
    have h4 := mem_spanIn_singleton_of_pow_mem (hpr i) (hEn i) (Subalgebra.prod_mem _ fun j _ => hxu j) _ h3
    exact exists_mem_spanIn_of_prod_mem_spanIn (hpr i) (hEn i) _ hxu h4
  have hyx : ∀ j, ∃ i, unitMonomial e (t i) ∈ spanIn u {C.boundaryEquation j} := by
    intro j
    have h1 : unitMonomial e β ∈ radicalIn u {∏ i, C.boundaryEquation i} := by
      rw [← hrad]; exact ⟨hEu _ T.βint.1, 1, by rw [pow_one]; exact mem_spanIn_singleton_self _⟩
    obtain ⟨-, N, hN⟩ := h1
    obtain ⟨c, f₁, f₂, hf₁, hf₂, hu₁, -, hs⟩ := hdec β T.βint.1
    have h2' : unitMonomial e (∑ i, c i • t i) = ∏ i, unitMonomial e (t i) ^ c i := by
      have h0 : unitMonomial e (∑ i, c i • t i) = ∏ i, unitMonomial e (c i • t i) :=
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.monomial_sum e Finset.univ (fun i => c i • t i)
      rw [h0]; simp_rw [unitMonomial_nsmul]
    have h2 : unitMonomial e β * unitMonomial e f₂ = unitMonomial e f₁ * ∏ i, unitMonomial e (t i) ^ c i := by
      rw [← unitMonomial_add, hs, unitMonomial_add, h2']
    have hxj := isPrimeElementIn_boundaryEquation hpt C hS j
    have hxn := boundaryEquation_mem_nonUnitsIn hpt C hS j
    obtain ⟨c', hc', e1⟩ := mem_spanIn_singleton_iff.1 hN
    have hmemP : ∏ i, unitMonomial e (t i) ^ c i ∈ u := Subalgebra.prod_mem _ fun i _ => u.pow_mem (hEu _ (ht i)) _
    have h3 : (unitMonomial e f₁ * ∏ i, unitMonomial e (t i) ^ c i) ^ N ∈ spanIn u {C.boundaryEquation j} := by
      rw [← h2]
      refine mem_spanIn_singleton_iff.2 ⟨c' * (∏ i ∈ Finset.univ.erase j, C.boundaryEquation i) * unitMonomial e f₂ ^ N,
        u.mul_mem (u.mul_mem hc' (Subalgebra.prod_mem _ fun i _ => hxu i)) (u.pow_mem (hEu _ hf₂) _), ?_⟩
      rw [mul_pow, e1, ← Finset.mul_prod_erase Finset.univ C.boundaryEquation (Finset.mem_univ j)]
      ring
    have h4 := mem_spanIn_singleton_of_pow_mem hxj hxn (u.mul_mem (hEu _ hf₁) hmemP) _ h3
    rcases hxj _ _ (hEu _ hf₁) hmemP h4 with h5 | h5
    · exact absurd h5 (notMem_spanIn_of_isUnitIn hxn hu₁)
    · obtain ⟨i, hi⟩ := exists_mem_spanIn_of_prod_mem_spanIn hxj hxn _ (fun i => u.pow_mem (hEu _ (ht i)) _) h5
      exact ⟨i, mem_spanIn_singleton_of_pow_mem hxj hxn (hEu _ (ht i)) _ hi⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_isUnitIn_div_of_isPrimeElementIn (R := u) (fun i => unitMonomial e (t i)) C.boundaryEquation hpr (fun i => Units.ne_zero _) hEn
    (isPrimeElementIn_boundaryEquation hpt C hS) hx0 (boundaryEquation_mem_nonUnitsIn hpt C hS) hna (fun j j' h => boundaryEquation_notMem_spanIn hpt C hS h) hxy hyx
  refine ⟨C, hCQ, fun i => t (σ i), fun i => φ (σ i), fun i => ht (σ i), fun i => hφ (σ i), fun i => hφu (σ i),
    fun i j => by rw [hδ]; simp only [σ.injective.eq_iff], fun a ha => ?_, fun i => hσ i⟩
  obtain ⟨c, f₁, f₂, h1, h2, h3, h4, hs⟩ := hdec a ha
  refine ⟨fun i => c (σ i), f₁, f₂, h1, h2, h3, h4, ?_⟩
  rw [hs]
  congr 1
  exact (Equiv.sum_comp σ (fun i => c i • t i)).symm

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

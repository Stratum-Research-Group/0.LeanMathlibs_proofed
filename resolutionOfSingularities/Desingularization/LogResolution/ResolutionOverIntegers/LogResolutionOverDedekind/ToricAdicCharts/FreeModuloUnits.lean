import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.LogCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => hS hy) R.zero_mem
    (fun _ _ _ _ hx hy => R.add_mem hx hy) (fun a x _ hx => ?_) hx
  rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

theorem boundaryIdealWithDivisors_subset {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K}
    (hπ : π R ⊆ R) : boundaryIdealWithDivisors π D R ⊆ R := by
  refine spanIn_subset ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (hπ ha) hb.1

theorem subset_radicalIn_of_pow_eq_mul {R : Subalgebra k K} {S : Set K} {y m z : K} (hS : S ⊆ R)
    (hrad : radicalIn R S = radicalIn R {y}) (hz : z ∈ R) {N : ℕ} (hy : y ^ N = m * z) : S ⊆ radicalIn R {m} := by
  intro f hf
  have hfr : f ∈ radicalIn R S := ⟨hS hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr
  obtain ⟨hfx, n, hfn⟩ := hfr
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfn
  rw [Subalgebra.smul_def, smul_eq_mul] at hc
  refine ⟨hfx, n * N, ?_⟩
  rw [pow_mul, ← hc, mul_pow, hy]
  refine Submodule.mem_span_singleton.2 ⟨c ^ N * ⟨z, hz⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
  ring

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_prod (R : Subalgebra k K) {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn R) (fun _ _ ha hb => isUnitIn_mul R ha hb) (isUnitIn_one R) h

theorem isUnitIn_pow (R : Subalgebra k K) {f : K} (h : IsUnitIn R f) (n : ℕ) : IsUnitIn R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul R ih h

theorem unitMonomial_sum_nsmul {r : ℕ} (e : Fin r → Kˣ) {ι : Type*} (s : Finset ι) (d : ι → ℕ) (v : ι → Fin r → ℤ) :
    unitMonomial e (∑ i ∈ s, d i • v i) = ∏ i ∈ s, unitMonomial e (v i) ^ d i := by
  simp only [unitMonomial_eq_monomialUnit, monomialUnit_sum, monomialUnit_nsmul, Units.coe_prod, Units.val_pow_eq_pow_val]

theorem natCast_eq_sum_nsmul_single {n : ℕ} (d : Fin n → ℕ) :
    (fun j => (d j : ℤ)) = ∑ i, d i • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by
  rw [unitMonomial_eq_monomialUnit, monomialUnit_zero, Units.val_one]

end


section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isFreeModuloUnits_of_logCoordinates {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {β : Fin r → ℤ} {B : Set K} (hBR : B ⊆ R) (hrad : radicalIn R B = radicalIn R {unitMonomial e β}) (hβ : IsInterior Q β)
    (hmem : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hc : ∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • β) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q)
    (C : LogCoordinates R B) (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), IsFreeModuloUnits R Q e t := by
  classical
  have hCm : ∀ a ∈ C.Q, unitMonomial C.e a ∈ R := fun a ha => C.mem a ha
  have hBq : ∀ a ∈ Q, B ⊆ radicalIn R {unitMonomial e a} := by
    intro a ha
    obtain ⟨N, hN⟩ := hβ.2 a ha
    refine subset_radicalIn_of_pow_eq_mul hBR hrad (hmem _ hN) (N := N) ?_
    rw [← unitMonomial_nsmul, ← unitMonomial_add]; congr 1; abel
  have hβB : unitMonomial e β ∈ radicalIn R B := by
    rw [hrad]; exact ⟨hmem β hβ.1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  have hδ : ∀ i, (Pi.single i (1 : ℤ) : Fin C.r → ℤ) ∈ C.Q := by
    intro i; rw [hC]; intro j; by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hti : ∀ i, ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ unitMonomial C.e (Pi.single i 1) = u * unitMonomial e q := by
    intro i
    obtain ⟨a₀, -, hn, hradC⟩ := C.bdry
    obtain ⟨N, hN⟩ := hn _ (hδ i)
    have hB : B ⊆ radicalIn R {unitMonomial C.e (Pi.single i 1)} := by
      refine subset_radicalIn_of_pow_eq_mul hBR hradC (hCm _ hN) (N := N) ?_
      show unitMonomial C.e a₀ ^ N = _
      rw [← unitMonomial_nsmul, ← unitMonomial_add]; congr 1; abel
    have hm0 : unitMonomial C.e (Pi.single i 1) ≠ 0 := Units.ne_zero _
    obtain ⟨M, hM⟩ := exists_pow_div_mem_of_mem_radicalIn R (hCm _ (hδ i)) hm0 hB hβB
    exact hc _ (hCm _ (hδ i)) hm0 ⟨M, by rwa [unitMonomial_nsmul]⟩
  choose t ht u hu hut using hti
  have hW : ∀ d : Fin C.r → ℕ, unitMonomial e (∑ i, d i • t i) =
      (∏ i, (u i)⁻¹ ^ d i) * unitMonomial C.e (fun j => (d j : ℤ)) := by
    intro d
    rw [unitMonomial_sum_nsmul, natCast_eq_sum_nsmul_single, unitMonomial_sum_nsmul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, hut i, ← mul_assoc, inv_mul_cancel₀ (hu i).2.1, one_mul]
  have hWU : ∀ d : Fin C.r → ℕ, IsUnitIn R (∏ i, (u i)⁻¹ ^ d i) := fun d =>
    isUnitIn_prod R _ _ fun i _ => isUnitIn_pow R (isUnitIn_inv R (hu i)) _
  have hcast : ∀ d : Fin C.r → ℕ, (fun j => (d j : ℤ)) ∈ C.Q := fun d => (hC _).2 fun j => Nat.cast_nonneg _
  refine ⟨C.r, t, ht, fun i => ⟨hmem _ (ht i), fun hU => ?_⟩, fun a ha => ?_, ?_⟩
  · have hU' : IsUnitIn R (unitMonomial C.e (Pi.single i 1)) := by rw [hut i]; exact isUnitIn_mul R (hu i) hU
    have h0 := C.inj _ (hδ i) 0 C.Q.zero_mem _ hU' (by
      show unitMonomial C.e (Pi.single i 1) = unitMonomial C.e (Pi.single i 1) * unitMonomial C.e 0
      rw [unitMonomial_zero, mul_one])
    have := congrFun h0 i
    simp at this
  · have ha0 : unitMonomial e a ≠ 0 := Units.ne_zero _
    obtain ⟨c, hcQ, w, hw, hwa⟩ := C.mono _ (hmem a ha) ha0 (hBq a ha)
    set d : Fin C.r → ℕ := fun j => (c j).toNat with hd
    have hdc : (fun j => (d j : ℤ)) = c := by
      ext j; simp only [hd]; exact Int.toNat_of_nonneg ((hC c).1 hcQ j)
    refine ⟨a - ∑ i, d i • t i, ?_, d, (sub_add_cancel _ _).symm⟩
    have h1 : unitMonomial e (a - ∑ i, d i • t i) * ((∏ i, (u i)⁻¹ ^ d i) * unitMonomial C.e c) = w * unitMonomial C.e c := by
      rw [← hdc, ← hW, ← unitMonomial_add, sub_add_cancel, hdc]; exact hwa
    have hc0 : unitMonomial C.e c ≠ 0 := Units.ne_zero _
    have h2 : unitMonomial e (a - ∑ i, d i • t i) = w * (∏ i, (u i)⁻¹ ^ d i)⁻¹ := by
      rw [← mul_assoc] at h1
      have h3 := mul_right_cancel₀ hc0 h1
      rw [← h3, mul_assoc, mul_inv_cancel₀ (hWU d).2.1, mul_one]
    rw [h2]; exact isUnitIn_mul R hw (isUnitIn_inv R (hWU d))
  · intro c c' b b' hb hb' heq
    have h1 := congrArg (unitMonomial e) heq
    rw [unitMonomial_add, unitMonomial_add, hW, hW] at h1
    have hne : unitMonomial e b * (∏ i, (u i)⁻¹ ^ c i) ≠ 0 := (isUnitIn_mul R hb (hWU c)).2.1
    have h2 : unitMonomial C.e (fun j => (c j : ℤ)) =
        ((unitMonomial e b * (∏ i, (u i)⁻¹ ^ c i))⁻¹ * (unitMonomial e b' * (∏ i, (u i)⁻¹ ^ c' i))) *
          unitMonomial C.e (fun j => (c' j : ℤ)) := by
      rw [mul_assoc, mul_assoc (unitMonomial e b'), ← h1, ← mul_assoc (unitMonomial e b), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have h3 := C.inj _ (hcast c) _ (hcast c') _
      (isUnitIn_mul R (isUnitIn_inv R (isUnitIn_mul R hb (hWU c))) (isUnitIn_mul R hb' (hWU c'))) h2
    funext i
    exact_mod_cast congrFun h3 i

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LogCoordinates

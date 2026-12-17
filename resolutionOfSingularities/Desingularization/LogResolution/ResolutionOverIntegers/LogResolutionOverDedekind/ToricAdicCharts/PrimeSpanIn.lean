import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FaceIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals


section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_unitMonomial_eq_mul_of_facet_ne_zero {u : Subalgebra k K} {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {t : Fin n → Fin r → ℤ} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)} (hEu : ∀ q ∈ Q, unitMonomial e q ∈ u)
    (ht : ∀ i, t i ∈ Q) (hφu : ∀ i, ∀ q ∈ Q, IsUnitIn u (unitMonomial e q) → φ i q = 0)
    (hδ : ∀ i j, φ i (t j) = if i = j then 1 else 0)
    (hdec : ∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn u (unitMonomial e f₁) ∧
        IsUnitIn u (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i)
    (i : Fin n) {q : Fin r → ℤ} (hq : q ∈ Q) (hφq : φ i q ≠ 0) : ∃ y ∈ u, unitMonomial e q = unitMonomial e (t i) * y := by
  classical
  obtain ⟨c, f₁, f₂, hf₁, hf₂, hu₁, hu₂, hs⟩ := hdec q hq
  have hsum : ∑ j, φ i (c j • t j) = (c i : ℤ) := by
    rw [Finset.sum_eq_single i]
    · rw [map_nsmul, hδ, if_pos rfl, nsmul_eq_mul, mul_one]
    · intro j _ hj; rw [map_nsmul, hδ, if_neg (Ne.symm hj), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hci : (c i : ℤ) = φ i q := by
    have h := congrArg (φ i) hs
    rw [map_add, map_add, map_sum, hsum, hφu i f₂ hf₂ hu₂, hφu i f₁ hf₁ hu₁] at h
    linarith
  have hc0 : c i ≠ 0 := by intro h0; rw [h0] at hci; exact hφq (by rw [← hci]; rfl)
  set c' : Fin n → ℕ := fun j => if j = i then c j - 1 else c j with hc'
  have hprod : ∏ j, unitMonomial e (t j) ^ c j = unitMonomial e (t i) * ∏ j, unitMonomial e (t j) ^ c' j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => unitMonomial e (t j) ^ c j) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => unitMonomial e (t j) ^ c' j) (Finset.mem_univ i)]
    have h1 : c i = c' i + 1 := by simp only [hc', if_pos rfl]; omega
    have h2 : ∏ j ∈ Finset.univ.erase i, unitMonomial e (t j) ^ c j =
        ∏ j ∈ Finset.univ.erase i, unitMonomial e (t j) ^ c' j :=
      Finset.prod_congr rfl (fun j hj => by simp only [hc', if_neg (Finset.ne_of_mem_erase hj)])
    rw [h1, h2, pow_succ]; ring
  have hE : unitMonomial e q * unitMonomial e f₂ = unitMonomial e f₁ * ∏ j, unitMonomial e (t j) ^ c j := by
    rw [← unitMonomial_add, hs, unitMonomial_add]
    congr 1
    have h0 : unitMonomial e (∑ j, c j • t j) = ∏ j, unitMonomial e (c j • t j) :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.monomial_sum e Finset.univ (fun j => c j • t j)
    rw [h0]; simp_rw [unitMonomial_nsmul]
  refine ⟨unitMonomial e f₁ * (unitMonomial e f₂)⁻¹ * ∏ j, unitMonomial e (t j) ^ c' j,
    u.mul_mem (u.mul_mem (hEu _ hf₁) hu₂.2.2) (Subalgebra.prod_mem _ fun j _ => u.pow_mem (hEu _ (ht j)) _), ?_⟩
  rw [hprod] at hE
  have hf2 : unitMonomial e f₂ ≠ 0 := unitMonomial_ne_zero e f₂
  field_simp
  linear_combination hE

theorem isUnitIn_unitMonomial_of_nonneg {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (ha : ∀ j, 0 ≤ a j)
    (he : ∀ j, 0 < a j → IsUnitIn R (e j : K)) : IsUnitIn R (unitMonomial e a) := by
  unfold unitMonomial
  rw [Units.coe_prod]
  refine Finset.prod_induction _ (IsUnitIn R) (fun x y hx hy => isUnitIn_mul hx hy) (isUnitIn_one R) (fun j _ => ?_)
  rw [Units.val_zpow_eq_zpow_val]
  rcases (ha j).lt_or_eq with h | h
  · rw [← Int.toNat_of_nonneg (ha j), zpow_natCast]
    exact isUnitIn_pow (he j h) _
  · rw [← h, zpow_zero]; exact isUnitIn_one R

theorem isPrimeSpanIn_unit_mul {R : Subalgebra k K} {x c : K} (hx : IsPrimeSpanIn R x) (hc : IsUnitIn R c) : IsPrimeSpanIn R (c * x) := by
  have key : ∀ z, z ∈ spanIn R {c * x} ↔ z ∈ spanIn R {x} := by
    intro z
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton.1 h
      exact mem_spanIn_singleton.2 ⟨s * c, R.mul_mem hs hc.1, by ring⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton.1 h
      refine mem_spanIn_singleton.2 ⟨s * c⁻¹, R.mul_mem hs hc.2.2, ?_⟩
      have := hc.2.1
      field_simp
  intro a b ha hb hab
  rw [key] at hab ⊢
  rw [key]
  exact hx a b ha hb hab

end



section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_mem_spec_of_isPrimeSpanIn {A u : Subalgebra k K} (hu : u ∈ spec A) {x : K} (hxn : x ∈ nonUnitsIn u) (hx : IsPrimeSpanIn u x) :
    ∃ O ∈ spec A, u ≤ O ∧ (∀ z ∈ u, z ∈ spanIn u {x} → z ∈ nonUnitsIn O) ∧
      (∀ z ∈ u, z ∉ spanIn u {x} → IsUnitIn O z) := by
  set P : Ideal u := Ideal.span {⟨x, hxn.1⟩} with hPdef
  have hmemP : ∀ z : u, z ∈ P ↔ (z : K) ∈ spanIn u {x} := by
    intro z
    rw [hPdef, Ideal.mem_span_singleton', mem_spanIn_singleton]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, c.2, rfl⟩
    · rintro ⟨c, hc, hz⟩; exact ⟨⟨c, hc⟩, Subtype.ext hz.symm⟩
  have hP : P.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : u) ∈ P := by rw [htop]; exact Submodule.mem_top
      exact one_notMem_spanIn_singleton hxn ((hmemP 1).1 h1)
    · rw [hmemP, hmemP]
      rw [hmemP] at hab
      exact hx a b a.2 b.2 hab
  refine ⟨localizationAt u P, NormalAffineChart.mem_spec_trans hu ⟨P, hP, rfl⟩, le_localizationAt u P, fun z hz hzx => ?_, fun z hz hzx => ?_⟩
  · refine ⟨le_localizationAt u P hz, fun hU => ?_⟩
    change IsUnitIn (localizationAt u P) ((⟨z, hz⟩ : u) : K) at hU
    rw [AwayLocalization.isUnitIn_localizationAt_iff hP, hmemP] at hU
    exact hU hzx
  · change IsUnitIn (localizationAt u P) ((⟨z, hz⟩ : u) : K)
    rw [AwayLocalization.isUnitIn_localizationAt_iff hP, hmemP]
    exact hzx

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals

import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResiduePBasis
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable (p : ℕ) [hp : Fact p.Prime]

theorem pMonomial_mul_pow {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t c : ι → R)
    (I : ι → Fin p) : pMonomial p (fun i => t i * c i ^ p) I = pMonomial p t I * (pMonomial p c I) ^ p := by
  simp only [pMonomial, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem isPBasis_mul_pow {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (c : ι → R)
    (hc : ∀ i, IsUnit (c i)) (ht : IsPBasis p t) : IsPBasis p (fun i => t i * c i ^ p) := by
  have hu : ∀ I, IsUnit (pMonomial p c I) := fun I =>
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => (hc i).pow _)
  intro f
  obtain ⟨a, ha, huniq⟩ := ht f
  refine ⟨fun I => a I * ((hu I).unit⁻¹ : Rˣ), ?_, fun b hb => ?_⟩
  · rw [ha]
    refine Finset.sum_congr rfl fun I _ => ?_
    have key := (hu I).mul_val_inv
    calc pMonomial p t I * a I ^ p = pMonomial p t I * a I ^ p * (pMonomial p c I * ((hu I).unit⁻¹ : Rˣ)) ^ p := by
          rw [key, one_pow, mul_one]
      _ = _ := by rw [pMonomial_mul_pow]; ring
  · have h1 : f = ∑ I, pMonomial p t I * (pMonomial p c I * b I) ^ p := by
      rw [hb]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [pMonomial_mul_pow]; ring
    have h2 := huniq (fun I => pMonomial p c I * b I) h1
    funext I
    have h3 : pMonomial p c I * b I = a I := congrFun h2 I
    have key := (hu I).mul_val_inv
    calc b I = b I * (pMonomial p c I * ((hu I).unit⁻¹ : Rˣ)) := by rw [key, mul_one]
      _ = (pMonomial p c I * b I) * ((hu I).unit⁻¹ : Rˣ) := by ring
      _ = _ := by rw [h3]

theorem exists_isPBasis_sum_elim_le_one {K : Type*} [Field K] (v : Valuation K ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t0 : ι → K) {M : ℕ} (t : Fin M → K) (h : IsPBasis p (Sum.elim t0 t)) :
    ∃ t' : Fin M → K, IsPBasis p (Sum.elim t0 t') ∧ ∀ j, v (t' j) ≤ 1 := by
  classical
  have hne : ∀ j, t j ≠ 0 := fun j => ne_zero_of_isPIndependent p (isPIndependent_of_isPBasis p h) (Sum.inr j)
  let c : ι ⊕ Fin M → K := Sum.elim (fun _ => 1) (fun j => if 1 < v (t j) then (t j)⁻¹ else 1)
  have hc : ∀ i, IsUnit (c i) := by
    rintro (i | j)
    · exact isUnit_one
    · simp only [c, Sum.elim_inr]
      split_ifs
      · exact (inv_ne_zero (hne j)).isUnit
      · exact isUnit_one
  have h1 := isPBasis_mul_pow p _ c hc h
  let t' : Fin M → K := fun j => t j * (if 1 < v (t j) then (t j)⁻¹ else 1) ^ p
  refine ⟨t', ?_, fun j => ?_⟩
  · convert h1 using 1
    funext i
    rcases i with i | j
    · simp [c]
    · simp [c, t']
  · simp only [t']
    split_ifs with hj
    · rw [map_mul, map_pow, map_inv₀]
      have hv0 : v (t j) ≠ 0 := (Valuation.ne_zero_iff v).2 (hne j)
      have hle : (v (t j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj.le
      calc v (t j) * (v (t j))⁻¹ ^ p ≤ v (t j) * (v (t j))⁻¹ :=
            mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hle hp.out.ne_zero) zero_le
        _ = 1 := mul_inv_cancel₀ hv0
    · rw [one_pow, mul_one]
      exact not_lt.1 hj

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

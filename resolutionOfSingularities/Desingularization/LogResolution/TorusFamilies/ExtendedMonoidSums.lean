import Desingularization.LogResolution.TorusFamilies.CharacterSpan
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0)
include hy0 hν0
theorem characterMonomial_nsmul (x : ExponentLattice r c) (n : ℕ) : characterMonomial e y ν (n • x) = characterMonomial e y ν x ^ n := by
  induction n with
  | zero => simp [characterMonomial_zero]
  | succ n ih => rw [succ_nsmul, characterMonomial_add e y ν hy0 hν0, ih, pow_succ]
theorem characterMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → ExponentLattice r c) : characterMonomial e y ν (∑ j ∈ s, f j) = ∏ j ∈ s, characterMonomial e y ν (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [characterMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, characterMonomial_add e y ν hy0 hν0, ih]
end

theorem nsmul_mem_extendedMonoid {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c) (n : ℕ) :
    n • x ∈ extendedMonoid Q c := by
  induction n with
  | zero => simpa using zero_mem_extendedMonoid (c := c) Q
  | succ n ih =>
    rw [succ_nsmul]
    exact add_mem_extendedMonoid ih hx

theorem sum_mem_extendedMonoid {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {ι : Type*} (s : Finset ι) (f : ι → ExponentLattice r c)
    (hf : ∀ j ∈ s, f j ∈ extendedMonoid Q c) : ∑ j ∈ s, f j ∈ extendedMonoid Q c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_extendedMonoid (c := c) Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_extendedMonoid (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) {R' : Subalgebra k K'} (hloc : IsLocalSubring R') (hle : E ≤ R')
  (ht : Transcendental i.fieldRange μ) {M : ℕ} (hM : 0 < M) {c : K} (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c))

include ht hle hu hM in
theorem pow_mul_mem_nonunitsIdeal_smul_weightSpace {z : K'} (hzR : z ∈ R') (hzU : ¬ Desingularization.LogRegularModels.IsUnitIn R' z) {w : ℤ} (hzw : HasPowerWeight i μ w z) {l : ℤ} {b : K'}
    (hbV : b ∈ weightSpace i μ R' l) : z ^ M * b ∈ nonunitsIdeal (i := i) hb hloc • weightSpace i μ R' (l + M * w) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  set u := μ ^ M * i c with hu_def
  have hu' : Desingularization.LogRegularModels.IsUnitIn R' u := LaurentEvaluation.isUnitIn_mono hle hu
  have huw : HasPowerWeight i μ M u := ⟨c, by rw [hu_def, zpow_natCast]; ring⟩
  set t := z ^ M * u ^ (-w) with ht_def
  have htR : t ∈ R' := R'.mul_mem (R'.pow_mem hzR M) (LaurentEvaluation.zpow_mem_of_isUnitIn hu' _)
  have htw : HasPowerWeight i μ 0 t := by
    have := hasPowerWeight_mul i hμ (hasPowerWeight_pow i hμ hzw M) (hasPowerWeight_zpow i hμ huw (-w))
    convert this using 1
    ring
  have htA : t ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra_iff (μ := μ)).2 ⟨htR, htw⟩
  have htI : ¬ Desingularization.LogRegularModels.IsUnitIn R' t := by
    intro h
    apply hzU
    have h2 : Desingularization.LogRegularModels.IsUnitIn R' (z ^ M) := by
      have := isUnitIn_mul h (isUnitIn_zpow hu' w)
      rwa [ht_def, mul_assoc, ← zpow_add₀ hu'.2.1, neg_add_cancel, zpow_zero, mul_one] at this
    have hz0 : z ≠ 0 := fun h0 => h2.2.1 (by rw [h0, zero_pow hM.ne'])
    refine ⟨hzR, hz0, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have e : z⁻¹ = z ^ m * (z ^ (m + 1))⁻¹ := by field_simp; ring
    rw [e]
    exact R'.mul_mem (R'.pow_mem hzR m) h2.2.2
  have hn : u ^ w * b ∈ weightSpace i μ R' (l + M * w) :=
    ⟨R'.mul_mem (LaurentEvaluation.zpow_mem_of_isUnitIn hu' w) hbV.1, by
      have := hasPowerWeight_mul i hμ (hasPowerWeight_zpow i hμ huw w) hbV.2
      convert this using 1
      ring⟩
  have hI : (⟨t, htA⟩ : weightZeroSubalgebra i R') ∈ nonunitsIdeal (i := i) hb hloc := ⟨htR, htI⟩
  have := Submodule.smul_mem_smul hI hn
  rw [Subalgebra.smul_def] at this
  convert this using 1
  show z ^ M * b = t * (u ^ w * b)
  rw [ht_def, mul_assoc, ← mul_assoc (u ^ (-w)), ← zpow_add₀ hu'.2.1, neg_add_cancel, zpow_zero,
    one_mul]

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

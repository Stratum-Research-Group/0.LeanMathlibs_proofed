import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogRegularLocusOpen
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.OrthantAutomorphism
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem isUnitIn_of_isUnitIn_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [this]; exact R.mul_mem hy hi

theorem isSimpleNormalCrossingsAt_of_isLogChart (hB : SubalgebraSpecProperties k) (hCG : LogChartPointHasLogCoord k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hSI : SncIffFreeMonoid k) {π : IdealSheaf k K}
    {A R0 : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : IsLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (h0 : R0 ∈ spec A) : IsSimpleNormalCrossingsAt π R0 := by
  classical
  obtain ⟨C', φ, hsurj, hQ', hface, hunit, -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0
  have hpt : IsPoint R0 := ⟨A, hL.1, h0⟩
  have hmem : ∀ a ∈ Q, laurentMonomial e a ∈ R0 := by
    obtain ⟨-, hle, -⟩ := hL.2.2.2.2.1
    intro a ha
    exact (hB.spec_iff.1 h0).2.1 (hle (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  let T : Set (Fin r) := {i | IsUnitIn R0 (laurentMonomial e (Pi.single i 1))}
  have hsQ : ∀ i, (Pi.single i 1 : Fin r → ℤ) ∈ Q := fun i => (hQ _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hker : ∀ a, φ a = 0 ↔ ∀ i ∉ T, a i = 0 := by
    intro a
    constructor
    · intro ha
      have hu : IsUnitIn R0 (laurentMonomial e a) := by simpa [ha, laurentMonomial_zero] using hunit a
      have hc := hUnitExponentMemUnitFace K π _ _ _ _ _ _ _ _ _ hL R0 h0 a hu
      let Z : AddSubgroup (Fin r → ℤ) :=
        { carrier := {a | ∀ i ∉ T, a i = 0}
          add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
          zero_mem' := fun i _ => rfl
          neg_mem' := fun {x} hx i hi => by simp [hx i hi] }
      have hle : AddSubgroup.closure {b | b ∈ Q ∧ IsUnitIn R0 (laurentMonomial e b)} ≤ Z := by
        rw [AddSubgroup.closure_le]
        rintro b ⟨hbQ, hbU⟩ i hi
        by_contra hne
        apply hi
        have hpos : 0 < b i := lt_of_le_of_ne ((hQ b).1 hbQ i) (Ne.symm hne)
        have hrest : b - Pi.single i 1 ∈ Q := (hQ _).2 fun j => by
          by_cases h : j = i
          · subst h; simp; omega
          · simp [h]; exact (hQ b).1 hbQ j
        have hb : b = Pi.single i 1 + (b - Pi.single i 1) := by abel
        rw [hb, laurentMonomial_add] at hbU
        exact isUnitIn_of_isUnitIn_mul_left (hmem _ (hsQ i)) (hmem _ hrest) hbU
      exact hle hc
    · intro ha
      rw [← Finset.univ_sum_single a, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ T
      · have hs : (Pi.single i (a i) : Fin r → ℤ) = a i • Pi.single i (1 : ℤ) := by
          ext j; by_cases h : j = i
          · subst h; simp
          · simp [h]
        rw [hs, map_zsmul, (hface _ (hsQ i)).2 hi, smul_zero]
      · rw [ha i hi, Pi.single_zero, map_zero]
  rw [hSI K π R0 hpt C', hQ']
  exact exists_addEquiv_map_orthant_eq_orthant Q hQ φ hsurj T hker

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus

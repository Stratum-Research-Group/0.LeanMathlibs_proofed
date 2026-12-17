import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericFreeness.GenericFreeness
import Desingularization.FunctorialResolution.OrbitSeparation.KernelBasis
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open TensorProduct

noncomputable section

theorem exists_kernel_basis_of_tensor {R B : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] {n : ℕ} (w : Fin n → B) :
    ∃ (a : R) (dl : ℕ) (Kb : Matrix (Fin n) (Fin dl) R) (Lb : Matrix (Fin dl) (Fin n) R),
      a ≠ 0 ∧ Lb * Kb = a • (1 : Matrix (Fin dl) (Fin dl) R) ∧
      ∀ (D : Type u) [CommRing D] [Algebra R D], IsUnit (algebraMap R D a) → ∀ c : Fin n → D,
        (c ∈ LinearMap.range (Kb.map (algebraMap R D)).mulVecLin ↔ ∑ i, c i ⊗ₜ[R] w i = 0) := by
  classical
  obtain ⟨f, hf0, hfree⟩ :=
    Desingularization.FunctorialResolution.GroupoidSmoothness.exists_free_away_of_finite_module
      (R := R) (A := B) (M := B)
  let S := Localization.Away f
  let Bf := LocalizedModule (Submonoid.powers f) B
  let ι := Module.Free.ChooseBasisIndex S Bf
  let b : Module.Basis ι S Bf := Module.Free.chooseBasis S Bf
  let μ : B →ₗ[R] Bf := LocalizedModule.mkLinearMap (Submonoid.powers f) B
  let coeff : Fin n → ι →₀ S := fun i => b.repr (μ (w i))
  let T : Finset ι := Finset.univ.biUnion fun i => (coeff i).support
  let e : Fin T.card → ι := fun j => (T.equivFin.symm j).1
  obtain ⟨β, hβ⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers f)
    (fun p : Fin T.card × Fin n => coeff p.2 (e p.1))
  choose V hV using fun p => RingHom.mem_rangeS.mp (hβ p)
  let Vm : Matrix (Fin T.card) (Fin n) R := fun j i => V (j, i)
  obtain ⟨δ, dl, Kb, Lb, hδ, hVK, hLK, hker⟩ := exists_kernel_basis.{u, u} Vm
  refine ⟨f * δ, dl, Kb, f • Lb, mul_ne_zero hf0 hδ, ?_, ?_⟩
  · rw [Matrix.smul_mul, hLK, smul_smul]
  intro D _ _ hu c
  have hfu : IsUnit (algebraMap R D f) := isUnit_of_mul_isUnit_left (by rwa [map_mul] at hu)
  have hδu : IsUnit (algebraMap R D δ) := isUnit_of_mul_isUnit_right (by rwa [map_mul] at hu)
  let g : S →+* D := IsLocalization.Away.lift f hfu
  have hg : ∀ r, g (algebraMap R S r) = algebraMap R D r := IsLocalization.Away.lift_eq f hfu
  letI : Algebra S D := g.toAlgebra
  haveI : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq (fun r => (hg r).symm)
  have hbc : IsBaseChange S μ := IsLocalizedModule.isBaseChange (Submonoid.powers f) S μ
  let Φ : D ⊗[R] B ≃ₗ[D] (ι →₀ D) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S D D B).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) hbc.equiv ≪≫ₗ
      (Algebra.TensorProduct.basis D b).repr
  have hΦ : ∀ (d : D) (x : B) (k : ι), Φ (d ⊗ₜ[R] x) k = d * g (b.repr (μ x) k) := by
    intro d x k
    simp [Φ, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, IsBaseChange.equiv_tmul,
      Algebra.TensorProduct.basis_repr_tmul]
    rfl
  have key : (∑ i, c i ⊗ₜ[R] w i = 0) ↔ ∀ k, ∑ i, c i * g (coeff i k) = 0 := by
    rw [← LinearEquiv.map_eq_zero_iff Φ, Finsupp.ext_iff]
    simp only [map_sum, Finsupp.finsetSum_apply, hΦ, Finsupp.coe_zero, Pi.zero_apply, coeff]
  have hβu : IsUnit (algebraMap R D (β : R)) := by
    obtain ⟨m, hm⟩ := β.2
    rw [← hm, map_pow]
    exact hfu.pow m
  have hmv : (Matrix.mulVec (Vm.map (algebraMap R D)) c = 0) ↔ ∀ j, ∑ i, c i * g (coeff i (e j)) = 0 := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    have hrow : (Matrix.mulVec (Vm.map (algebraMap R D)) c) j =
        algebraMap R D (β : R) * ∑ i, c i * g (coeff i (e j)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show algebraMap R D (V (j, i)) * c i = _
      rw [← hg (V (j, i)), hV (j, i), Algebra.smul_def, map_mul, hg]
      ring
    rw [hrow, Pi.zero_apply, hβu.mul_right_eq_zero]
  have hTk : ∀ k, k ∉ T → ∀ i, coeff i k = 0 := by
    intro k hk i
    by_contra h
    exact hk (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩)
  have crit : (∑ i, c i ⊗ₜ[R] w i = 0) ↔ Matrix.mulVec (Vm.map (algebraMap R D)) c = 0 := by
    rw [key, hmv]
    constructor
    · intro h j
      exact h _
    · intro h k
      by_cases hk : k ∈ T
      · simpa [e] using h (T.equivFin ⟨k, hk⟩)
      · simp [hTk k hk]
  rw [crit]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, hVK]
    simp
  · exact hker D (algebraMap R D) hδu c

end

end Desingularization.FunctorialResolution.OrbitSeparation

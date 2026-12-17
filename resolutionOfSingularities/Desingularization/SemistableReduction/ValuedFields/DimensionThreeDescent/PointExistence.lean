import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open Polynomial

theorem exists_point_of_nonempty {κ R K : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]
    [Algebra.FiniteType κ R] [Field K] [IsAlgClosed K] (i : κ →+* K) (σ0 : R)
    (hσ : ∀ f : κ[X], f ≠ 0 → aeval σ0 f ≠ 0) (s : K)
    (hs : ∀ f : κ[X], f ≠ 0 → f.eval₂ i s ≠ 0) :
    ∃ ρ : R →+* K, (∀ c, ρ (algebraMap κ R c) = i c) ∧ ρ σ0 = s := by
  classical
  let φ : κ[X] →+* R := (aeval σ0 : κ[X] →ₐ[κ] R).toRingHom
  let S : Submonoid R := (nonZeroDivisors κ[X]).map φ
  have hS0 : ∀ x ∈ S, x ≠ 0 := by
    rintro x ⟨f, hf, rfl⟩
    exact hσ f (nonZeroDivisors.ne_zero hf)
  have hSle : S ≤ nonZeroDivisors R := fun x hx => mem_nonZeroDivisors_of_ne_zero (hS0 x hx)
  let B := Localization S
  have : IsDomain B := IsLocalization.isDomain_localization hSle
  let ψ0 : κ[X] →+* B := (algebraMap R B).comp φ
  have hunit : ∀ y : nonZeroDivisors κ[X], IsUnit (ψ0 y) := fun y =>
    IsLocalization.map_units B (⟨φ y, Submonoid.mem_map.mpr ⟨y, y.2, rfl⟩⟩ : S)
  let Kf := FractionRing κ[X]
  let ψ : Kf →+* B := IsLocalization.lift hunit
  have hψ : ∀ f : κ[X], ψ (algebraMap κ[X] Kf f) = algebraMap R B (aeval σ0 f) := fun f =>
    IsLocalization.lift_eq hunit f
  let _ : Algebra Kf B := ψ.toAlgebra
  have hft : Algebra.FiniteType Kf B := by
    obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra κ R).FG)
    refine ⟨⟨t.image (algebraMap R B), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    set Ad := Algebra.adjoin Kf (↑(t.image (algebraMap R B)) : Set B)
    have hR : ∀ r : R, algebraMap R B r ∈ Ad := by
      intro r
      have hr : r ∈ Algebra.adjoin κ (t : Set R) := by rw [ht]; trivial
      induction hr using Algebra.adjoin_induction with
      | mem y hy =>
        exact Algebra.subset_adjoin
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
      | algebraMap c =>
        have : algebraMap R B (algebraMap κ R c) = algebraMap Kf B (algebraMap κ[X] Kf (C c)) := by
          show _ = ψ _
          rw [hψ, aeval_C]
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      | add y z _ _ hy hz => rw [map_add]; exact Subalgebra.add_mem _ hy hz
      | mul y z _ _ hy hz => rw [map_mul]; exact Subalgebra.mul_mem _ hy hz
    obtain ⟨⟨r, ⟨_, f, hf, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    dsimp only
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine Subalgebra.mul_mem _ (hR r) ?_
    have hf0 : algebraMap κ[X] Kf f ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective κ[X] Kf)).mpr (nonZeroDivisors.ne_zero hf)
    have : IsLocalization.mk' B (1 : R) (⟨φ f, Submonoid.mem_map.mpr ⟨f, hf, rfl⟩⟩ : S) =
        algebraMap Kf B (algebraMap κ[X] Kf f)⁻¹ := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, map_one]
      show (1 : B) = ψ _ * algebraMap R B (φ f)
      have e : algebraMap R B (φ f) = ψ (algebraMap κ[X] Kf f) := (hψ f).symm
      rw [e, ← map_mul, inv_mul_cancel₀ hf0, map_one]
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal B
  let Q := B ⧸ 𝔪
  let _ : Field Q := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType Kf Q :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Kf 𝔪) (Ideal.Quotient.mkₐ_surjective Kf 𝔪)
  have : Module.Finite Kf Q := finite_of_finite_type_of_isJacobsonRing Kf Q
  have : Algebra.IsAlgebraic Kf Q := Algebra.IsAlgebraic.of_finite Kf Q
  have hinj : Function.Injective (eval₂RingHom i s) := by
    rw [injective_iff_map_eq_zero]
    intro f hf; by_contra h; exact hs f h hf
  let χ : Kf →+* K := IsFractionRing.lift hinj
  let _ : Algebra Kf K := χ.toAlgebra
  let θ : Q →ₐ[Kf] K := IsAlgClosed.lift
  have key : ∀ f : κ[X], θ (Ideal.Quotient.mk 𝔪 (algebraMap R B (aeval σ0 f))) = f.eval₂ i s := by
    intro f
    rw [← hψ]
    show θ (algebraMap Kf Q (algebraMap κ[X] Kf f)) = _
    rw [AlgHom.commutes]
    show χ _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  refine ⟨(θ.toRingHom.comp (Ideal.Quotient.mk 𝔪)).comp (algebraMap R B), fun c => ?_, ?_⟩
  · have := key (C c)
    rw [aeval_C, eval₂_C] at this
    exact this
  · have := key X
    rw [aeval_X, eval₂_X] at this
    exact this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity

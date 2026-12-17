import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.FittingVanishing
open Polynomial TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

namespace DerivativeMinors

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

theorem exists_sub_mem_span_pow (E : EtaleCoordinateChart F A) (n : ℕ) (b : B) : ∃ a : A, b - E.restriction a ∈ Ideal.span {F.parameter ^ n} := by
  induction n generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨a', ha'⟩ := E.surjective_mod_parameter c
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ha'
    refine ⟨a + E.parameter ^ n * a', Ideal.mem_span_singleton'.mpr ⟨d, ?_⟩⟩
    rw [map_add, map_mul, map_pow, E.restriction_parameter]
    linear_combination (F.parameter ^ n) * hd + hc

theorem kaehlerD_map_expansion (hΩ : DifferentialExpansionInCoordinates.{u}) (E : EtaleCoordinateChart F A) (a : A) :
    letI := polynomialAlgebraOf (k := k) F.parameter
    KaehlerDifferential.D k[X] B (E.restriction a) =
      ∑ j, E.restriction (E.derivation j a) • KaehlerDifferential.D k[X] B (E.restriction (E.coord j)) := by
  letI iB : Algebra k[X] B := polynomialAlgebraOf (k := k) F.parameter
  letI iA : Algebra k[X] A := polynomialAlgebraOf (k := k) E.parameter
  letI iAB : Algebra A B := E.restriction.toRingHom.toAlgebra
  haveI : IsScalarTower k[X] A B := IsScalarTower.of_algebraMap_eq fun q => by
    show Polynomial.aeval F.parameter q = E.restriction (Polynomial.aeval E.parameter q)
    rw [← E.restriction_parameter]
    exact Polynomial.aeval_algHom_apply _ _ _
  haveI : SMulCommClass k[X] A B := ⟨fun q x y => by simp only [Algebra.smul_def]; ring⟩
  have h := hΩ k B A F E a
  have h2 := congrArg (KaehlerDifferential.map k[X] k[X] A B) h
  rw [KaehlerDifferential.map_D, map_sum] at h2
  simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h2
  refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← algebraMap_smul B]
  rfl

theorem kaehlerD_parameter_pow_eq_zero (F : GenericallySmoothFamily k B) (m : ℕ) :
    letI := polynomialAlgebraOf (k := k) F.parameter
    KaehlerDifferential.D k[X] B (F.parameter ^ m) = 0 := by
  letI iB : Algebra k[X] B := polynomialAlgebraOf (k := k) F.parameter
  have h : F.parameter ^ m = algebraMap k[X] B (X ^ m) := by
    show _ = Polynomial.aeval F.parameter (X ^ m)
    simp
  rw [h]
  exact (KaehlerDifferential.D k[X] B).map_algebraMap _

theorem det_derivative_minor_mem (hΩ : DifferentialExpansionInCoordinates.{u}) (E : EtaleCoordinateChart F A) (hD : 1 ≤ F.relativeDimension) (m p : ℕ) (hp : p = E.numCoords - (F.relativeDimension - 1))
    (f : Fin p → A) (l : Fin p ↪ Fin E.numCoords) (hf : ∀ a, f a ∈ E.vanishingIdeal m) :
    (Matrix.of fun a b => E.derivation (l b) (f a)).det ∈ E.vanishingIdeal m := by
  subst hp
  letI iB : Algebra k[X] B := polynomialAlgebraOf (k := k) F.parameter
  let I : Ideal B := Ideal.span {F.parameter ^ m}
  let π : B →+* B ⧸ I := Ideal.Quotient.mk I
  let gen : Fin E.numCoords → (B ⧸ I) ⊗[B] Ω[B⁄k[X]] := fun j =>
    (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k[X] B (E.restriction (E.coord j))
  have hDpow : ∀ c : B, KaehlerDifferential.D k[X] B (F.parameter ^ m * c) =
      F.parameter ^ m • KaehlerDifferential.D k[X] B c := by
    intro c
    have h0 : KaehlerDifferential.D k[X] B (F.parameter ^ m) = 0 := kaehlerD_parameter_pow_eq_zero F m
    rw [Derivation.leibniz, h0, smul_zero, add_zero]
  have hkill : ∀ ω : Ω[B⁄k[X]], (1 : B ⧸ I) ⊗ₜ[B] (F.parameter ^ m • ω) = 0 := by
    intro ω
    rw [← TensorProduct.smul_tmul]
    have h1 : F.parameter ^ m • (1 : B ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h1, TensorProduct.zero_tmul]
  have hexp : ∀ x : A, KaehlerDifferential.D k[X] B (E.restriction x) =
      ∑ j, E.restriction (E.derivation j x) • KaehlerDifferential.D k[X] B (E.restriction (E.coord j)) :=
    fun x => kaehlerD_map_expansion hΩ E x
  have hgen : ∀ b : B, (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k[X] B b ∈
      Submodule.span (B ⧸ I) (Set.range gen) := by
    intro b
    obtain ⟨a, ha⟩ := exists_sub_mem_span_pow E m b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    have hb : b = E.restriction a + F.parameter ^ m * c := by linear_combination -hc
    rw [hb, map_add, hDpow, hexp, TensorProduct.tmul_add, hkill, add_zero, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [TensorProduct.tmul_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hone : ∀ ω : Ω[B⁄k[X]], (1 : B ⧸ I) ⊗ₜ[B] ω ∈ Submodule.span (B ⧸ I) (Set.range gen) := by
    intro ω
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D k[X] B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact hgen b
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add x z _ _ hx hz => rw [TensorProduct.tmul_add]; exact add_mem hx hz
    | smul β x _ hx => rw [TensorProduct.tmul_smul]; exact Submodule.smul_of_tower_mem _ β hx
  have hspan : Submodule.span (B ⧸ I) (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul y ω =>
      have hy : y ⊗ₜ[B] ω = y • ((1 : B ⧸ I) ⊗ₜ[B] ω) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hy]
      exact Submodule.smul_mem _ y (hone ω)
    | add x z hx hz => exact add_mem hx hz
  let rows : Fin (E.numCoords - (F.relativeDimension - 1)) → Fin E.numCoords → B ⧸ I :=
    fun a j => π (E.restriction (E.derivation j (f a)))
  have hrows : ∀ a, ∑ j, rows a j • gen j = 0 := by
    intro a
    have hfa : E.restriction (f a) ∈ Ideal.span {F.parameter ^ m} := by
      have := hf a
      unfold EtaleCoordinateChart.vanishingIdeal at this
      exact Ideal.mem_comap.mp this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hfa
    have hsum : ∑ j, rows a j • gen j =
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k[X] B (E.restriction (f a)) := by
      rw [hexp, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, ← algebraMap_smul (B ⧸ I)]
      rfl
    rw [hsum, ← hc, mul_comm, hDpow, hkill]
  have hmin : (Matrix.of fun a b => rows a (l b)).det ∈
      fittingIdeal (B ⧸ I) ((B ⧸ I) ⊗[B] Ω[B⁄k[X]]) (F.relativeDimension - 1) := by
    rw [fittingIdeal_eq_minorsIdeal_of_span_eq_top (B ⧸ I) ((B ⧸ I) ⊗[B] Ω[B⁄k[X]])
      (F.relativeDimension - 1) E.numCoords gen hspan, minorsIdeal_eq_rowMinorsIdeal]
    exact det_submatrix_mem_rowMinorsIdeal rows l hrows
  haveI : Algebra.FiniteType k[X] B := F.finiteType
  haveI : Module.Finite B Ω[B⁄k[X]] := inferInstance
  rw [fittingIdeal_baseChange B (B ⧸ I) Ω[B⁄k[X]] (F.relativeDimension - 1) inferInstance,
    fittingIdeal_below_rank_eq_bot k B F hD, Ideal.map_bot, Ideal.mem_bot] at hmin
  have hdet : (Matrix.of fun a b => rows a (l b)).det =
      (π.comp E.restriction.toRingHom) (Matrix.of fun a b => E.derivation (l b) (f a)).det := by
    rw [RingHom.map_det]
    rfl
  rw [hdet] at hmin
  unfold EtaleCoordinateChart.vanishingIdeal
  exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hmin)

end DerivativeMinors

theorem derivative_minor_mem_of_differential_expansion (hΩ : DifferentialExpansionInCoordinates.{u}) : DerivativeMinorMem.{u} := by
  unfold DerivativeMinorMem
  intro k B A _ _ _ _ _ F E m f l hf
  by_cases hD : 1 ≤ F.relativeDimension
  · have hle := E.relativeDimension_le_numCoords
    have hp : E.codim + 1 = E.numCoords - (F.relativeDimension - 1) := by
      unfold EtaleCoordinateChart.codim
      omega
    exact DerivativeMinors.det_derivative_minor_mem hΩ E hD m (E.codim + 1) hp f l hf
  · exfalso
    have h := Fintype.card_le_of_embedding l
    simp only [Fintype.card_fin] at h
    unfold EtaleCoordinateChart.codim at h
    omega

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

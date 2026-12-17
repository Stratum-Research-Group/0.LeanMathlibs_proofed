import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.SupremumNorms
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.ValuativeBounds
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

section

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B] {κ : Type u} [Field κ] [Algebra k κ]

theorem awayExtension_algebraMap {s : B} (ξ : B →ₐ[k] HahnRing κ) (hs : IsUnit (ξ s)) (b : B) :
    awayPointExtension ξ hs (algebraMap B (Localization.Away s) b) = ξ b := by
  show IsLocalization.Away.lift s hs (algebraMap B (Localization.Away s) b) = ξ b
  exact IsLocalization.Away.lift_eq s hs b

theorem awayExtension_comp_algebraMap {s : B} (ξ : B →ₐ[k] HahnRing κ) (hs : IsUnit (ξ s)) :
    (awayPointExtension ξ hs).comp (IsScalarTower.toAlgHom k B (Localization.Away s)) = ξ := by
  exact AlgHom.ext fun b => awayExtension_algebraMap ξ hs b

theorem awayExtension_restrict {s : B} (y : Localization.Away s →ₐ[k] HahnRing κ) :
    ∃ hs : IsUnit ((y.comp (IsScalarTower.toAlgHom k B (Localization.Away s))) s),
      awayPointExtension (y.comp (IsScalarTower.toAlgHom k B (Localization.Away s))) hs = y := by
  have hs : IsUnit ((y.comp (IsScalarTower.toAlgHom k B (Localization.Away s))) s) :=
    (IsLocalization.Away.algebraMap_isUnit s).map y
  refine ⟨hs, AlgHom.coe_ringHom_injective ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun b => ?_)
  exact awayExtension_algebraMap _ hs b

theorem exists_isUnit_of_cover {n : ℕ} (s : Fin n → B) (T : B) (hcov : Ideal.span (Set.range s) ⊔ Ideal.span {T} = ⊤)
    (ξ : B →ₐ[k] HahnRing κ) (hT : hahnNorm (ξ T) < 1) : ∃ m, IsUnit (ξ (s m)) := by
  by_contra h
  push Not at h
  let J : Ideal B :=
    { carrier := {b | hahnNorm (ξ b) < 1}
      add_mem' := fun {a b} ha hb => by
        show hahnNorm (ξ (a + b)) < 1
        rw [map_add]
        exact lt_of_le_of_lt (HahnNorm.hahnNorm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by
        show hahnNorm (ξ 0) < 1
        rw [map_zero, HahnNorm.hahnNorm_zero]
        norm_num
      smul_mem' := fun c {b} hb => by
        show hahnNorm (ξ (c * b)) < 1
        rw [map_mul, HahnNorm.hahnNorm_mul]
        calc hahnNorm (ξ c) * hahnNorm (ξ b) ≤ 1 * hahnNorm (ξ b) :=
              mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one _) (HahnNorm.hahnNorm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hb }
  have hsJ : ∀ m, s m ∈ J := fun m =>
    lt_of_le_of_ne (HahnNorm.hahnNorm_le_one _)
      (fun he => h m (HahnNorm.isUnit_iff_hahnNorm_eq_one.mpr he))
  have hle : Ideal.span (Set.range s) ⊔ Ideal.span {T} ≤ J := by
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨m, rfl⟩
      exact hsJ m
    · rw [Set.singleton_subset_iff]
      exact hT
  rw [hcov] at hle
  have h1 : hahnNorm (ξ 1) < 1 := hle Submodule.mem_top
  rw [map_one, HahnNorm.hahnNorm_one] at h1
  exact lt_irrefl _ h1

end

section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

theorem mem_ideal_of_norm_bound_smooth {A P : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing P] [Algebra k P]
    [IsDomain P] [IsIntegrallyClosed P] [Algebra A P] [IsScalarTower k A P] [Algebra.Smooth A P]
    (I : Ideal A) (d : ℕ) (t : A) (k₀ : ℕ) (hTk : t ^ k₀ ∈ I) (ht : algebraMap A P t ≠ 0) (x : P)
    (hx : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : P →ₐ[k] HahnRing κ, 0 < hahnNorm (y (algebraMap A P t)) →
      hahnNorm (y (algebraMap A P t)) < 1 →
        hahnNorm (y x) ≤ setNorm (y.comp (IsScalarTower.toAlgHom k A P)) (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I ^ d) : Set A)) :
    x ∈ (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I ^ d)).map (algebraMap A P) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FiniteType A P := Algebra.FiniteType.of_finitePresentation
  have : Algebra.FiniteType k P := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have hbase := integral_closure_ideal_smooth_base_change A P (I ^ d)
  have haa : (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I ^ d)).map (algebraMap A P) =
      Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal ((I ^ d).map (algebraMap A P)) := by
    apply SetLike.ext'
    exact hbase
  refine mem_of_valuative_bound (k := k) (algebraMap A P t) _ (mem_nonZeroDivisors_of_ne_zero ht)
    (m := k₀ * d) ?_ ?_ x ?_
  · rw [pow_mul, ← map_pow, ← map_pow]
    exact Ideal.mem_map_of_mem _
      (Desingularization.FunctorialResolution.IntegralClosurePowers.le_integralClosureIdeal _ (Ideal.pow_mem_pow hTk d))
  · rw [haa]
    intro z hz
    exact integralClosure_integralClosureIdeal_subset _ hz
  · intro κ _ _ hκ y h0 h1
    refine (hx κ hκ y h0 h1).trans (le_of_eq ?_)
    rw [← supNorm_map]
    rfl

theorem mem_ideal_of_norm_bound {A P : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing P] [Algebra k P]
    [IsDomain P] [IsIntegrallyClosed P] (φ : A →ₐ[k] P) (hφ : letI := φ.toRingHom.toAlgebra; Algebra.Smooth A P)
    (I : Ideal A) (d : ℕ) (t : A) (k₀ : ℕ) (hTk : t ^ k₀ ∈ I) (ht : φ t ≠ 0) (x : P)
    (hx : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : P →ₐ[k] HahnRing κ, 0 < hahnNorm (y (φ t)) →
      hahnNorm (y (φ t)) < 1 → hahnNorm (y x) ≤ setNorm (y.comp φ) (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I ^ d) : Set A)) :
    x ∈ (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I ^ d)).map φ := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k A P := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hφA : IsScalarTower.toAlgHom k A P = φ := AlgHom.ext fun _ => rfl
  have h := mem_ideal_of_norm_bound_smooth (k := k) (P := P) I d t k₀ hTk ht x
    (fun κ _ _ hκ y h0 h1 => by rw [hφA]; exact hx κ hκ y h0 h1)
  exact h

end

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers

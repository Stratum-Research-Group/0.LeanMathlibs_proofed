import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Etale.Locus
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
open Polynomial

namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts

namespace StandardEtale

theorem isStandardEtale_of_surjective {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsIntegrallyClosed R] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (Q : StandardEtalePair R) (φ : Q.Ring →ₐ[R] S) (hφ : Function.Surjective φ) :
    Algebra.IsStandardEtale R S := by
  have : Module.IsTorsionFree R S := (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  set x := φ Q.X with hxdef
  have hx : Q.HasMap x := Q.hasMap_X.map φ
  have hint : IsIntegral R x := ⟨Q.f, Q.monic_f, by simpa [aeval_def] using hx.1⟩
  set p := minpoly R x with hpdef
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hint hx.1
  have hpm : p.Monic := minpoly.monic hint
  have hpx : aeval x p = 0 := minpoly.aeval R x
  have hrx : IsUnit (aeval x r) := by
    have h := hx.isUnit_derivative_f
    rw [hr, derivative_mul, map_add, map_mul, map_mul, hpx, zero_mul, add_zero] at h
    exact isUnit_of_mul_isUnit_right h
  obtain ⟨p₁, p₂, n, e⟩ := Q.cond
  rw [hr, derivative_mul] at e
  let Q' : StandardEtalePair R := ⟨p, hpm, Q.g * r,
    ⟨r ^ (n + 1) * p₁, r ^ n * (derivative r * p₁ + r * p₂), n, by linear_combination r ^ n * e⟩⟩
  have hx' : Q'.HasMap x := by
    refine ⟨hpx, ?_⟩
    show IsUnit (aeval x (Q.g * r))
    rw [map_mul]; exact hx.2.mul hrx
  have h1 : aeval Q'.X p = 0 := Q'.hasMap_X.1
  have h2 : IsUnit (aeval Q'.X (Q.g * r)) := Q'.hasMap_X.2
  have hX : Q.HasMap Q'.X := by
    refine ⟨by rw [hr, map_mul, h1, zero_mul], ?_⟩
    rw [map_mul] at h2
    exact isUnit_of_mul_isUnit_left h2
  let ψ := Q.lift Q'.X hX
  have hcomp : (Q'.lift x hx').comp ψ = φ := Q.hom_ext (by simp [ψ, hxdef])
  have hsurj : Function.Surjective (Q'.lift x hx') := by
    intro y
    obtain ⟨b, rfl⟩ := hφ y
    exact ⟨ψ b, by rw [← hcomp]; rfl⟩
  have hinj' : Function.Injective (Q'.lift x hx') := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    let PR : StandardEtalePresentation R Q'.Ring :=
      ⟨Q', Q'.X, Q'.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
    obtain ⟨q, m, hq⟩ := PR.exists_mul_aeval_x_g_pow_eq_aeval_x y
    change y * aeval Q'.X (Q.g * r) ^ m = aeval Q'.X q at hq
    have hq0 : aeval x q = 0 := by
      have := congrArg (Q'.lift x hx') hq
      rw [map_mul, hy, zero_mul, ← aeval_algHom_apply, StandardEtalePair.lift_X] at this
      exact this.symm
    obtain ⟨t, rfl⟩ := minpoly.isIntegrallyClosed_dvd hint hq0
    have h0 : aeval Q'.X (minpoly R x * t) = 0 := by rw [map_mul, ← hpdef, h1, zero_mul]
    exact ((h2.pow m).mul_left_eq_zero).1 (hq.trans h0)
  exact ⟨⟨⟨Q', x, hx', ⟨hinj', hsurj⟩⟩⟩⟩

end StandardEtale

universe u

theorem etaleOfFormallyUnramifiedOverNormalDomain : EtaleOfFormallyUnramifiedOverNormalDomain.{u} := by
  intro P A _ _ _ _ _ _ _ _ hinj _
  have : Algebra.FinitePresentation P A := (Algebra.FinitePresentation.of_finiteType).1 inferInstance
  rw [← Algebra.etaleLocus_eq_univ_iff_etale]
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨s, hs, Q, φ, hφ⟩ :=
    Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := P) q.asIdeal
  have hs0 : s ≠ 0 := fun h => hs (h ▸ q.asIdeal.zero_mem)
  have hle : Submonoid.powers s ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hs0
  have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hle
  have hinj' : Function.Injective (algebraMap P (Localization.Away s)) := by
    rw [IsScalarTower.algebraMap_eq P A]
    exact (IsLocalization.injective _ hle).comp hinj
  have := StandardEtale.isStandardEtale_of_surjective hinj' Q φ hφ
  exact (Algebra.basicOpen_subset_etaleLocus_iff_etale.2 inferInstance)
    (show q ∈ PrimeSpectrum.basicOpen s from hs)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts

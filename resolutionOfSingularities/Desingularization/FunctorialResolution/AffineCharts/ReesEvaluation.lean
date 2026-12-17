import Mathlib
import Desingularization.FunctorialResolution.AffineCharts.IntegralClosureAndConductor
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.AffineCharts

variable {A : Type u} [CommRing A]

section

variable {m : ℕ} (c : Fin m → A) (i : Fin m)

def reesEvaluation : ↥(reesAlgebra (spanIdeal c)) →+* Localization.Away (c i) :=
  (Polynomial.eval₂RingHom (algebraMap A (Localization.Away (c i)))
    (IsLocalization.Away.invSelf (c i) : Localization.Away (c i))).comp
      (reesAlgebra (spanIdeal c)).val.toRingHom

theorem reesEvaluation_apply (p : ↥(reesAlgebra (spanIdeal c))) :
    reesEvaluation c i p = Polynomial.eval₂ (algebraMap A (Localization.Away (c i)))
      (IsLocalization.Away.invSelf (c i) : Localization.Away (c i)) (p : Polynomial A) := rfl

theorem reesEvaluation_gen : reesEvaluation c i (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i)) = 1 := by
  rw [reesEvaluation_apply, Desingularization.Blowup.reesGenerator_coe, Polynomial.eval₂_monomial, pow_one]
  exact IsLocalization.Away.mul_invSelf (c i)

theorem reesEvaluation_degZero (r : A) : reesEvaluation c i (Desingularization.Blowup.reesDegreeZeroEquiv (spanIdeal c) r : ↥(reesAlgebra (spanIdeal c))) =
    algebraMap A (Localization.Away (c i)) r := by
  rw [reesEvaluation_apply, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, Polynomial.eval₂_C]

theorem isUnit_reesEvaluation_gen : IsUnit (reesEvaluation c i (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i))) := by
  rw [reesEvaluation_gen]
  exact isUnit_one

def chartRingToLocalization : ChartRing c i →+* Localization.Away (c i) :=
  (Localization.awayLift (reesEvaluation c i) (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i)) (isUnit_reesEvaluation_gen c i)).comp
    (algebraMap (ChartRing c i) (Localization.Away (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i))))

theorem chartRingToLocalization_apply (z : ChartRing c i) :
    chartRingToLocalization c i z = reesEvaluation c i (z.num : ↥(reesAlgebra (spanIdeal c))) := by
  obtain ⟨j, hj⟩ := z.den_mem
  have hv : reesEvaluation c i (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i)) * 1 = 1 := by rw [reesEvaluation_gen, one_mul]
  have h1 : z.val = Localization.mk (z.num : ↥(reesAlgebra (spanIdeal c)))
      (⟨Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i) ^ j, j, rfl⟩ : Submonoid.powers (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i))) := by
    rw [z.eq_num_div_den]
    congr 1
    exact Subtype.ext hj.symm
  have h2 := Localization.awayLift_mk (reesEvaluation c i) (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i))
    (z.num : ↥(reesAlgebra (spanIdeal c))) 1 hv j
  simp only [one_pow, mul_one] at h2
  simp only [chartRingToLocalization, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, h1]
  exact h2

theorem chartRingToLocalization_chartRingHom (r : A) :
    chartRingToLocalization c i (Desingularization.Blowup.chartRingHom (spanIdeal c) (spanGen c i) r) = algebraMap A (Localization.Away (c i)) r := by
  have h1 : HomogeneousLocalization.val (Desingularization.Blowup.chartRingHom (spanIdeal c) (spanGen c i) r) =
      Localization.mk ((Desingularization.Blowup.reesDegreeZeroEquiv (spanIdeal c) r : ↥(reesAlgebra (spanIdeal c))))
        (1 : ↥(Submonoid.powers (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i)))) := rfl
  simp only [chartRingToLocalization, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, h1,
    Localization.mk_one_eq_algebraMap]
  rw [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_eq, reesEvaluation_degZero]

theorem chartRingToLocalization_injective : Function.Injective (chartRingToLocalization c i) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, r, hr⟩ := Desingularization.Blowup.exists_mul_pow_eq_chartRingHom (spanIdeal c) (spanGen c i) z
  have h1 : algebraMap A (Localization.Away (c i)) r = 0 := by
    rw [← chartRingToLocalization_chartRingHom, ← hr, map_mul, hz, zero_mul]
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c i)) _ r).mp h1
  have hnzd := Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors (spanIdeal c) (spanGen c i)
  have h2 : z * Desingularization.Blowup.chartRingHom (spanIdeal c) (spanGen c i) (c i) ^ (n + M) = 0 := by
    rw [pow_add, ← mul_assoc, hr, ← map_pow, ← map_mul, mul_comm, hM, map_zero]
  exact (mem_nonZeroDivisors_iff.mp (pow_mem hnzd (n + M))).1 z (by rw [mul_comm]; exact h2)

def chartPowIdeal (n : ℕ) : Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A (Localization.Away (c i))
    ((IsLocalization.Away.invSelf (c i) : Localization.Away (c i)) ^ n))
    (Subalgebra.toSubmodule (chartSubalgebra c i))

theorem mem_chartPowIdeal (n : ℕ) (x : A) : x ∈ chartPowIdeal c i n ↔
    algebraMap A (Localization.Away (c i)) x *
      (IsLocalization.Away.invSelf (c i) : Localization.Away (c i)) ^ n ∈ chartSubalgebra c i := by
  simp only [chartPowIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
    Subalgebra.mem_toSubmodule, Algebra.smul_def]

theorem pow_le_chartPowIdeal (n : ℕ) : spanIdeal c ^ n ≤ chartPowIdeal c i n := by
  induction n with
  | zero =>
    intro x _
    rw [mem_chartPowIdeal, pow_zero, mul_one]
    exact (chartSubalgebra c i).algebraMap_mem x
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro y hy w hw
    have hw' : w ∈ chartPowIdeal c i 1 := by
      refine (Ideal.span_le.mpr ?_) hw
      rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, mem_chartPowIdeal, pow_one]
      exact Algebra.subset_adjoin ⟨l, rfl⟩
    rw [mem_chartPowIdeal] at hw' ⊢
    have := mul_mem ((mem_chartPowIdeal c i n y).mp (ih hy)) hw'
    convert this using 1
    rw [map_mul, pow_succ, pow_one]
    ring

theorem chartRingToLocalization_mem (z : ChartRing c i) : chartRingToLocalization c i z ∈ chartSubalgebra c i := by
  rw [chartRingToLocalization_apply]
  obtain ⟨x, hx, hnum⟩ := (Desingularization.Blowup.mem_reesGrading_iff_monomial (spanIdeal c) z.deg
    (z.num : ↥(reesAlgebra (spanIdeal c)))).mp z.num_mem_deg
  rw [reesEvaluation_apply, hnum, Polynomial.eval₂_monomial]
  exact (mem_chartPowIdeal c i _ x).mp (pow_le_chartPowIdeal c i _ hx)

theorem chartRingToLocalization_chartFrac (l : Fin m) :
    chartRingToLocalization c i (Desingularization.Blowup.chartFraction (spanIdeal c) (spanGen c i) (spanGen c l)) =
      algebraMap A (Localization.Away (c i)) (c l) *
        (IsLocalization.Away.invSelf (c i) : Localization.Away (c i)) := by
  have h := congrArg (chartRingToLocalization c i) (Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul (spanIdeal c) (spanGen c i) (spanGen c l))
  rw [map_mul, chartRingToLocalization_chartRingHom, chartRingToLocalization_chartRingHom] at h
  have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away (c i)) (c i)
  calc chartRingToLocalization c i (Desingularization.Blowup.chartFraction (spanIdeal c) (spanGen c i) (spanGen c l))
      = chartRingToLocalization c i (Desingularization.Blowup.chartFraction (spanIdeal c) (spanGen c i) (spanGen c l)) *
          (algebraMap A (Localization.Away (c i)) (c i) *
            (IsLocalization.Away.invSelf (c i) : Localization.Away (c i))) := by rw [hu, mul_one]
    _ = _ := by
      have h' : algebraMap A (Localization.Away (c i)) (c l) =
          chartRingToLocalization c i (Desingularization.Blowup.chartFraction (spanIdeal c) (spanGen c i) (spanGen c l)) *
            algebraMap A (Localization.Away (c i)) (c i) := h
      rw [h']
      ring

theorem exists_chartRingToLocalization_eq (y : Localization.Away (c i)) (hy : y ∈ chartSubalgebra c i) :
    ∃ z, chartRingToLocalization c i z = y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨_, chartRingToLocalization_chartFrac c i l⟩
  | algebraMap r => exact ⟨_, chartRingToLocalization_chartRingHom c i r⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

end

theorem nonempty_chartRing_ringEquiv_chartSubalgebra {m : ℕ} (c : Fin m → A) (i : Fin m) : Nonempty (ChartRing c i ≃+* chartSubalgebra c i) := by
  refine ⟨RingEquiv.ofBijective
    ((chartRingToLocalization c i).codRestrict (chartSubalgebra c i) (chartRingToLocalization_mem c i)) ⟨?_, ?_⟩⟩
  · intro a b hab
    exact chartRingToLocalization_injective c i (congrArg Subtype.val hab)
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := exists_chartRingToLocalization_eq c i y hy
    exact ⟨z, Subtype.ext hz⟩

theorem chartSubalgebra_reduced_noetherian_finiteType (k : Type u) [Field k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    {m : ℕ} (c : Fin m → A) (i : Fin m) :
    ∃ _ : Algebra k (chartSubalgebra c i), IsReduced (chartSubalgebra c i) ∧ IsNoetherianRing (chartSubalgebra c i) ∧
      Algebra.FiniteType k (chartSubalgebra c i) := by
  letI inst : Algebra k (chartSubalgebra c i) :=
    ((algebraMap A (chartSubalgebra c i)).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A (chartSubalgebra c i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI hA : Algebra.FiniteType A (chartSubalgebra c i) := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  haveI hk : Algebra.FiniteType k (chartSubalgebra c i) :=
    Algebra.FiniteType.trans (S := A) inferInstance hA
  refine ⟨inst, ?_, Algebra.FiniteType.isNoetherianRing k (chartSubalgebra c i), hk⟩
  exact isReduced_of_injective (chartSubalgebra c i).val.toRingHom Subtype.val_injective

end Desingularization.FunctorialResolution.AffineCharts

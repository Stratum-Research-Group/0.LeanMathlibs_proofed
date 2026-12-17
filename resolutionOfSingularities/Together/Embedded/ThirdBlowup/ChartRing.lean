import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversalLift

open AlgebraicGeometry CategoryTheory

universe u

namespace Together.Embedded.ThirdBlowup

open Desingularization Desingularization.Blowup

variable {R : Type u} [CommRing R]

def chartGen {m : ℕ} (g : Fin m → R) (I : Ideal R) (hg : Ideal.span (Set.range g) = I) (i : Fin m) : I :=
  ⟨g i, hg ▸ Ideal.subset_span ⟨i, rfl⟩⟩

noncomputable def chartFrac {m : ℕ} (g : Fin m → R) (i j : Fin m) : affineBlowupAlgebra g i :=
  ⟨IsLocalization.mk' (Localization.Away (g i)) (g j) (⟨g i, Submonoid.mem_powers _⟩ : Submonoid.powers (g i)),
    Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem algebraMap_mem_nonZeroDivisors_affineBlowupAlgebra {m : ℕ} (g : Fin m → R) (i : Fin m) {s : R}
    (hs : s ∈ nonZeroDivisors R) :
    algebraMap R (affineBlowupAlgebra g i) s ∈ nonZeroDivisors (affineBlowupAlgebra g i) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply Subtype.ext
  have hx' : (x : Localization.Away (g i)) * algebraMap R (Localization.Away (g i)) s = 0 := by
    have := congrArg (fun y : affineBlowupAlgebra g i => (y : Localization.Away (g i))) hx
    simpa using this
  obtain ⟨⟨r, t⟩, hrt⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (g i)) (x : Localization.Away (g i))
  simp only at hrt
  rw [← hrt] at hx' ⊢
  rw [ZeroMemClass.coe_zero, IsLocalization.mk'_eq_zero_iff]
  have hspec := IsLocalization.mk'_spec (Localization.Away (g i)) r t
  have h2 : algebraMap R (Localization.Away (g i)) (r * s) = 0 := by
    rw [map_mul]
    linear_combination (algebraMap R (Localization.Away (g i)) (t : R)) * hx' -
      (algebraMap R (Localization.Away (g i)) s) * hspec
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (g i)) _ _).mp h2
  refine ⟨c, ?_⟩
  have : ((c : R) * r) * s = 0 := by rw [mul_assoc]; exact hc
  exact (mem_nonZeroDivisors_iff_right.mp hs) _ this

section Chart

variable {m : ℕ} (g : Fin m → R) (I : Ideal R) (hg : Ideal.span (Set.range g) = I) (i : Fin m)

theorem chartFrac_mul_algebraMap (j : Fin m) :
    chartFrac g i j * algebraMap R (affineBlowupAlgebra g i) (g i) = algebraMap R (affineBlowupAlgebra g i) (g j) := by
  apply Subtype.ext
  exact IsLocalization.mk'_spec (Localization.Away (g i)) (g j) _

private theorem chartRing_gen_mem_nonZeroDivisors :
    algebraMap R (affineBlowupAlgebra g i) (g i) ∈ nonZeroDivisors (affineBlowupAlgebra g i) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply Subtype.ext
  have hx' : (x : Localization.Away (g i)) * algebraMap R (Localization.Away (g i)) (g i) = 0 := by
    have := congrArg (fun y : affineBlowupAlgebra g i => (y : Localization.Away (g i))) hx
    simpa using this
  have hu : IsUnit (algebraMap R (Localization.Away (g i)) (g i)) := IsLocalization.Away.algebraMap_isUnit _
  simpa using (hu.mul_left_eq_zero).mp hx'

include hg in
private theorem chartRing_map_eq_span :
    Ideal.map (algebraMap R (affineBlowupAlgebra g i)) I =
      Ideal.span {algebraMap R (affineBlowupAlgebra g i) (g i)} := by
  rw [← hg, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ← chartFrac_mul_algebraMap g i j]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨g i, ⟨i, rfl⟩, rfl⟩

private noncomputable def chartReesLift : reesAlgebra I →+* affineBlowupAlgebra g i :=
  reesAlgebraLift I (algebraMap R (affineBlowupAlgebra g i)) (algebraMap R (affineBlowupAlgebra g i) (g i))
    (chartRing_map_eq_span g I hg i) (chartRing_gen_mem_nonZeroDivisors g i)

private theorem chartReesLift_reesGenerator :
    chartReesLift g I hg i (reesGenerator I (chartGen g I hg i)) = 1 :=
  reesAlgebraLift_reesGenerator _ _ _ _ _ _ rfl

private noncomputable def chartLocLift :
    Localization.Away (reesGenerator I (chartGen g I hg i)) →+* affineBlowupAlgebra g i :=
  IsLocalization.Away.lift (reesGenerator I (chartGen g I hg i)) (g := chartReesLift g I hg i)
    (by rw [chartReesLift_reesGenerator]; exact isUnit_one)

private noncomputable def chartHom :
    HomogeneousLocalization.Away (reesGrading I) (reesGenerator I (chartGen g I hg i)) →+*
      affineBlowupAlgebra g i :=
  (chartLocLift g I hg i).comp
    (algebraMap (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I (chartGen g I hg i)))
      (Localization.Away (reesGenerator I (chartGen g I hg i))))

private theorem chartHom_chartRingHom (r : R) :
    chartHom g I hg i (chartRingHom I (chartGen g I hg i) r) = algebraMap R (affineBlowupAlgebra g i) r := by
  rw [chartRingHom_apply]
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have hval : (HomogeneousLocalization.fromZeroRingHom (reesGrading I)
      (Submonoid.powers (reesGenerator I (chartGen g I hg i))) (reesDegreeZeroEquiv I r)).val =
      algebraMap (reesAlgebra I) (Localization.Away (reesGenerator I (chartGen g I hg i)))
        (algebraMap R (reesAlgebra I) r) := by
    rw [← Localization.mk_one_eq_algebraMap]
    have : ((reesDegreeZeroEquiv I r : reesGrading I 0) : reesAlgebra I) = algebraMap R (reesAlgebra I) r := by
      apply Subtype.ext
      rw [reesDegreeZeroEquiv_coe_coe]
      rfl
    rw [← this]
    rfl
  rw [hval, chartLocLift, IsLocalization.Away.lift, IsLocalization.lift_eq, chartReesLift,
    reesAlgebraLift_algebraMap]

private theorem chartHom_chartFraction (j : Fin m) :
    chartHom g I hg i (chartFraction I (chartGen g I hg i) (chartGen g I hg j)) = chartFrac g i j := by
  have h1 := congrArg (chartHom g I hg i)
    (chartRingHom_coe_eq_chartFraction_mul I (chartGen g I hg i) (chartGen g I hg j))
  rw [map_mul, chartHom_chartRingHom, chartHom_chartRingHom] at h1
  have h2 := chartFrac_mul_algebraMap g i j
  have h3 : (chartHom g I hg i (chartFraction I (chartGen g I hg i) (chartGen g I hg j)) - chartFrac g i j) *
      algebraMap R (affineBlowupAlgebra g i) (g i) = 0 := by
    have e1 : ((chartGen g I hg j : I) : R) = g j := rfl
    have e2 : ((chartGen g I hg i : I) : R) = g i := rfl
    rw [e1, e2] at h1
    linear_combination -h2 - h1
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp (chartRing_gen_mem_nonZeroDivisors g i)) _ h3)

private theorem chartHom_injective : Function.Injective (chartHom g I hg i) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, r, hnr⟩ := exists_mul_pow_eq_chartRingHom I (chartGen g I hg i) z
  have hr : algebraMap R (affineBlowupAlgebra g i) r = 0 := by
    rw [← chartHom_chartRingHom g I hg i r, ← hnr, map_mul, hz, zero_mul]
  have hr' : algebraMap R (Localization.Away (g i)) r = 0 := by
    have := congrArg (fun y : affineBlowupAlgebra g i => (y : Localization.Away (g i))) hr
    simpa using this
  obtain ⟨⟨c, k, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (g i)) _ _).mp hr'
  simp only at hc
  have hnz := chartRingHom_mem_nonZeroDivisors I (chartGen g I hg i)
  have hpow : (chartRingHom I (chartGen g I hg i) ((chartGen g I hg i : I) : R)) ^ (n + k) ∈
      nonZeroDivisors _ := pow_mem hnz _
  apply (mem_nonZeroDivisors_iff_right.mp hpow) z
  rw [pow_add, ← mul_assoc, hnr]
  have : (chartGen g I hg i : R) = g i := rfl
  rw [this, ← map_pow, ← map_mul, mul_comm, hc, map_zero]

private noncomputable def chartAlgHom :
    HomogeneousLocalization.Away (reesGrading I) (reesGenerator I (chartGen g I hg i)) →ₐ[R]
      affineBlowupAlgebra g i :=
  { chartHom g I hg i with
    commutes' := fun r => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [algebraMap_chart_apply, chartHom_chartRingHom] }

private theorem chartHom_surjective : Function.Surjective (chartHom g I hg i) := by
  rintro ⟨y, hy⟩
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨_, chartHom_chartFraction g I hg i j⟩
  | algebraMap r => exact ⟨_, chartHom_chartRingHom g I hg i r⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩

noncomputable def chartAlgEquiv :
    HomogeneousLocalization.Away (reesGrading I) (reesGenerator I (chartGen g I hg i)) ≃ₐ[R]
      affineBlowupAlgebra g i :=
  AlgEquiv.ofBijective (chartAlgHom g I hg i) ⟨chartHom_injective g I hg i, chartHom_surjective g I hg i⟩

theorem chartAlgEquiv_chartFraction (j : Fin m) :
    chartAlgEquiv g I hg i (chartFraction I (chartGen g I hg i) (chartGen g I hg j)) = chartFrac g i j :=
  chartHom_chartFraction g I hg i j

theorem chartAlgEquiv_chartRingHom (r : R) :
    chartAlgEquiv g I hg i (chartRingHom I (chartGen g I hg i) r) = algebraMap R (affineBlowupAlgebra g i) r :=
  chartHom_chartRingHom g I hg i r

end Chart

end Together.Embedded.ThirdBlowup

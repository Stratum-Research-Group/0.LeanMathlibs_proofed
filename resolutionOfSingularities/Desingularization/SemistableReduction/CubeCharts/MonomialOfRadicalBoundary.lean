import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.LaurentMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem isMonomialOfRadicalEqBoundary_of_regularChart (hRS : RegularChartLogCoordCorrespondence k) (hMonomialDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonomialUnitExponentZero : LogCharts.MonomialUnitExponentZero k) : IsMonomialOfRadicalEqBoundary k := by
  intro K _ _ η C p m hp hp0 h hm hm0 hpm
  have hmon := hRS.mon C
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (RegularChartLogCoordCorrespondence.monomialCoord_mem_nonUnits C i).1
  have hX : (∏ i, C.x i) ∈ C.R := C.R.prod_mem fun i _ => hxR i
  have hMonp : C.IsMonomial p := (hmon.2.1 p hp).2 (IsMonomialOfRadicalEqBoundary.mem_monomials_principalIdeal_of_radical_subset C.R hp hp0 hX (by rw [h]))
  refine ⟨hMonp, ?_, ?_⟩
  rotate_left
  · have hpm' : p ^ 1 ∈ Desingularization.LogRegularModels.spanIn C.R {m} :=
      (RegularChartLogCoordCorrespondence.mem_spanIn_singleton_iff C.R m _).2 ⟨p / m, hpm, by rw [pow_one, div_mul_cancel₀ p hm0]⟩
    exact (hmon.2.1 m hm).2 (IsMonomialOfRadicalEqBoundary.mem_monomials_principalIdeal_of_radical_subset C.R hm hm0 hX (by rw [← h]; exact RegularChartLogCoordCorrespondence.radical_singleton_subset_of_pow_mem_spanIn C.R 1 hpm'))
  obtain ⟨-, n, hn⟩ : p ∈ Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} := by
    rw [← h]
    exact ⟨hp, 1, (RegularChartLogCoordCorrespondence.mem_spanIn_singleton_iff C.R p _).2 ⟨1, C.R.one_mem, by rw [pow_one, one_mul]⟩⟩
  obtain ⟨c, hc, hpc⟩ := (RegularChartLogCoordCorrespondence.mem_spanIn_singleton_iff C.R _ _).1 hn
  set e := RegularChartLogCoordCorrespondence.coordUnits C with he
  have hM1 : RegularChartLogCoordCorrespondence.laurentMonomial e (fun _ => 1) = ∏ i, C.x i := by rw [RegularChartLogCoordCorrespondence.laurentMonomial_one]; simp [he, RegularChartLogCoordCorrespondence.coordUnits]
  have hMne : ∀ a, RegularChartLogCoordCorrespondence.laurentMonomial e a ≠ 0 := RegularChartLogCoordCorrespondence.laurentMonomial_ne_zero e
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at hpc; exact pow_ne_zero n hp0 hpc
  obtain ⟨a, ha⟩ := hMonp
  rw [← RegularChartLogCoordCorrespondence.laurentMonomial_coordUnits] at ha
  rw [← hM1] at hpc
  have hcu : c / RegularChartLogCoordCorrespondence.laurentMonomial e (n • a - fun _ => 1) = (p / RegularChartLogCoordCorrespondence.laurentMonomial e a) ^ n := by
    have h1 : RegularChartLogCoordCorrespondence.laurentMonomial e (n • a - fun _ => 1) * RegularChartLogCoordCorrespondence.laurentMonomial e (fun _ => 1) = RegularChartLogCoordCorrespondence.laurentMonomial e a ^ n := by
      rw [← RegularChartLogCoordCorrespondence.laurentMonomial_add, sub_add_cancel, IsMonomialOfRadicalEqBoundary.laurentMonomial_nsmul]
    have := hMne a; have := hMne (n • a - fun _ => 1); have := hMne (fun _ => 1)
    rw [div_pow, hpc, ← h1]; field_simp
  have hMonc : C.IsMonomial c := ⟨n • a - fun _ => 1, by rw [← RegularChartLogCoordCorrespondence.laurentMonomial_coordUnits, hcu]; exact IsMonomialOfRadicalEqBoundary.isUnitIn_pow ha n⟩
  have hcMono := (hmon.2.1 c hc).1 hMonc
  have hrad : Desingularization.LogRegularModels.radical C.R (Desingularization.LogRegularModels.spanIn C.R {∏ i, C.x i}) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} := by
    simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn, Submodule.span_eq]
  obtain ⟨b, hb', hbu'⟩ : ∃ b : Fin C.r → ℤ, (∀ i, 0 ≤ b i) ∧ Desingularization.LogRegularModels.IsUnitIn C.R (c / RegularChartLogCoordCorrespondence.laurentMonomial e b) :=
    hMonomialDivisorUnitTimesMonomial K (principalIdeal (∏ i, C.x i)) C.R C.pt (RegularChartLogCoordCorrespondence.logCoord C (Desingularization.LogRegularModels.spanIn C.R {∏ i, C.x i}) hrad) c hcMono
  have hid : RegularChartLogCoordCorrespondence.laurentMonomial e ((fun _ => 1) + b - n • a) = (p / RegularChartLogCoordCorrespondence.laurentMonomial e a) ^ n / (c / RegularChartLogCoordCorrespondence.laurentMonomial e b) := by
    have h2 : RegularChartLogCoordCorrespondence.laurentMonomial e ((fun _ => 1) + b - n • a) * RegularChartLogCoordCorrespondence.laurentMonomial e (n • a) =
        RegularChartLogCoordCorrespondence.laurentMonomial e (fun _ => 1) * RegularChartLogCoordCorrespondence.laurentMonomial e b := by
      rw [← RegularChartLogCoordCorrespondence.laurentMonomial_add, sub_add_cancel, RegularChartLogCoordCorrespondence.laurentMonomial_add]
    rw [IsMonomialOfRadicalEqBoundary.laurentMonomial_nsmul] at h2
    have := hMne a; have := hMne b; have := hMne ((fun _ => 1) + b - n • a); have := hMne (fun _ => 1)
    rw [div_pow, hpc]
    field_simp
    exact h2
  have hunit : Desingularization.LogRegularModels.IsUnitIn C.R (RegularChartLogCoordCorrespondence.laurentMonomial e ((fun _ => 1) + b - n • a)) := by
    rw [hid, div_eq_mul_inv]; exact IsMonomialOfRadicalEqBoundary.isUnitIn_mul (IsMonomialOfRadicalEqBoundary.isUnitIn_pow ha n) (IsMonomialOfRadicalEqBoundary.isUnitIn_inv hbu')
  have h0 : (fun _ => 1) + b - n • a = 0 :=
    hMonomialUnitExponentZero K (principalIdeal (∏ i, C.x i)) C.R C.pt (RegularChartLogCoordCorrespondence.logCoord C (Desingularization.LogRegularModels.spanIn C.R {∏ i, C.x i}) hrad) _ hunit
  have ha1 : ∀ i, 1 ≤ a i := by
    intro i
    have h3 := congrFun h0 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h3
    have h4 := hb' i
    by_contra hlt
    have : (n : ℤ) * a i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by omega)
    omega
  have hfin : p / ∏ i, C.x i = p / RegularChartLogCoordCorrespondence.laurentMonomial e a * RegularChartLogCoordCorrespondence.laurentMonomial e (a - fun _ => 1) := by
    have h3 : RegularChartLogCoordCorrespondence.laurentMonomial e (a - fun _ => 1) * RegularChartLogCoordCorrespondence.laurentMonomial e (fun _ => 1) = RegularChartLogCoordCorrespondence.laurentMonomial e a := by
      rw [← RegularChartLogCoordCorrespondence.laurentMonomial_add, sub_add_cancel]
    have := hMne a; have := hMne (a - fun _ => 1); have := hMne (fun _ => 1)
    rw [← hM1, ← h3]; field_simp
  rw [hfin]
  refine C.R.mul_mem ha.1 (RegularChartLogCoordCorrespondence.laurentMonomial_mem_of_nonneg C.R e (fun i => ?_) _ fun i => ?_)
  · simp only [he, RegularChartLogCoordCorrespondence.coordUnits, Units.val_mk0]; exact hxR i
  · simp only [Pi.sub_apply]; linarith [ha1 i]

end Desingularization.SemistableReduction.CubeTranslations

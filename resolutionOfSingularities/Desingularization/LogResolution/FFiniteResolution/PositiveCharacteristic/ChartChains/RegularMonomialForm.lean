import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.MonomialsOfRadical
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem regularMonomialForm_of_snc (hRS : RegularChartLogCoord k) (hMonomialDivisorEqUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialUnitExponentEqZero : LogCharts.MonomialUnitExponentEqZero k) : MonomialOfRadicalEqBoundary k := by
  intro K _ _ η C p m hp hp0 h hm hm0 hpm
  have hmon := hRS.mon C
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (RegularChartLogCoord.logCoord_mem_nonUnitsIn C i).1
  have hX : (∏ i, C.x i) ∈ C.R := C.R.prod_mem fun i _ => hxR i
  have hMonp : C.IsMonomial p := (hmon.2.1 p hp).2 (MonomialOfRadicalEqBoundary.mem_monomials_of_radical_subset C.R hp hp0 hX (by rw [h]))
  refine ⟨hMonp, ?_, ?_⟩
  rotate_left
  · have hpm' : p ^ 1 ∈ spanIn C.R {m} :=
      (RegularChartLogCoord.mem_spanIn_singleton C.R m _).2 ⟨p / m, hpm, by rw [pow_one, div_mul_cancel₀ p hm0]⟩
    exact (hmon.2.1 m hm).2 (MonomialOfRadicalEqBoundary.mem_monomials_of_radical_subset C.R hm hm0 hX (by rw [← h]; exact RegularChartLogCoord.radicalIn_subset_of_pow_mem_spanIn C.R 1 hpm'))
  obtain ⟨-, n, hn⟩ : p ∈ radicalIn C.R {∏ i, C.x i} := by
    rw [← h]
    exact ⟨hp, 1, (RegularChartLogCoord.mem_spanIn_singleton C.R p _).2 ⟨1, C.R.one_mem, by rw [pow_one, one_mul]⟩⟩
  obtain ⟨c, hc, hpc⟩ := (RegularChartLogCoord.mem_spanIn_singleton C.R _ _).1 hn
  set e := RegularChartLogCoord.boundaryUnits C with he
  have hM1 : RegularChartLogCoord.laurentMonomial e (fun _ => 1) = ∏ i, C.x i := by rw [RegularChartLogCoord.laurentMonomial_one]; simp [he, RegularChartLogCoord.boundaryUnits]
  have hMne : ∀ a, RegularChartLogCoord.laurentMonomial e a ≠ 0 := RegularChartLogCoord.laurentMonomial_ne_zero e
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at hpc; exact pow_ne_zero n hp0 hpc
  obtain ⟨a, ha⟩ := hMonp
  rw [← RegularChartLogCoord.laurentMonomial_boundaryUnits] at ha
  rw [← hM1] at hpc
  have hcu : c / RegularChartLogCoord.laurentMonomial e (n • a - fun _ => 1) = (p / RegularChartLogCoord.laurentMonomial e a) ^ n := by
    have h1 : RegularChartLogCoord.laurentMonomial e (n • a - fun _ => 1) * RegularChartLogCoord.laurentMonomial e (fun _ => 1) = RegularChartLogCoord.laurentMonomial e a ^ n := by
      rw [← RegularChartLogCoord.laurentMonomial_add, sub_add_cancel, MonomialOfRadicalEqBoundary.monomial_nsmul]
    have := hMne a; have := hMne (n • a - fun _ => 1); have := hMne (fun _ => 1)
    rw [div_pow, hpc, ← h1]; field_simp
  have hMonc : C.IsMonomial c := ⟨n • a - fun _ => 1, by rw [← RegularChartLogCoord.laurentMonomial_boundaryUnits, hcu]; exact MonomialOfRadicalEqBoundary.isUnitIn_pow ha n⟩
  have hcMono := (hmon.2.1 c hc).1 hMonc
  have hrad : radicalIn C.R (spanIn C.R {∏ i, C.x i}) = radicalIn C.R {∏ i, C.x i} := by
    simp only [radicalIn, spanIn, Submodule.span_eq]
  obtain ⟨b, hb', hbu'⟩ : ∃ b : Fin C.r → ℤ, (∀ i, 0 ≤ b i) ∧ IsUnitIn C.R (c / RegularChartLogCoord.laurentMonomial e b) :=
    hMonomialDivisorEqUnitMul K (principalIdeal (∏ i, C.x i)) C.R C.pt (RegularChartLogCoord.toLogCoord C (spanIn C.R {∏ i, C.x i}) hrad) c hcMono
  have hid : RegularChartLogCoord.laurentMonomial e ((fun _ => 1) + b - n • a) = (p / RegularChartLogCoord.laurentMonomial e a) ^ n / (c / RegularChartLogCoord.laurentMonomial e b) := by
    have h2 : RegularChartLogCoord.laurentMonomial e ((fun _ => 1) + b - n • a) * RegularChartLogCoord.laurentMonomial e (n • a) =
        RegularChartLogCoord.laurentMonomial e (fun _ => 1) * RegularChartLogCoord.laurentMonomial e b := by
      rw [← RegularChartLogCoord.laurentMonomial_add, sub_add_cancel, RegularChartLogCoord.laurentMonomial_add]
    rw [MonomialOfRadicalEqBoundary.monomial_nsmul] at h2
    have := hMne a; have := hMne b; have := hMne ((fun _ => 1) + b - n • a); have := hMne (fun _ => 1)
    rw [div_pow, hpc]
    field_simp
    exact h2
  have hunit : IsUnitIn C.R (RegularChartLogCoord.laurentMonomial e ((fun _ => 1) + b - n • a)) := by
    rw [hid, div_eq_mul_inv]; exact MonomialOfRadicalEqBoundary.isUnitIn_mul (MonomialOfRadicalEqBoundary.isUnitIn_pow ha n) (MonomialOfRadicalEqBoundary.isUnitIn_inv hbu')
  have h0 : (fun _ => 1) + b - n • a = 0 :=
    hMonomialUnitExponentEqZero K (principalIdeal (∏ i, C.x i)) C.R C.pt (RegularChartLogCoord.toLogCoord C (spanIn C.R {∏ i, C.x i}) hrad) _ hunit
  have ha1 : ∀ i, 1 ≤ a i := by
    intro i
    have h3 := congrFun h0 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h3
    have h4 := hb' i
    by_contra hlt
    have : (n : ℤ) * a i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by omega)
    omega
  have hfin : p / ∏ i, C.x i = p / RegularChartLogCoord.laurentMonomial e a * RegularChartLogCoord.laurentMonomial e (a - fun _ => 1) := by
    have h3 : RegularChartLogCoord.laurentMonomial e (a - fun _ => 1) * RegularChartLogCoord.laurentMonomial e (fun _ => 1) = RegularChartLogCoord.laurentMonomial e a := by
      rw [← RegularChartLogCoord.laurentMonomial_add, sub_add_cancel]
    have := hMne a; have := hMne (a - fun _ => 1); have := hMne (fun _ => 1)
    rw [← hM1, ← h3]; field_simp
  rw [hfin]
  refine C.R.mul_mem ha.1 (RegularChartLogCoord.laurentMonomial_mem_of_nonneg C.R e (fun i => ?_) _ fun i => ?_)
  · simp only [he, RegularChartLogCoord.boundaryUnits, Units.val_mk0]; exact hxR i
  · simp only [Pi.sub_apply]; linarith [ha1 i]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

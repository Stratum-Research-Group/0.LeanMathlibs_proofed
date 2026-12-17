import Foliation.AllRanks.Local.Slicing.KummerCoordinatesOnSlice

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing

theorem prod_zpow_eq_zpow_sum {K : Type*} [Field K] {ι : Type*} (x : K) (hx : x ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add₀ hx]

theorem mul_inv_eq_of_atom_identities {F : Type*} [Field F] (Bw PU XLc Tz Twg Xbg Tu Xrh PW XLb MT Ad As Asg : F)
    (hden : Twg * Xbg * (1 + Asg) ≠ 0) (hd : Ad * (Tz * Twg * PW * (Xbg * Xrh * XLb)) = MT)
    (hs : As * (1 + Asg) = Ad - Tu * Asg) :
    Bw * (PU * XLc) * (Tz * (Twg * Xbg) * Tu * Xrh * (PW * XLb) + MT) * (Twg * Xbg * (1 + Asg))⁻¹ =
      Bw * PU * Tz * PW * (XLc * Xrh * XLb) * (Tu + As) := by
  rw [mul_inv_eq_iff_eq_mul₀ hden]
  linear_combination (-(Bw * PU * XLc)) * hd - (Bw * PU * XLc * (Tz * Twg * PW * (Xbg * Xrh * XLb))) * hs

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

theorem prod_zpow_completionLaurentMonomial (Q : SliceLiftChoices P) (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) {ι : Type*} [Fintype ι]
    (v : ι → Fin Q.sliceChart.r → ℤ) (c : ι → ℤ) : ∏ i, Q.completionLaurentMonomial (v i) ^ c i = Q.completionLaurentMonomial (∑ i, c i • v i) := by
  unfold SliceLiftChoices.completionLaurentMonomial
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [prod_zpow_eq_zpow_sum _ (hX l), Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm])

theorem monomial_eq_laurentMonomial {D' : UniformizationData k Ω E} (C : RationalChart D') (b : Fin C.r → ℕ) :
    C.monomial b = C.laurentMonomial (fun j => (b j : ℤ)) := by
  unfold RationalChart.monomial RationalChart.laurentMonomial
  exact Finset.prod_congr rfl (fun j _ => by rw [zpow_natCast])

end

end Foliation.AllRanks.Local.Slicing

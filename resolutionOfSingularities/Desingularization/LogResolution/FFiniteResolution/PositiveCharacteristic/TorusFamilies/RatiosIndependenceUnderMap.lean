import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AppendExponentCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ratiosAlgIndependentMap : RatiosAlgIndependentMap k := by
  intro K K' _ _ _ _ σ φ z z' hD hz' ρ F G hR
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d
    rw [coeff_map]
    exact map_mem_of_dominates φ z z' hD ((hR.1 i).1 d)
  · intro d
    rw [coeff_map]
    exact map_mem_of_dominates φ z z' hD ((hR.1 i).2.1 d)
  · obtain ⟨d, hd⟩ := (hR.1 i).2.2
    exact ⟨d, by rw [coeff_map]; exact isUnitIn_map_of_dominates φ z z' hD hd⟩
  · intro D q' hq'z hu hdeg
    obtain ⟨α₀, hα₀⟩ := hu
    have hsupp := support_subset_exponentBox_of_degreeOf_le hdeg
    have hα₀S : α₀ ∈ exponentBox ρ D := hsupp (MvPolynomial.mem_support_iff.mpr hα₀.2.1)
    classical
    have hv : ∀ d (a : exponentBox ρ D), coeff d (monomialProduct D F G a.1) ∈ z := fun d a =>
      hasCoeffsIn_monomialProduct z F G (fun i => (hR.1 i).1) (fun i => (hR.1 i).2.1) a.1 d
    have hP : ∀ g : exponentBox ρ D → K, (∀ a, g a ∈ z) → (∃ a, IsUnitIn z (g a)) →
        ∃ d, IsUnitIn z (∑ a, g a * coeff d (monomialProduct D F G a.1)) := by
      intro g hg hgu
      obtain ⟨a, ha⟩ := hgu
      have hqz : ∀ β, (polynomialOnBox D g).coeff β ∈ z := by
        intro β
        rw [coeff_polynomialOnBox]
        split_ifs
        · exact hg _
        · exact z.zero_mem
      obtain ⟨d, hd⟩ := hR.2 D (polynomialOnBox D g) hqz ⟨a.1, by rw [coeff_polynomialOnBox_of_mem]; exact ha⟩
        (degreeOf_polynomialOnBox_le g)
      refine ⟨d, ?_⟩
      rw [coeff_homogenizedSum (support_polynomialOnBox_subset g)] at hd
      simpa only [coeff_polynomialOnBox_of_mem] using hd
    obtain ⟨d, hd⟩ := exists_isUnitIn_sum_mul_map_of_dominates φ z z' hD hz' (fun d (a : exponentBox ρ D) => coeff d (monomialProduct D F G a.1)) hv hP
      (fun a => q'.coeff a.1) (fun a => hq'z a.1) ⟨⟨α₀, hα₀S⟩, hα₀⟩
    refine ⟨d, ?_⟩
    rw [coeff_homogenizedSum hsupp]
    simp only [monomialProduct_map, coeff_map]
    exact hd

theorem ratiosAlgIndependentAppendVariables : RatiosAlgIndependentAppendVariables k := by
  intro K _ _ σ σ' z e s e' he he' hdis hz ρ F G hR
  classical
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · simp only [Fin.append_left]
      exact ⟨hasCoeffsIn_renameVars z e (hR.1 i).1, hasCoeffsIn_renameVars z e (hR.1 i).2.1,
        hasUnitCoeff_renameVars z he (hR.1 i).2.2⟩
    · simp only [Fin.append_right]
      refine ⟨hasCoeffsIn_add z (hasCoeffsIn_one z) (hasCoeffsIn_X z _), hasCoeffsIn_one z, ⟨0, ?_⟩⟩
      rw [coeff_zero_one]
      exact isUnitIn_one z
  · intro D q hqz hqu hdeg
    have hsupp := support_subset_exponentBox_of_degreeOf_le hdeg
    set U := (exponentBox (ρ + s) D).filter (fun ν => IsUnitIn z (q.coeff ν)) with hU
    have hUne : U.Nonempty := by
      obtain ⟨ν₀, h₀⟩ := hqu
      exact ⟨ν₀, Finset.mem_filter.mpr ⟨hsupp (MvPolynomial.mem_support_iff.mpr h₀.2.1), h₀⟩⟩
    obtain ⟨ν₁, hν₁U, hmax⟩ := Finset.exists_max_image U (fun ν => ∑ a, rightExponent ν a) hUne
    rw [Finset.mem_filter] at hν₁U
    set γ := rightExponent ν₁ with hγ
    have hγbox : γ ∈ exponentBox s D := ((mem_exponentBox_add_iff ν₁).mp hν₁U.1).2
    have hαbox : leftExponent ν₁ ∈ exponentBox ρ D := ((mem_exponentBox_add_iff ν₁).mp hν₁U.1).1
    set g : exponentBox ρ D → K := fun a => q.coeff (finAppendExponent a.1 γ) with hg
    have hgz : ∀ β, (polynomialOnBox D g).coeff β ∈ z := by
      intro β
      rw [coeff_polynomialOnBox]
      split_ifs
      · exact hqz _
      · exact z.zero_mem
    have hgu : IsUnitIn z ((polynomialOnBox D g).coeff (leftExponent ν₁)) := by
      rw [coeff_polynomialOnBox, dif_pos hαbox]
      simp only [hg, hγ, finAppendExponent_leftExponent_rightExponent]
      exact hν₁U.2
    obtain ⟨d, hd⟩ := hR.2 D (polynomialOnBox D g) hgz ⟨leftExponent ν₁, hgu⟩ (degreeOf_polynomialOnBox_le g)
    rw [coeff_homogenizedSum (support_polynomialOnBox_subset g)] at hd
    simp only [coeff_polynomialOnBox_of_mem, hg] at hd
    have hS : (∑ a : exponentBox ρ D, q.coeff (finAppendExponent a.1 γ) * coeff d (monomialProduct D F G a.1)) =
        ∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α γ) * coeff d (monomialProduct D F G α) :=
      Finset.sum_coe_sort (exponentBox ρ D) (fun α => q.coeff (finAppendExponent α γ) * coeff d (monomialProduct D F G α))
    rw [hS] at hd
    have hsm : ∀ β ∈ (exponentBox s D).erase γ,
        (∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α β) *
          (coeff d (monomialProduct D F G α) * coeff γ (onePlusXPowProd (K := K) β))) ∈ nonUnitsIn z := by
      intro β hβ
      obtain ⟨hne, hβbox⟩ := Finset.mem_erase.mp hβ
      by_cases hc : coeff γ (onePlusXPowProd (K := K) β) = 0
      · simp only [hc, mul_zero, Finset.sum_const_zero]
        exact zero_mem_nonUnitsIn z
      · have hle : γ ≤ β := (coeffSupportLe_onePlusXPowProd β).1 γ hc
        have hle' : ∀ a, γ a ≤ β a := fun a => (Finsupp.le_def.mp hle) a
        have hlt : ∑ a, γ a < ∑ a, β a := by
          have hex : ∃ a, γ a ≠ β a := by
            by_contra hh
            simp only [not_exists, not_not] at hh
            exact hne (Finsupp.ext fun a => (hh a).symm)
          obtain ⟨a, ha⟩ := hex
          exact Finset.sum_lt_sum (fun a _ => hle' a)
            ⟨a, Finset.mem_univ _, lt_of_le_of_ne (hle' a) ha⟩
        refine sum_mem_nonUnitsIn z hz _ _ fun α hα => ?_
        rw [mul_comm]
        refine mul_mem_nonUnitsIn z (z.mul_mem (hasCoeffsIn_monomialProduct z F G (fun i => (hR.1 i).1)
          (fun i => (hR.1 i).2.1) α d) (hasCoeffsIn_onePlusXPowProd z β γ)) ⟨hqz _, fun hu => ?_⟩
        have hmem : finAppendExponent α β ∈ U := Finset.mem_filter.mpr
          ⟨(mem_exponentBox_add_iff _).mpr (by rw [leftExponent_finAppendExponent, rightExponent_finAppendExponent]; exact ⟨hα, hβbox⟩), hu⟩
        have hm := hmax _ hmem
        simp only [rightExponent_finAppendExponent] at hm
        exact absurd (lt_of_lt_of_le hlt hm) (lt_irrefl _)
    refine ⟨Finsupp.mapDomain e d + Finsupp.mapDomain e' γ, ?_⟩
    rw [coeff_homogenizedSum_finAppend he he' hdis F G q hsupp d γ, ← Finset.add_sum_erase _ _ hγbox]
    have hγterm : (∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α γ) *
        (coeff d (monomialProduct D F G α) * coeff γ (onePlusXPowProd (K := K) γ))) =
        ∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α γ) * coeff d (monomialProduct D F G α) := by
      rw [(coeffSupportLe_onePlusXPowProd γ).2]
      simp only [mul_one]
    rw [hγterm]
    have hRn := sum_mem_nonUnitsIn z hz _ _ hsm
    rcases isUnitIn_or_mem_nonUnitsIn z (z.add_mem hd.1 hRn.1) with h | h
    · exact h
    · exfalso
      have hneg := mul_mem_nonUnitsIn z (z.neg_mem z.one_mem) hRn
      have h2 := add_mem_nonUnitsIn z hz h hneg
      rw [neg_one_mul, add_neg_cancel_right] at h2
      exact h2.2 hd

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousFormAppend
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.PolynomialsOnBoxes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem rankInMap : RankInMap k := by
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
    have hsupp := support_subset_box_of_degreeOf_le hdeg
    have hα₀S : α₀ ∈ box ρ D := hsupp (MvPolynomial.mem_support_iff.mpr hα₀.2.1)
    classical
    have hv : ∀ d (a : box ρ D), coeff d (pairMonomial D F G a.1) ∈ z := fun d a =>
      hasCoeffsIn_pairMonomial z F G (fun i => (hR.1 i).1) (fun i => (hR.1 i).2.1) a.1 d
    have hP : ∀ g : box ρ D → K, (∀ a, g a ∈ z) → (∃ a, Desingularization.LogRegularModels.IsUnitIn z (g a)) →
        ∃ d, Desingularization.LogRegularModels.IsUnitIn z (∑ a, g a * coeff d (pairMonomial D F G a.1)) := by
      intro g hg hgu
      obtain ⟨a, ha⟩ := hgu
      have hqz : ∀ β, (polynomialOnBox D g).coeff β ∈ z := by
        intro β
        rw [coeff_polynomialOnBox]
        split_ifs
        · exact hg _
        · exact z.zero_mem
      obtain ⟨d, hd⟩ := hR.2 D (polynomialOnBox D g) hqz
        ⟨a.1, by rw [coeff_polynomialOnBox_coe]; exact ha⟩ (degreeOf_polynomialOnBox_le g)
      refine ⟨d, ?_⟩
      rw [coeff_homogeneousForm (support_polynomialOnBox_subset g)] at hd
      simpa only [coeff_polynomialOnBox_coe] using hd
    obtain ⟨d, hd⟩ := exists_isUnitIn_sum_map_of_dominates φ z z' hD hz' (fun d (a : box ρ D) => coeff d (pairMonomial D F G a.1)) hv hP
      (fun a => q'.coeff a.1) (fun a => hq'z a.1) ⟨⟨α₀, hα₀S⟩, hα₀⟩
    refine ⟨d, ?_⟩
    rw [coeff_homogeneousForm hsupp]
    simp only [pairMonomial_map, coeff_map]
    exact hd

theorem rankInRenameAddVariables : RankInRenameAddVariables k := by
  intro K _ _ σ σ' z e s e' he he' hdis hz ρ F G hR
  classical
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · simp only [Fin.append_left]
      exact ⟨hasCoeffsIn_rename z e (hR.1 i).1, hasCoeffsIn_rename z e (hR.1 i).2.1,
        hasUnitCoeff_rename z he (hR.1 i).2.2⟩
    · simp only [Fin.append_right]
      refine ⟨hasCoeffsIn_add z (hasCoeffsIn_one z) (hasCoeffsIn_X z _), hasCoeffsIn_one z, ⟨0, ?_⟩⟩
      rw [coeff_zero_one]
      exact isUnitIn_one z
  · intro D q hqz hqu hdeg
    have hsupp := support_subset_box_of_degreeOf_le hdeg
    set U := (box (ρ + s) D).filter (fun ν => Desingularization.LogRegularModels.IsUnitIn z (q.coeff ν)) with hU
    have hUne : U.Nonempty := by
      obtain ⟨ν₀, h₀⟩ := hqu
      exact ⟨ν₀, Finset.mem_filter.mpr ⟨hsupp (MvPolynomial.mem_support_iff.mpr h₀.2.1), h₀⟩⟩
    obtain ⟨ν₁, hν₁U, hmax⟩ := Finset.exists_max_image U (fun ν => ∑ a, rightExponents ν a) hUne
    rw [Finset.mem_filter] at hν₁U
    set γ := rightExponents ν₁ with hγ
    have hγbox : γ ∈ box s D := ((mem_box_add_iff ν₁).mp hν₁U.1).2
    have hαbox : leftExponents ν₁ ∈ box ρ D := ((mem_box_add_iff ν₁).mp hν₁U.1).1
    set g : box ρ D → K := fun a => q.coeff (appendExponents a.1 γ) with hg
    have hgz : ∀ β, (polynomialOnBox D g).coeff β ∈ z := by
      intro β
      rw [coeff_polynomialOnBox]
      split_ifs
      · exact hqz _
      · exact z.zero_mem
    have hgu : Desingularization.LogRegularModels.IsUnitIn z ((polynomialOnBox D g).coeff (leftExponents ν₁)) := by
      rw [coeff_polynomialOnBox, dif_pos hαbox]
      simp only [hg, hγ, appendExponents_leftExponents_rightExponents]
      exact hν₁U.2
    obtain ⟨d, hd⟩ := hR.2 D (polynomialOnBox D g) hgz ⟨leftExponents ν₁, hgu⟩ (degreeOf_polynomialOnBox_le g)
    rw [coeff_homogeneousForm (support_polynomialOnBox_subset g)] at hd
    simp only [coeff_polynomialOnBox_coe, hg] at hd
    have hS : (∑ a : box ρ D, q.coeff (appendExponents a.1 γ) * coeff d (pairMonomial D F G a.1)) =
        ∑ α ∈ box ρ D, q.coeff (appendExponents α γ) * coeff d (pairMonomial D F G α) :=
      Finset.sum_coe_sort (box ρ D) (fun α => q.coeff (appendExponents α γ) * coeff d (pairMonomial D F G α))
    rw [hS] at hd
    have hsm : ∀ β ∈ (box s D).erase γ,
        (∑ α ∈ box ρ D, q.coeff (appendExponents α β) *
          (coeff d (pairMonomial D F G α) * coeff γ (prodOneAddXPow (K := K) β))) ∈ Desingularization.LogRegularModels.nonUnits z := by
      intro β hβ
      obtain ⟨hne, hβbox⟩ := Finset.mem_erase.mp hβ
      by_cases hc : coeff γ (prodOneAddXPow (K := K) β) = 0
      · simp only [hc, mul_zero, Finset.sum_const_zero]
        exact Desingularization.SemistableReduction.BallFamilies.PolynomialsOnBoxes.zero_mem_nonunits z
      · have hle : γ ≤ β := (supportLe_prodOneAddXPow β).1 γ hc
        have hle' : ∀ a, γ a ≤ β a := fun a => (Finsupp.le_def.mp hle) a
        have hlt : ∑ a, γ a < ∑ a, β a := by
          have : ∃ a, γ a ≠ β a := by
            by_contra hh
            simp only [not_exists, not_not] at hh
            exact hne (Finsupp.ext fun a => (hh a).symm)
          obtain ⟨a, ha⟩ := this
          exact Finset.sum_lt_sum (fun a _ => hle' a)
            ⟨a, Finset.mem_univ _, lt_of_le_of_ne (hle' a) ha⟩
        refine sum_mem_nonunits z hz _ _ fun α hα => ?_
        rw [mul_comm]
        refine mul_mem_nonunits z (z.mul_mem (hasCoeffsIn_pairMonomial z F G (fun i => (hR.1 i).1)
          (fun i => (hR.1 i).2.1) α d) (hasCoeffsIn_prodOneAddXPow z β γ)) ⟨hqz _, fun hu => ?_⟩
        have hmem : appendExponents α β ∈ U := Finset.mem_filter.mpr
          ⟨(mem_box_add_iff _).mpr (by rw [leftExponents_appendExponents, rightExponents_appendExponents]; exact ⟨hα, hβbox⟩), hu⟩
        have := hmax _ hmem
        simp only [rightExponents_appendExponents] at this
        exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
    refine ⟨Finsupp.mapDomain e d + Finsupp.mapDomain e' γ, ?_⟩
    rw [coeff_homogeneousForm_append he he' hdis F G q hsupp d γ, ← Finset.add_sum_erase _ _ hγbox]
    have hγterm : (∑ α ∈ box ρ D, q.coeff (appendExponents α γ) *
        (coeff d (pairMonomial D F G α) * coeff γ (prodOneAddXPow (K := K) γ))) =
        ∑ α ∈ box ρ D, q.coeff (appendExponents α γ) * coeff d (pairMonomial D F G α) := by
      rw [(supportLe_prodOneAddXPow γ).2]
      simp only [mul_one]
    rw [hγterm]
    have hRn := sum_mem_nonunits z hz _ _ hsm
    rcases isUnitIn_or_mem_nonunits z (z.add_mem hd.1 hRn.1) with h | h
    · exact h
    · exfalso
      have hneg := mul_mem_nonunits z (z.neg_mem z.one_mem) hRn
      have h2 := add_mem_nonunits z hz h hneg
      rw [neg_one_mul, add_neg_cancel_right] at h2
      exact h2.2 hd

end Desingularization.SemistableReduction.BallFamilies

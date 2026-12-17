import Desingularization.SemistableReduction.StableCharts.FormalFlowOfSimpleRoot
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.CompositionLaw

theorem existsTranslationDatumOfCoordinateTranslation_of_isAlgClosed (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [IsAlgClosed Ω] : ExistsTranslationDatumOfCoordinateTranslation k Ω := by
  intro _ hk K Ax
  obtain ⟨θ, G, hmon, hroot, hunit, hR⟩ := exists_monic_root_localRing_eq_centerSubalgebra Ax.σ hk
  have hθR : θ ∈ Ax.σ.R := by
    rw [hR]
    exact LawPowerSeries.le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  let ttK : Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)) → K :=
    fun i => ⟨coordinatesRenumbered (chartCoordinates Ax.σ) i, mem_of_mem_localRing Ax.σ (chartCoordinates_mem_localRing Ax.σ _)⟩
  let θK : K := ⟨θ, mem_of_mem_localRing Ax.σ hθR⟩
  let νK : Ax.σ.CoordinateIndex → K := fun i => ⟨Ax.σ.logParametersOrOne i, mem_of_mem_localRing Ax.σ (logParametersOrOne_mem_localRing Ax.σ i)⟩
  let idx : Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)) → Ax.σ.CoordinateIndex :=
    fun i => Equiv.sumAssoc _ _ _ ((Fintype.equivFin _).symm i)
  have hcoord : ∀ i, Ax.τ (ttK i) = PowerSeries.C (ttK i) +
      (if idx i = Ax.l then PowerSeries.C (νK (idx i)) * PowerSeries.X else 0) := by
    intro i
    exact Ax.apply_coord (idx i) (ttK i) (νK (idx i))
      (by simp only [ttK, coordinatesRenumbered, Function.comp_apply]; exact chartCoordinates_eq_coordinates Ax.σ _) rfl
  let c : K := Sum.elim (fun _ => (1 : K)) (fun _ => (0 : K)) Ax.l
  have hc1 : ‖(c : Ω)‖ ≤ 1 := by
    rcases hl : Ax.l with a | b <;> simp [c, hl]
  have hcfix : Ax.τ c = PowerSeries.C c := by
    rcases hl : Ax.l with a | b <;> simp [c, hl]
  have hνl : Ax.τ (νK Ax.l) =
      PowerSeries.C (νK Ax.l) + PowerSeries.C (c * νK Ax.l) * PowerSeries.X := by
    rcases hl : Ax.l with a | b
    · have := Ax.apply_coord (Sum.inl a) (νK (Sum.inl a)) (νK (Sum.inl a)) rfl rfl
      rw [hl, if_pos rfl] at this
      rw [this]
      simp [c, hl]
    · have h1 : νK (Sum.inr b) = 1 := Subtype.ext rfl
      rw [h1]
      simp [c, hl]
  have hτt : ∀ i, Ax.τ (ttK i) ∈ powerSeriesCoeffsIn Ax.σ.R := by
    intro i
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h]
      intro e
      rw [coeff_C_add_C_mul_X]
      split_ifs
      · exact chartCoordinates_mem_localRing Ax.σ _
      · exact logParametersOrOne_mem_localRing Ax.σ _
      · exact zero_mem _
    · rw [hcoord, if_neg h, add_zero]
      intro e
      rw [PowerSeries.coeff_C]
      split_ifs
      · exact chartCoordinates_mem_localRing Ax.σ _
      · exact zero_mem _
  have hpoly : ∀ i, ∃ d, ∀ e, d < e → powerSeriesCoeff Ax.τ e (ttK i) = 0 := by
    intro i
    refine ⟨1, fun e he => ?_⟩
    simp only [powerSeriesCoeff]
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h, coeff_C_add_C_mul_X, if_neg (by omega), if_neg (by omega)]
      rfl
    · rw [hcoord, if_neg h, add_zero, PowerSeries.coeff_C, if_neg (by omega)]
      rfl
  have hlaw : ∀ i, CompositionLawAt Ax.τ c (ttK i) := by
    intro i
    by_cases h : idx i = Ax.l
    · refine compositionLawAt_of_apply_eq_C_add_C_mul_X Ax.τ c (ttK i) (νK (idx i)) (by rw [hcoord, if_pos h]) ?_
      rw [h]
      exact hνl
    · exact compositionLawAt_of_eq_C Ax.τ c (by rw [hcoord, if_neg h, add_zero])
  have hroot' : ((polynomialRenameFin G).map (MvPolynomial.aeval fun i => ((ttK i : K) : Ω)).toRingHom).eval
      ((θK : K) : Ω) = 0 := by
    show ((polynomialRenameFin G).map (MvPolynomial.aeval (coordinatesRenumbered (chartCoordinates Ax.σ))).toRingHom).eval θ = 0
    rw [map_polynomialRenameFin_aeval]
    exact hroot
  have hunit' : ‖(Polynomial.derivative ((polynomialRenameFin G).map
      (MvPolynomial.aeval fun i => ((ttK i : K) : Ω)).toRingHom)).eval ((θK : K) : Ω)‖ = 1 := by
    show ‖(Polynomial.derivative ((polynomialRenameFin G).map
      (MvPolynomial.aeval (coordinatesRenumbered (chartCoordinates Ax.σ))).toRingHom)).eval θ‖ = 1
    rw [map_polynomialRenameFin_aeval]
    exact hunit
  have hSg : Ax.σ.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k
      (insert ((θK : K) : Ω) (Set.range fun i => ((ttK i : K) : Ω)))) := by
    show Ax.σ.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert θ (Set.range (coordinatesRenumbered (chartCoordinates Ax.σ)))))
    rw [range_coordinatesRenumbered]
    exact hR
  let capN : ℝ≥0 := ⟨Ax.cap, Ax.cap_pos.le⟩
  have hc0 : 0 < capN := NNReal.coe_pos.1 Ax.cap_pos
  have hc1' : capN < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    exact Ax.cap_lt
  obtain ⟨A, hcap, hτ⟩ := exists_formalFlow_of_simpleRoot Ax.τ Ax.id0 capN hc0 hc1' Ax.σ.R Ax.σ.aff ttK θK (polynomialRenameFin G)
    (hmon.map _) hroot' hunit' hSg hτt hpoly c hc1 hcfix hlaw
  exact ⟨A, by rw [hcap]; rfl, hτ⟩

end Desingularization.SemistableReduction.FormalFlows

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlowOfStandardEtaleForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShifts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StandardEtaleLaw

theorem existsFramedShiftOfCoordinateShift_of_isAlgClosed (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [IsAlgClosed Ω] : ExistsFramedShiftOfCoordinateShift k Ω := by
  intro _ hk K Ax
  obtain ⟨θ, G, hmon, hroot, hunit, hR⟩ := exists_standard_etale_form Ax.σ hk
  have hθR : θ ∈ Ax.σ.R := by rw [hR]; exact LawPowerSeriesCoefficients.le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  let eqv := Fintype.equivFin ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)
  let ttK : Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)) → K :=
    fun i => ⟨coordsFin (allCoords Ax.σ) i, mem_field_of_mem_ring Ax.σ (allCoords_mem_ring Ax.σ _)⟩
  let θK : K := ⟨θ, mem_field_of_mem_ring Ax.σ hθR⟩
  let x0K : K := ⟨Ax.σ.x0, mem_field_of_mem_ring Ax.σ Ax.σ.x0_mem.1⟩
  have htR : ∀ i, Ax.σ.coord i ∈ Ax.σ.R := by
    rintro (a | b | c)
    exacts [(Ax.σ.x_mem a).1, (Ax.σ.y_mem b).1, Ax.σ.W_mem c]
  have hνR0 : ∀ i, (if Ax.hm then Ax.σ.coord i else Ax.σ.axisScale i) ∈ Ax.σ.R := fun i => by
    split_ifs
    · exact htR i
    · exact axisScale_mem_ring Ax.σ i
  let νK : Ax.σ.Index → K := fun i => ⟨if Ax.hm then Ax.σ.coord i else Ax.σ.axisScale i, mem_field_of_mem_ring Ax.σ (hνR0 i)⟩
  let idx : Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)) → Ax.σ.Index :=
    fun i => Equiv.sumAssoc _ _ _ (eqv.symm i)
  have hcoord : ∀ i, Ax.τ (ttK i) = PowerSeries.C (ttK i) +
      (if idx i = Ax.l then PowerSeries.C (νK (idx i)) * PowerSeries.X else 0) := by
    intro i
    exact Ax.taylor_coord (idx i) (ttK i) (νK (idx i)) (by simp only [ttK, coordsFin, Function.comp_apply]; exact allCoords_eq Ax.σ _) rfl
  let c : K := if Ax.hm then 1 else Sum.elim (fun _ => (1 : K)) (fun _ => (0 : K)) Ax.l
  have hc1 : ‖(c : Ω)‖ ≤ 1 := by
    by_cases hm : Ax.hm
    · simp [c, hm]
    · rcases hl : Ax.l with a | b <;> simp [c, hm, hl]
  have hcfix : Ax.τ c = PowerSeries.C c := by
    by_cases hm : Ax.hm
    · simp [c, hm]
    · rcases hl : Ax.l with a | b <;> simp [c, hm, hl]
  have hνl : Ax.τ (νK Ax.l) = PowerSeries.C (νK Ax.l) + PowerSeries.C (c * νK Ax.l) * PowerSeries.X := by
    by_cases hm : Ax.hm
    · have := Ax.taylor_coord Ax.l (νK Ax.l) (νK Ax.l) (by simp [νK, hm]) rfl
      rw [if_pos rfl] at this
      rw [this]; simp [c, hm]
    · rcases hl : Ax.l with a | b
      · have := Ax.taylor_coord (Sum.inl a) (νK (Sum.inl a)) (νK (Sum.inl a))
          (by simp [νK, hm, Desingularization.SemistableReduction.LevelSubrings.FramedRing.coord, Desingularization.SemistableReduction.LevelSubrings.FramedRing.axisScale]) rfl
        rw [hl, if_pos rfl] at this
        rw [this]; simp [c, hm, hl]
      · have h1 : νK (Sum.inr b) = 1 := Subtype.ext (by simp [νK, hm, Desingularization.SemistableReduction.LevelSubrings.FramedRing.axisScale])
        rw [h1]; simp [c, hm, hl]
  have hτt : ∀ i, Ax.τ (ttK i) ∈ coeffsInSubalgebra Ax.σ.R := by
    intro i
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h]
      intro e; rw [coeff_C_add_C_mul_X]
      split_ifs
      · exact allCoords_mem_ring Ax.σ _
      · exact hνR0 _
      · exact zero_mem _
    · rw [hcoord, if_neg h, add_zero]
      intro e; rw [PowerSeries.coeff_C]
      split_ifs
      · exact allCoords_mem_ring Ax.σ _
      · exact zero_mem _
  have hpoly : ∀ i, ∃ d, ∀ e, d < e → seriesCoeff Ax.τ e (ttK i) = 0 := by
    intro i
    refine ⟨1, fun e he => ?_⟩
    simp only [seriesCoeff]
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h, coeff_C_add_C_mul_X, if_neg (by omega), if_neg (by omega)]; rfl
    · rw [hcoord, if_neg h, add_zero, PowerSeries.coeff_C, if_neg (by omega)]; rfl
  have hlaw : ∀ i, SatisfiesLawAt Ax.τ c (ttK i) := by
    intro i
    by_cases h : idx i = Ax.l
    · refine satisfiesLawAt_of_eq_linear Ax.τ c (ttK i) (νK (idx i)) (by rw [hcoord, if_pos h]) ?_
      rw [h]; exact hνl
    · exact satisfiesLawAt_of_eq_C Ax.τ c (by rw [hcoord, if_neg h, add_zero])
  let bd : Fin Ax.σ.r → Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)) := fun i => eqv (Sum.inl (Sum.inl i))
  have hbd : Function.Injective bd := fun i j h => Sum.inl_injective (Sum.inl_injective (eqv.injective h))
  have httbd : ∀ i, ((ttK (bd i) : K) : Ω) = Ax.σ.x i := fun i => by
    show coordsFin (allCoords Ax.σ) (eqv (Sum.inl (Sum.inl i))) = Ax.σ.x i
    simp [coordsFin, allCoords, eqv]
  have hidxbd : ∀ i, idx (bd i) = Sum.inl i := fun i => by simp [idx, bd, eqv]
  have hx_ne : ∀ i, Ax.σ.x i ≠ 0 := by
    intro i h0
    have := Ax.σ.prod_eq
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero] at this
    exact Ax.σ.pi_ne ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 this.symm)
  have hbd_lt : ∀ i, ‖((ttK (bd i) : K) : Ω)‖ < 1 := fun i => by rw [httbd]; exact normValuation_lt_one_iff.1 (Ax.σ.x_mem i).2
  have hϖ : ‖algebraMap k Ω Ax.σ.π‖ < 1 := normValuation_lt_one_iff.1 Ax.σ.pi_lt
  have hprod : x0K * ∏ i, ttK (bd i) = algebraMap k K Ax.σ.π := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul, IntermediateField.coe_prod]
    simp only [httbd]
    exact Ax.σ.prod_eq
  have hx0lt : ‖((x0K : K) : Ω)‖ < 1 := normValuation_lt_one_iff.1 Ax.σ.x0_mem.2
  let G' := G.map (MvPolynomial.rename (Option.map eqv)).toRingHom
  have hcompG : (fun o : Option (Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s))) =>
      o.elim ((x0K : K) : Ω) fun i => ((ttK i : K) : Ω)) ∘ Option.map eqv = fun o => o.elim Ax.σ.x0 (allCoords Ax.σ) := by
    funext o; cases o <;> simp [ttK, coordsFin, x0K, eqv]
  have hmapG : ∀ P : Polynomial (MvPolynomial (Option ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))),
      (P.map (MvPolynomial.rename (Option.map eqv)).toRingHom).map
        (MvPolynomial.aeval fun o : Option (Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s))) =>
          o.elim ((x0K : K) : Ω) fun i => ((ttK i : K) : Ω)).toRingHom =
        P.map (MvPolynomial.aeval fun o => o.elim Ax.σ.x0 (allCoords Ax.σ)).toRingHom := by
    intro P; rw [Polynomial.map_map]; congr 1
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
    rw [hcompG]
  have hroot' : (G'.map (MvPolynomial.aeval fun o : Option (Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s))) =>
      o.elim ((x0K : K) : Ω) fun i => ((ttK i : K) : Ω)).toRingHom).eval ((θK : K) : Ω) = 0 := by
    rw [hmapG]; exact hroot
  have hunit' : ‖(Polynomial.derivative (G'.map (MvPolynomial.aeval fun o : Option (Fin (Fintype.card ((Fin Ax.σ.r ⊕ Fin Ax.σ.c) ⊕ Fin Ax.σ.s))) =>
      o.elim ((x0K : K) : Ω) fun i => ((ttK i : K) : Ω)).toRingHom)).eval ((θK : K) : Ω)‖ = 1 := by
    rw [hmapG]; exact hunit
  have hSg : Ax.σ.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))
      (insert ((θK : K) : Ω) (insert ((x0K : K) : Ω) (Set.range fun i => ((ttK i : K) : Ω))))) := by
    show Ax.σ.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert θ (insert Ax.σ.x0 (Set.range (coordsFin (allCoords Ax.σ))))))
    rw [range_coordsFin]; exact hR
  have hτx0 : Ax.τ x0K ∈ coeffsInSubalgebra Ax.σ.R := by
    have h0 : PowerSeries.coeff 0 (Ax.τ x0K) = x0K := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Ax.id0]
    by_cases hl : Ax.l.isLeft
    · have h := Ax.tay0 x0K rfl
      rw [if_pos hl, mul_add, mul_one] at h
      have hs : ∀ e, PowerSeries.coeff (e + 1) (Ax.τ x0K) = - PowerSeries.coeff e (Ax.τ x0K) := fun e => by
        have := congrArg (PowerSeries.coeff (e + 1)) h
        rw [map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero e)] at this
        linear_combination this
      have hc : ∀ e, PowerSeries.coeff e (Ax.τ x0K) = (-1) ^ e * x0K := fun e => by
        induction e with
        | zero => rw [h0, pow_zero, one_mul]
        | succ e ih => rw [hs, ih, pow_succ]; ring
      intro e
      rw [hc, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_neg, IntermediateField.coe_one]
      exact mul_mem (pow_mem (neg_mem (one_mem _)) _) Ax.σ.x0_mem.1
    · have h := Ax.tay0 x0K rfl
      rw [if_neg hl, add_zero, mul_one] at h
      intro e
      rw [h, PowerSeries.coeff_C]
      split_ifs
      · exact Ax.σ.x0_mem.1
      · exact zero_mem _
  have hax0 : ∀ i e, seriesCoeff Ax.τ e (ttK (bd i)) / ((ttK (bd i) : K) : Ω) ∈ Ax.σ.R := by
    intro i e
    have hc := hcoord (bd i)
    rw [hidxbd] at hc
    have hν : ((νK (Sum.inl i) : K) : Ω) = Ax.σ.x i := by
      show (if Ax.hm then Ax.σ.coord (Sum.inl i) else Ax.σ.axisScale (Sum.inl i)) = Ax.σ.x i
      split_ifs <;> rfl
    simp only [seriesCoeff]
    rw [hc, httbd]
    by_cases h : (Sum.inl i : Ax.σ.Index) = Ax.l
    · rw [if_pos h, coeff_C_add_C_mul_X]
      split_ifs
      · rw [httbd, div_self (hx_ne i)]; exact one_mem _
      · rw [hν, div_self (hx_ne i)]; exact one_mem _
      · rw [IntermediateField.coe_zero, zero_div]; exact zero_mem _
    · rw [if_neg h, add_zero, PowerSeries.coeff_C]
      split_ifs
      · rw [httbd, div_self (hx_ne i)]; exact one_mem _
      · rw [IntermediateField.coe_zero, zero_div]; exact zero_mem _
  have hlaw0 : SatisfiesLawAt Ax.τ c x0K :=
    satisfiesLawAt_of_mul_prod_eq_algebraMap Ax.τ c Finset.univ (fun i => ttK (bd i))
      (fun i _ h0 => hx_ne i (by rw [← httbd, h0]; rfl)) (fun i _ => hlaw (bd i)) Ax.σ.π hprod
  let capN : ℝ≥0 := ⟨Ax.cap, Ax.cap_pos.le⟩
  have hc0 : 0 < capN := NNReal.coe_pos.1 Ax.cap_pos
  have hc1' : capN < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact Ax.cap_lt
  obtain ⟨A, hcap, hτ, hSgA, hx0A, hϖA, e, he⟩ := exists_formalFlow_of_standard_etale_form Ax.τ Ax.id0 capN hc0 hc1' Ax.σ.R Ax.σ.aff ttK x0K θK
    Ax.σ.r bd hbd hbd_lt Ax.σ.π Ax.σ.pi_ne hϖ hprod hx0lt G' (hmon.map _) hroot' hunit' hSg hτt hτx0 hpoly hax0
    c hc1 hcfix hlaw hlaw0
  refine ⟨A, by rw [hcap]; rfl, hτ, by rw [hSgA], by rw [hx0A], hϖA, e, fun i => ?_⟩
  rw [he, httbd]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

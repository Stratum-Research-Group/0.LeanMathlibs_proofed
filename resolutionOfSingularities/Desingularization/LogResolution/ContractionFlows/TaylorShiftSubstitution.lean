import Desingularization.LogResolution.ContractionFlows.UnivariateTaylorShift
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem taylorShiftSubConst_subst {S₀ : P} (h : ‖S₀‖ < 1) {e g : PowerSeries P} (he : CoeffNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0) (hg : CoeffNormLeOne g) :
    taylorShiftSubConst S₀ (PowerSeries.subst e g) = PowerSeries.subst (taylorShiftSubConst S₀ e) (taylorShiftSubConst (evalViaTaylorShift S₀ e) g) ∧
      evalViaTaylorShift S₀ (PowerSeries.subst e g) = evalViaTaylorShift (evalViaTaylorShift S₀ e) g := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  set G : Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P := fun _ => substVar 0 e with hG
  have hGi : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0 := fun _ =>
    ⟨coeffNormLeOne_substVar 0 he, by rw [hG, constantCoeff_substVar, he0]⟩
  have hE : substVar 0 (PowerSeries.subst e g) = subst G (substVar 0 g) := by
    rw [substVar_powerSeriesSubst 0 he0, subst_substVar 0 (fun m => (hGi m).2)]
  have hsi : CoeffNormLeOne (PowerSeries.subst e g) :=
    coeffNormLeOne_of_coeffNormLeOne_substVar 0 (hE ▸ coeffNormLeOne_subst hGi (coeffNormLeOne_substVar 0 hg))
  obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx 0 rfl hsi
  obtain ⟨e1, e2⟩ := substVar_taylorShiftSubConst hx 0 rfl he
  obtain ⟨-, hr0, -, hv⟩ := coeffNormLeOne_taylorShiftSubConst h he
  obtain ⟨g1, g2⟩ := substVar_taylorShiftSubConst (inOpenUnitPolydisc_const (j := 1) (hv he0)) 0 rfl hg
  obtain ⟨s1, s2⟩ := mvTaylorShiftSubConst_subst hx hGi (coeffNormLeOne_substVar 0 hg)
  constructor
  · apply substVar_injective (0 : Fin 1)
    have hb := subst_substVar (0 : Fin 1) (b := fun _ : Fin 1 => (substVar 0 (taylorShiftSubConst S₀ e) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P))
      (fun _ => by rw [constantCoeff_substVar, hr0]) (taylorShiftSubConst (evalViaTaylorShift S₀ e) g)
    rw [k1, hE, s1, substVar_powerSeriesSubst 0 hr0, ← hb, g1, e1, e2]
  · rw [k2, hE, s2, g2, e2]

lemma eq_C_constantCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) : F = C (constantCoeff F) := by
  ext I
  have : I = 0 := Finsupp.ext fun a => a.elim0
  subst this
  simp

theorem taylorShiftSubConst_mvSubst {S₀ : P} (h : ‖S₀‖ < 1) {u : Fin j → PowerSeries P}
    (hu : ∀ m, CoeffNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) :
    taylorShiftSubConst S₀ (subst u F) = subst (fun m => taylorShiftSubConst S₀ (u m)) (mvTaylorShiftSubConst (fun m => evalViaTaylorShift S₀ (u m)) F) ∧
      evalViaTaylorShift S₀ (subst u F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => evalViaTaylorShift S₀ (u m)) F := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [eq_C_constantCoeff F]
    set c := constantCoeff F
    have h1 : subst u (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = PowerSeries.C c := subst_C c
    have hv : evalViaTaylorShift S₀ (PowerSeries.C c) = c := by
      rw [evalViaTaylorShift, taylorShift_C]; simp
    have hrc : mvTaylorShiftSubConst (fun m => evalViaTaylorShift S₀ (u m)) (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = 0 := by
      rw [mvTaylorShiftSubConst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_self]
    have h0 : (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = C 0 := (map_zero _).symm
    rw [h1, hrc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hv, h0, subst_C]
    refine ⟨?_, rfl⟩
    rw [taylorShiftSubConst, taylorShift_C, hv, sub_self, map_zero]
  · set i : Fin j := ⟨0, hj⟩
    have hx := inOpenUnitPolydisc_const (j := j) h
    set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => substVar i (u m) with hG
    have hGi : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0 := fun m =>
      ⟨coeffNormLeOne_substVar i (hu m).1, by rw [hG, constantCoeff_substVar, (hu m).2]⟩
    have hE : substVar i (subst u F) = subst G F := substVar_subst i (fun m => (hu m).2) F
    have hsi : CoeffNormLeOne (subst u F) := coeffNormLeOne_of_coeffNormLeOne_substVar i (hE ▸ coeffNormLeOne_subst hGi hF)
    obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx i rfl hsi
    obtain ⟨s1, s2⟩ := mvTaylorShiftSubConst_subst hx hGi hF
    have hum : ∀ m, substVar i (taylorShiftSubConst S₀ (u m)) = mvTaylorShiftSubConst (fun _ => S₀) (G m) ∧
        evalViaTaylorShift S₀ (u m) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => S₀) (G m) := fun m => substVar_taylorShiftSubConst hx i rfl (hu m).1
    have hr0 : ∀ m, PowerSeries.constantCoeff (taylorShiftSubConst S₀ (u m)) = 0 :=
      fun m => (coeffNormLeOne_taylorShiftSubConst h (hu m).1).2.1
    constructor
    · apply substVar_injective i
      rw [k1, hE, s1, substVar_subst i hr0]
      congr 1
      · funext m
        exact (hum m).1.symm
      · congr 1
        funext m
        exact (hum m).2.symm
    · rw [k2, hE, s2]
      congr 1
      funext m
      exact (hum m).2.symm

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

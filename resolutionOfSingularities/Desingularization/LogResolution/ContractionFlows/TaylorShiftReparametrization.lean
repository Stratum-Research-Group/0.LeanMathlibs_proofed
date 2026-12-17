import Desingularization.LogResolution.ContractionFlows.UniversalLeaf
import Desingularization.LogResolution.ContractionFlows.MapAlongIsometry
import Desingularization.LogResolution.ContractionFlows.JacobianOfSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma taylorShiftSubConst_C_add_C_mul_X {S : P} (h : ‖S‖ < 1) {b c : P} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    taylorShiftSubConst S (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) = PowerSeries.C c * PowerSeries.X := by
  have hX := taylorShiftSubConst_X (P := P) h
  have hXI : CoeffNormLeOne (PowerSeries.X : PowerSeries P) := PowerVariableSubstitution.coeffNormLeOne_X ()
  have hCb : CoeffNormLeOne (PowerSeries.C b : PowerSeries P) := PowerVariableSubstitution.coeffNormLeOne_C hb
  have hCc : CoeffNormLeOne (PowerSeries.C c : PowerSeries P) := PowerVariableSubstitution.coeffNormLeOne_C hc
  obtain ⟨-, e2, -, -, -⟩ := taylorShift_mul_add_sub_pow_C h hCb (PowerVariableSubstitution.coeffNormLeOne_mul hCc hXI) 0 0
  obtain ⟨e1, -, -, -, -⟩ := taylorShift_mul_add_sub_pow_C h hCc hXI 0 0
  have hrX : taylorShift S PowerSeries.X = PowerSeries.X + PowerSeries.C S := by
    have := hX.1
    rw [taylorShiftSubConst, hX.2] at this
    exact sub_eq_iff_eq_add.1 this
  have hR : taylorShift S (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C (b + c * S) + PowerSeries.C c * PowerSeries.X := by
    rw [e2, e1, taylorShift_C, taylorShift_C, hrX, map_add, map_mul]
    ring
  rw [taylorShiftSubConst, evalViaTaylorShift, hR]
  simp

lemma mvTaylorShiftSubConst_C_mul {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : CoeffNormLeOne G) {ν : P} (hν : ‖ν‖ ≤ 1) :
    mvTaylorShiftSubConst x (C ν * G) = C ν * mvTaylorShiftSubConst x G := by
  have hConstCoeffsNormLeOne : CoeffNormLeOne (C ν : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := PowerVariableSubstitution.coeffNormLeOne_C hν
  have hCG : CoeffNormLeOne (C ν * G) := PowerVariableSubstitution.coeffNormLeOne_mul hConstCoeffsNormLeOne hG
  obtain ⟨e1, -, -, -, e5⟩ := comp_translateSubst_mul_add_sub_pow_C hx hConstCoeffsNormLeOne hG ν 0
  simp only [mvTaylorShiftSubConst]
  rw [← constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne hCG), ← constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne hG), e1, e5, map_mul,
    constantCoeff_C, map_mul, mul_sub]

theorem exists_reparam_taylorShiftSubConst_of_symmetry {F B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {i : Fin j} {μ ν : P}
    (hF : ∀ m, CoeffNormLeOne (F m) ∧ constantCoeff (F m) = 0) (hB : ∀ m, CoeffNormLeOne (B m)) (hμ : μ ≠ 0) (hν : ‖ν‖ = 1)
    {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (B m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (B m)) + if m = i then PowerSeries.C μ * PowerSeries.X else 0)
    (hFU : ∀ m, (subst u (F m) : PowerSeries P) = PowerSeries.subst A (U m))
    (hG : IsUniversalLeaf F U u A) {g : P ≃+* P} (hg : IsIsometric g) {τ1 τr : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ1) (hτr : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τr)
    (c2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ1 (F m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (F l)) (τr m))
    (c3 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τr (B m) = C ν * map (g : P →+* P) (B m))
    (hjac : ∀ y : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian B) ≠ 0)
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1)
    (hx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (evalViaTaylorShift T₀' (u l))) (τ1 m) = evalViaTaylorShift T₀ (u m)) :
    ∃ θ : PowerSeries P, CoeffNormLeOne θ ∧ PowerSeries.constantCoeff θ = 0 ∧
      ∀ m, PowerSeries.subst θ (taylorShiftSubConst T₀ (u m)) =
        subst (fun l => PowerSeries.map (g : P →+* P) (taylorShiftSubConst T₀' (u l))) (mvTaylorShiftSubConst (fun l => g (evalViaTaylorShift T₀' (u l))) (τ1 m)) := by
  set gh : P →+* P := (g : P →+* P) with hghdef
  have hgh : IsIsometric gh := hg
  obtain ⟨hu, hAI, hA0, hGood⟩ := hG
  have hUCoeffsNormLeOne : ∀ m, CoeffNormLeOne (U m) := fun m => (hU m).1
  have hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0 := fun m => (hU m).2
  have hτ1I : ∀ m, CoeffNormLeOne (τ1 m) := fun m => (hτ1.1 m).1
  have hτrI : ∀ m, CoeffNormLeOne (τr m) := fun m => (hτr.1 m).1
  set x : Fin j → P := fun l => evalViaTaylorShift T₀ (u l) with hxdef
  set x' : Fin j → P := fun l => evalViaTaylorShift T₀' (u l) with hx'def
  have ht₀ : ‖evalViaTaylorShift T₀ A‖ < 1 := (coeffNormLeOne_taylorShiftSubConst h0 hAI).2.2.2 hA0
  have ht₀' : ‖evalViaTaylorShift T₀' A‖ < 1 := (coeffNormLeOne_taylorShiftSubConst h0' hAI).2.2.2 hA0
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun l => (coeffNormLeOne_taylorShiftSubConst h0 (hu l).1).2.2.2 (hu l).2
  have hx'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' := fun l => (coeffNormLeOne_taylorShiftSubConst h0' (hu l).1).2.2.2 (hu l).2
  set gx' : Fin j → P := fun l => gh (x' l) with hgx'def
  have hgx'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc gx' := fun l => by simp only [gx']; rw [hgh]; exact hx'D l
  set y : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (F l) with hydef
  set y' : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x' (F l) with hy'def
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun l => (coeffNormLeOne_mvTaylorShiftSubConst hxD (hF l).1).2.2.2 (hF l).2
  have hy'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y' := fun l => (coeffNormLeOne_mvTaylorShiftSubConst hx'D (hF l).1).2.2.2 (hF l).2
  set gy' : Fin j → P := fun l => gh (y' l) with hgy'def
  have hgy'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc gy' := fun l => by simp only [gy']; rw [hgh]; exact hy'D l
  have hyU : (fun l => evalViaTaylorShift (evalViaTaylorShift T₀ A) (U l)) = y := funext fun l => by
    have := (taylorShiftSubConst_mvSubst h0 hu (hF l).1).2
    rw [hFU l, (taylorShiftSubConst_subst h0 hAI hA0 (hUCoeffsNormLeOne l)).2] at this
    exact this
  have hy'U : (fun l => evalViaTaylorShift (evalViaTaylorShift T₀' A) (U l)) = y' := funext fun l => by
    have := (taylorShiftSubConst_mvSubst h0' hu (hF l).1).2
    rw [hFU l, (taylorShiftSubConst_subst h0' hAI hA0 (hUCoeffsNormLeOne l)).2] at this
    exact this
  have hτ1x : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum gx' (τ1 l)) = x := funext hx
  have hFg : ∀ l, CoeffNormLeOne (map gh (F l)) ∧ constantCoeff (map gh (F l)) = 0 := fun l =>
    ⟨coeffNormLeOne_map hgh (hF l).1, constantCoeff_map_eq_zero gh (hF l).2⟩
  have hevFg : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum gx' (map gh (F l))) = gy' :=
    funext fun l => ((mvTaylorShiftSubConst_map hgh hx'D (hF l).1).2).symm
  have hrcFg : (fun l => mvTaylorShiftSubConst gx' (map gh (F l))) = fun l => map gh (mvTaylorShiftSubConst x' (F l)) :=
    funext fun l => ((mvTaylorShiftSubConst_map hgh hx'D (hF l).1).1).symm
  have hc2' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map gh (F l)) (τr m) = subst (fun l => map gh (F l)) (τr m) :=
    fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hFg l).2) _
  have hyr : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum gy' (τr l)) = y := funext fun m => by
    have e1 := (mvTaylorShiftSubConst_comp hgx'D hτ1 (hF m).1).2
    have e2 := (mvTaylorShiftSubConst_subst hgx'D hFg (hτrI m)).2
    rw [c2 m, hc2', e2, hevFg, hτ1x] at e1
    exact e1
  have hψr : ∀ l, CoeffNormLeOne (mvTaylorShiftSubConst gy' (τr l)) ∧ constantCoeff (mvTaylorShiftSubConst gy' (τr l)) = 0 := fun l =>
    ⟨(coeffNormLeOne_mvTaylorShiftSubConst hgy'D (hτrI l)).1, (coeffNormLeOne_mvTaylorShiftSubConst hgy'D (hτrI l)).2.1⟩
  have hc3' : ∀ m, subst (fun l => mvTaylorShiftSubConst gy' (τr l)) (mvTaylorShiftSubConst y (B m)) = C ν * map gh (mvTaylorShiftSubConst y' (B m)) := fun m => by
    have e1 := (mvTaylorShiftSubConst_comp hgy'D hτr (hB m)).1
    rw [hyr, c3 m, mvTaylorShiftSubConst_C_mul hgy'D (coeffNormLeOne_map hgh (hB m)) hν.le, ← (mvTaylorShiftSubConst_map hgh hy'D (hB m)).1] at e1
    exact e1.symm
  have hsUB : ∀ m, CoeffNormLeOne (subst U (B m) : PowerSeries P) := fun m => coeffNormLeOne_subst_of_constantCoeff_eq_zero hU0 hUCoeffsNormLeOne (hB m)
  have hμ1 : ‖μ‖ ≤ 1 := by
    have : ‖PowerSeries.coeff 1 (subst U (B i) : PowerSeries P)‖ ≤ 1 := hsUB i _
    rw [hline i, if_pos rfl] at this
    simpa using this
  have hlin : ∀ S : P, ‖S‖ < 1 → ∀ m, taylorShiftSubConst S (subst U (B m) : PowerSeries P) =
      PowerSeries.C (if m = i then μ else 0) * PowerSeries.X := fun S hS m => by
    have e : (subst U (B m) : PowerSeries P) = PowerSeries.C (constantCoeff (B m)) +
        PowerSeries.C (if m = i then μ else 0) * PowerSeries.X := by
      rw [hline m]; split_ifs <;> simp
    rw [e]
    refine taylorShiftSubConst_C_add_C_mul_X hS ?_ ?_
    · have := hB m 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
    · split_ifs <;> simp [hμ1]
  have hL0 : ∀ m, subst (fun l => taylorShiftSubConst (evalViaTaylorShift T₀ A) (U l)) (mvTaylorShiftSubConst y (B m)) =
      (C (if m = i then μ else 0) * X () : PowerSeries P) := fun m => by
    have := (taylorShiftSubConst_mvSubst ht₀ hU (hB m)).1
    rw [hlin _ ht₀ m, hyU] at this
    exact this.symm
  have hL1 : ∀ m, subst (fun l => taylorShiftSubConst (evalViaTaylorShift T₀' A) (U l)) (mvTaylorShiftSubConst y' (B m)) =
      (C (if m = i then μ else 0) * X () : PowerSeries P) := fun m => by
    have := (taylorShiftSubConst_mvSubst ht₀' hU (hB m)).1
    rw [hlin _ ht₀' m, hy'U] at this
    exact this.symm
  set c : P := ν * gh μ / μ with hcdef
  have hc1 : ‖c‖ = 1 := by
    rw [hcdef, norm_div, norm_mul, hgh, hν, one_mul, div_self (norm_ne_zero_iff.2 hμ)]
  have hru0 : ∀ l, CoeffNormLeOne (taylorShiftSubConst (evalViaTaylorShift T₀ A) (U l)) ∧ constantCoeff (taylorShiftSubConst (evalViaTaylorShift T₀ A) (U l)) = 0 := fun l =>
    ⟨(coeffNormLeOne_taylorShiftSubConst ht₀ (hUCoeffsNormLeOne l)).1, (coeffNormLeOne_taylorShiftSubConst ht₀ (hUCoeffsNormLeOne l)).2.1⟩
  have hru1 : ∀ l, CoeffNormLeOne (taylorShiftSubConst (evalViaTaylorShift T₀' A) (U l)) ∧ constantCoeff (taylorShiftSubConst (evalViaTaylorShift T₀' A) (U l)) = 0 := fun l =>
    ⟨(coeffNormLeOne_taylorShiftSubConst ht₀' (hUCoeffsNormLeOne l)).1, (coeffNormLeOne_taylorShiftSubConst ht₀' (hUCoeffsNormLeOne l)).2.1⟩
  set V : Fin j → PowerSeries P := fun l => PowerSeries.map gh (taylorShiftSubConst (evalViaTaylorShift T₀' A) (U l)) with hVdef
  have hV : ∀ l, CoeffNormLeOne (V l) ∧ constantCoeff (V l) = 0 := fun l =>
    ⟨coeffNormLeOne_map hgh (hru1 l).1, constantCoeff_map_eq_zero gh (hru1 l).2⟩
  set L : PowerSeries P := C c * X () with hLdef
  have hL : CoeffNormLeOne L ∧ constantCoeff L = 0 :=
    ⟨PowerVariableSubstitution.coeffNormLeOne_mul (PowerVariableSubstitution.coeffNormLeOne_C hc1.le) (PowerVariableSubstitution.coeffNormLeOne_X ()), by simp [hLdef]⟩
  have hkey : ∀ m, ν * gh (if m = i then μ else 0) = (if m = i then μ else 0) * c := fun m => by
    split_ifs
    · rw [hcdef]; field_simp
    · simp
  have hΓ : (fun l => subst V (mvTaylorShiftSubConst gy' (τr l))) = fun l => PowerSeries.subst L (taylorShiftSubConst (evalViaTaylorShift T₀ A) (U l)) := by
    refine eq_of_subst_eq_of_evalTsum_jacobian_ne_zero hB hyD (hjac y hyD) (fun l => constantCoeff_subst_eq_zero (fun s => (hV s).2) (hψr l).2)
      (fun l => constantCoeff_subst_eq_zero (fun _ => hL.2) (hru0 l).2) ?_
    intro m
    have e1 : subst V (map gh (mvTaylorShiftSubConst y' (B m))) =
        map gh (subst (fun l => taylorShiftSubConst (evalViaTaylorShift T₀' A) (U l)) (mvTaylorShiftSubConst y' (B m))) :=
      (map_subst (fun s => (hru1 s).2) gh _).symm
    have e2 : subst (fun l => PowerSeries.subst L (taylorShiftSubConst (evalViaTaylorShift T₀ A) (U l))) (mvTaylorShiftSubConst y (B m)) =
        subst (fun _ : Unit => L) (subst (fun l => taylorShiftSubConst (evalViaTaylorShift T₀ A) (U l)) (mvTaylorShiftSubConst y (B m))) :=
      (subst_subst (fun l => (hru0 l).2) (fun _ => hL.2) _).symm
    have hsL : HasSubst (fun _ : Unit => L) := hasSubst_of_constantCoeff_eq_zero (fun _ => hL.2)
    rw [← subst_subst (fun l => (hψr l).2) (fun s => (hV s).2), hc3' m, e2, hL0 m,
      subst_mul (hasSubst_of_constantCoeff_eq_zero fun s => (hV s).2), subst_C, e1, hL1 m, subst_mul hsL, subst_C, subst_X_of_constantCoeff_eq_zero (fun _ => hL.2),
      map_mul, map_C, map_X, hLdef, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hkey m]
  set w' : Fin j → PowerSeries P := fun l => PowerSeries.map gh (taylorShiftSubConst T₀' (u l)) with hw'def
  have hw' : ∀ l, CoeffNormLeOne (w' l) ∧ constantCoeff (w' l) = 0 := fun l =>
    ⟨coeffNormLeOne_map hgh (coeffNormLeOne_taylorShiftSubConst h0' (hu l).1).1, constantCoeff_map_eq_zero gh (coeffNormLeOne_taylorShiftSubConst h0' (hu l).1).2.1⟩
  have hψ : ∀ l, CoeffNormLeOne (mvTaylorShiftSubConst gx' (τ1 l)) ∧ constantCoeff (mvTaylorShiftSubConst gx' (τ1 l)) = 0 := fun l =>
    ⟨(coeffNormLeOne_mvTaylorShiftSubConst hgx'D (hτ1I l)).1, (coeffNormLeOne_mvTaylorShiftSubConst hgx'D (hτ1I l)).2.1⟩
  set a : Fin j → PowerSeries P := fun m => subst w' (mvTaylorShiftSubConst gx' (τ1 m)) with hadef
  have ha : ∀ m, CoeffNormLeOne (a m) ∧ constantCoeff (a m) = 0 := fun m =>
    ⟨coeffNormLeOne_subst_of_constantCoeff_eq_zero (fun s => (hw' s).2) (fun s => (hw' s).1) (hψ m).1, constantCoeff_subst_eq_zero (fun s => (hw' s).2) (hψ m).2⟩
  set Ag : PowerSeries P := PowerSeries.map gh (taylorShiftSubConst T₀' A) with hAgdef
  have hAg : CoeffNormLeOne Ag ∧ constantCoeff Ag = 0 :=
    ⟨coeffNormLeOne_map hgh (coeffNormLeOne_taylorShiftSubConst h0' hAI).1, constantCoeff_map_eq_zero gh (coeffNormLeOne_taylorShiftSubConst h0' hAI).2.1⟩
  set f : PowerSeries P := subst (fun _ : Unit => Ag) L with hfdef
  have hf : CoeffNormLeOne f ∧ constantCoeff f = 0 :=
    ⟨coeffNormLeOne_subst_of_constantCoeff_eq_zero (fun _ => hAg.2) (fun _ => hAg.1) hL.1, constantCoeff_subst_eq_zero (fun _ => hAg.2) hL.2⟩
  obtain ⟨-, -, -, -, -, hid', -⟩ := hGood T₀' h0'
  obtain ⟨-, -, -, -, -, -, huniv⟩ := hGood T₀ h0
  have hidg : ∀ l, subst w' (map gh (mvTaylorShiftSubConst x' (F l))) = subst (fun _ : Unit => Ag) (V l) := fun l => by
    have h1 := hid' l
    beta_reduce at h1
    have e : subst w' (map gh (mvTaylorShiftSubConst x' (F l))) = map gh (subst (fun s => taylorShiftSubConst T₀' (u s)) (mvTaylorShiftSubConst x' (F l))) :=
      (map_subst (fun s => (coeffNormLeOne_taylorShiftSubConst h0' (hu s).1).2.1) gh _).symm
    rw [e, h1]
    exact PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (coeffNormLeOne_taylorShiftSubConst h0' hAI).2.1) _
  have hkey2 : ∀ m, subst a (mvTaylorShiftSubConst x (F m)) = PowerSeries.subst f (taylorShiftSubConst (evalViaTaylorShift T₀ A) (U m)) := fun m => by
    have e1 := (mvTaylorShiftSubConst_comp hgx'D hτ1 (hF m).1).1
    rw [hτ1x, c2 m, hc2', (mvTaylorShiftSubConst_subst hgx'D hFg (hτrI m)).1, hrcFg, hevFg] at e1
    have e3 : subst a (mvTaylorShiftSubConst x (F m)) = subst w' (subst (fun l => mvTaylorShiftSubConst gx' (τ1 l)) (mvTaylorShiftSubConst x (F m))) :=
      (subst_subst (fun l => (hψ l).2) (fun s => (hw' s).2) _).symm
    have e4 : subst (fun s => subst (fun _ : Unit => Ag) (V s)) (mvTaylorShiftSubConst gy' (τr m)) =
        subst (fun _ : Unit => Ag) (subst V (mvTaylorShiftSubConst gy' (τr m))) :=
      (subst_subst (fun s => (hV s).2) (fun _ => hAg.2) _).symm
    rw [e3, ← e1, subst_subst (fun l => constantCoeff_map_eq_zero gh (coeffNormLeOne_mvTaylorShiftSubConst hx'D (hF l).1).2.1) (fun s => (hw' s).2)]
    simp_rw [hidg]
    rw [e4, congrFun hΓ m]
    exact subst_subst (fun _ => hL.2) (fun _ => hAg.2) _
  obtain ⟨θ, hθI, hθ0, -, hθu⟩ := huniv P (RingHom.id P) (fun _ => rfl) Unit a f ha hf.1 hf.2
    (fun m => by
      simp only [MvPowerSeries.map_id, PowerSeries.map_id, RingHom.id_apply, id]
      exact hkey2 m)
  refine ⟨θ, hθI, hθ0, fun m => ?_⟩
  have := hθu m
  simp only [PowerSeries.map_id, id] at this
  exact this.symm

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

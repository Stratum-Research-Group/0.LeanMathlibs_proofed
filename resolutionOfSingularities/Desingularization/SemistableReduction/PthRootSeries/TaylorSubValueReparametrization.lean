import Desingularization.SemistableReduction.PthRootSeries.UniversalLeafOnDisc
import Desingularization.SemistableReduction.PthRootSeries.MapByIsometricEmbedding
import Desingularization.SemistableReduction.PthRootSeries.JacobianOfTranslate
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma taylorSubValue_C_add_C_mul_X {S : P} (h : ‖S‖ < 1) {b c : P} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    taylorSubValue S (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) = PowerSeries.C c * PowerSeries.X := by
  have hX := taylorSubValue_X_and_valueAt_X (P := P) h
  have hXI : CoeffsNormLeOne (PowerSeries.X : PowerSeries P) := PowerVariableSubstitution.coeffsNormLeOne_X ()
  have hCb : CoeffsNormLeOne (PowerSeries.C b : PowerSeries P) := PowerVariableSubstitution.coeffsNormLeOne_C hb
  have hCc : CoeffsNormLeOne (PowerSeries.C c : PowerSeries P) := PowerVariableSubstitution.coeffsNormLeOne_C hc
  obtain ⟨-, e2, -, -, -⟩ := taylorExpansionAt_mul_add_sub_pow_C h hCb (PowerVariableSubstitution.coeffsNormLeOne_mul hCc hXI) 0 0
  obtain ⟨e1, -, -, -, -⟩ := taylorExpansionAt_mul_add_sub_pow_C h hCc hXI 0 0
  have hrX : taylorExpansionAt S PowerSeries.X = PowerSeries.X + PowerSeries.C S := by
    have := hX.1
    rw [taylorSubValue, hX.2] at this
    exact sub_eq_iff_eq_add.1 this
  have hR : taylorExpansionAt S (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C (b + c * S) + PowerSeries.C c * PowerSeries.X := by
    rw [e2, e1, taylorExpansionAt_C, taylorExpansionAt_C, hrX, map_add, map_mul]
    ring
  rw [taylorSubValue, valueAt, hR]
  simp

lemma mvTaylorSubValue_C_mul {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : CoeffsNormLeOne G) {ν : P} (hν : ‖ν‖ ≤ 1) :
    mvTaylorSubValue x (C ν * G) = C ν * mvTaylorSubValue x G := by
  have hConstCoeffsNormLeOne : CoeffsNormLeOne (C ν : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := PowerVariableSubstitution.coeffsNormLeOne_C hν
  have hCG : CoeffsNormLeOne (C ν * G) := PowerVariableSubstitution.coeffsNormLeOne_mul hConstCoeffsNormLeOne hG
  obtain ⟨e1, -, -, -, e5⟩ := comp_translate_map_ring_ops hx hConstCoeffsNormLeOne hG ν 0
  simp only [mvTaylorSubValue]
  rw [← constantCoeff_comp_translate hx (isBdd_of_coeffsNormLeOne hCG), ← constantCoeff_comp_translate hx (isBdd_of_coeffsNormLeOne hG), e1, e5, map_mul,
    constantCoeff_C, map_mul, mul_sub]

theorem exists_reparam_taylorSubValue_eq_map_of_ringEquiv {F B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {i : Fin j} {μ ν : P}
    (hF : ∀ m, CoeffsNormLeOne (F m) ∧ constantCoeff (F m) = 0) (hB : ∀ m, CoeffsNormLeOne (B m)) (hμ : μ ≠ 0) (hν : ‖ν‖ = 1)
    {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hU : ∀ m, CoeffsNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (B m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (B m)) + if m = i then PowerSeries.C μ * PowerSeries.X else 0)
    (hFU : ∀ m, (subst u (F m) : PowerSeries P) = PowerSeries.subst A (U m))
    (hG : IsUniversalLeafOnDisc F U u A) {g : P ≃+* P} (hg : IsIsometric g) {τ1 τr : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ1) (hτr : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τr)
    (c2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ1 (F m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (F l)) (τr m))
    (c3 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τr (B m) = C ν * map (g : P →+* P) (B m))
    (hjac : ∀ y : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian B) ≠ 0)
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1)
    (hx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (valueAt T₀' (u l))) (τ1 m) = valueAt T₀ (u m)) :
    ∃ θ : PowerSeries P, CoeffsNormLeOne θ ∧ PowerSeries.constantCoeff θ = 0 ∧
      ∀ m, PowerSeries.subst θ (taylorSubValue T₀ (u m)) =
        subst (fun l => PowerSeries.map (g : P →+* P) (taylorSubValue T₀' (u l))) (mvTaylorSubValue (fun l => g (valueAt T₀' (u l))) (τ1 m)) := by
  set gh : P →+* P := (g : P →+* P) with hghdef
  have hgh : IsIsometric gh := hg
  obtain ⟨hu, hAI, hA0, hGood⟩ := hG
  have hUCoeffsNormLeOne : ∀ m, CoeffsNormLeOne (U m) := fun m => (hU m).1
  have hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0 := fun m => (hU m).2
  have hτ1I : ∀ m, CoeffsNormLeOne (τ1 m) := fun m => (hτ1.1 m).1
  have hτrI : ∀ m, CoeffsNormLeOne (τr m) := fun m => (hτr.1 m).1
  set x : Fin j → P := fun l => valueAt T₀ (u l) with hxdef
  set x' : Fin j → P := fun l => valueAt T₀' (u l) with hx'def
  have ht₀ : ‖valueAt T₀ A‖ < 1 := (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 hAI).2.2.2 hA0
  have ht₀' : ‖valueAt T₀' A‖ < 1 := (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' hAI).2.2.2 hA0
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun l => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0 (hu l).1).2.2.2 (hu l).2
  have hx'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' := fun l => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' (hu l).1).2.2.2 (hu l).2
  set gx' : Fin j → P := fun l => gh (x' l) with hgx'def
  have hgx'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc gx' := fun l => by simp only [gx']; rw [hgh]; exact hx'D l
  set y : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (F l) with hydef
  set y' : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x' (F l) with hy'def
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun l => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hxD (hF l).1).2.2.2 (hF l).2
  have hy'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y' := fun l => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx'D (hF l).1).2.2.2 (hF l).2
  set gy' : Fin j → P := fun l => gh (y' l) with hgy'def
  have hgy'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc gy' := fun l => by simp only [gy']; rw [hgh]; exact hy'D l
  have hyU : (fun l => valueAt (valueAt T₀ A) (U l)) = y := funext fun l => by
    have := (taylorSubValue_mvSubst_and_valueAt_mvSubst h0 hu (hF l).1).2
    rw [hFU l, (taylorSubValue_powerSeriesSubst_and_valueAt h0 hAI hA0 (hUCoeffsNormLeOne l)).2] at this
    exact this
  have hy'U : (fun l => valueAt (valueAt T₀' A) (U l)) = y' := funext fun l => by
    have := (taylorSubValue_mvSubst_and_valueAt_mvSubst h0' hu (hF l).1).2
    rw [hFU l, (taylorSubValue_powerSeriesSubst_and_valueAt h0' hAI hA0 (hUCoeffsNormLeOne l)).2] at this
    exact this
  have hτ1x : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum gx' (τ1 l)) = x := funext hx
  have hFg : ∀ l, CoeffsNormLeOne (map gh (F l)) ∧ constantCoeff (map gh (F l)) = 0 := fun l =>
    ⟨coeffsNormLeOne_map hgh (hF l).1, constantCoeff_map_eq_zero gh (hF l).2⟩
  have hevFg : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum gx' (map gh (F l))) = gy' :=
    funext fun l => ((map_mvTaylorSubValue_and_evalAt hgh hx'D (hF l).1).2).symm
  have hrcFg : (fun l => mvTaylorSubValue gx' (map gh (F l))) = fun l => map gh (mvTaylorSubValue x' (F l)) :=
    funext fun l => ((map_mvTaylorSubValue_and_evalAt hgh hx'D (hF l).1).1).symm
  have hc2' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map gh (F l)) (τr m) = subst (fun l => map gh (F l)) (τr m) :=
    fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hFg l).2) _
  have hyr : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum gy' (τr l)) = y := funext fun m => by
    have e1 := (mvTaylorSubValue_comp_and_evalAt_comp hgx'D hτ1 (hF m).1).2
    have e2 := (mvTaylorSubValue_subst_and_evalAt_subst hgx'D hFg (hτrI m)).2
    rw [c2 m, hc2', e2, hevFg, hτ1x] at e1
    exact e1
  have hψr : ∀ l, CoeffsNormLeOne (mvTaylorSubValue gy' (τr l)) ∧ constantCoeff (mvTaylorSubValue gy' (τr l)) = 0 := fun l =>
    ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hgy'D (hτrI l)).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hgy'D (hτrI l)).2.1⟩
  have hc3' : ∀ m, subst (fun l => mvTaylorSubValue gy' (τr l)) (mvTaylorSubValue y (B m)) = C ν * map gh (mvTaylorSubValue y' (B m)) := fun m => by
    have e1 := (mvTaylorSubValue_comp_and_evalAt_comp hgy'D hτr (hB m)).1
    rw [hyr, c3 m, mvTaylorSubValue_C_mul hgy'D (coeffsNormLeOne_map hgh (hB m)) hν.le, ← (map_mvTaylorSubValue_and_evalAt hgh hy'D (hB m)).1] at e1
    exact e1.symm
  have hsUB : ∀ m, CoeffsNormLeOne (subst U (B m) : PowerSeries P) := fun m => coeffsNormLeOne_subst hU0 hUCoeffsNormLeOne (hB m)
  have hμ1 : ‖μ‖ ≤ 1 := by
    have : ‖PowerSeries.coeff 1 (subst U (B i) : PowerSeries P)‖ ≤ 1 := hsUB i _
    rw [hline i, if_pos rfl] at this
    simpa using this
  have hlin : ∀ S : P, ‖S‖ < 1 → ∀ m, taylorSubValue S (subst U (B m) : PowerSeries P) =
      PowerSeries.C (if m = i then μ else 0) * PowerSeries.X := fun S hS m => by
    have e : (subst U (B m) : PowerSeries P) = PowerSeries.C (constantCoeff (B m)) +
        PowerSeries.C (if m = i then μ else 0) * PowerSeries.X := by
      rw [hline m]; split_ifs <;> simp
    rw [e]
    refine taylorSubValue_C_add_C_mul_X hS ?_ ?_
    · have := hB m 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
    · split_ifs <;> simp [hμ1]
  have hL0 : ∀ m, subst (fun l => taylorSubValue (valueAt T₀ A) (U l)) (mvTaylorSubValue y (B m)) =
      (C (if m = i then μ else 0) * X () : PowerSeries P) := fun m => by
    have := (taylorSubValue_mvSubst_and_valueAt_mvSubst ht₀ hU (hB m)).1
    rw [hlin _ ht₀ m, hyU] at this
    exact this.symm
  have hL1 : ∀ m, subst (fun l => taylorSubValue (valueAt T₀' A) (U l)) (mvTaylorSubValue y' (B m)) =
      (C (if m = i then μ else 0) * X () : PowerSeries P) := fun m => by
    have := (taylorSubValue_mvSubst_and_valueAt_mvSubst ht₀' hU (hB m)).1
    rw [hlin _ ht₀' m, hy'U] at this
    exact this.symm
  set c : P := ν * gh μ / μ with hcdef
  have hc1 : ‖c‖ = 1 := by
    rw [hcdef, norm_div, norm_mul, hgh, hν, one_mul, div_self (norm_ne_zero_iff.2 hμ)]
  have hru0 : ∀ l, CoeffsNormLeOne (taylorSubValue (valueAt T₀ A) (U l)) ∧ constantCoeff (taylorSubValue (valueAt T₀ A) (U l)) = 0 := fun l =>
    ⟨(taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le ht₀ (hUCoeffsNormLeOne l)).1, (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le ht₀ (hUCoeffsNormLeOne l)).2.1⟩
  have hru1 : ∀ l, CoeffsNormLeOne (taylorSubValue (valueAt T₀' A) (U l)) ∧ constantCoeff (taylorSubValue (valueAt T₀' A) (U l)) = 0 := fun l =>
    ⟨(taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le ht₀' (hUCoeffsNormLeOne l)).1, (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le ht₀' (hUCoeffsNormLeOne l)).2.1⟩
  set V : Fin j → PowerSeries P := fun l => PowerSeries.map gh (taylorSubValue (valueAt T₀' A) (U l)) with hVdef
  have hV : ∀ l, CoeffsNormLeOne (V l) ∧ constantCoeff (V l) = 0 := fun l =>
    ⟨coeffsNormLeOne_map hgh (hru1 l).1, constantCoeff_map_eq_zero gh (hru1 l).2⟩
  set L : PowerSeries P := C c * X () with hLdef
  have hL : CoeffsNormLeOne L ∧ constantCoeff L = 0 :=
    ⟨PowerVariableSubstitution.coeffsNormLeOne_mul (PowerVariableSubstitution.coeffsNormLeOne_C hc1.le) (PowerVariableSubstitution.coeffsNormLeOne_X ()), by simp [hLdef]⟩
  have hkey : ∀ m, ν * gh (if m = i then μ else 0) = (if m = i then μ else 0) * c := fun m => by
    split_ifs
    · rw [hcdef]; field_simp
    · simp
  have hΓ : (fun l => subst V (mvTaylorSubValue gy' (τr l))) = fun l => PowerSeries.subst L (taylorSubValue (valueAt T₀ A) (U l)) := by
    refine eq_of_subst_mvTaylorSubValue_eq_of_jacobian_ne_zero hB hyD (hjac y hyD) (fun l => constantCoeff_subst_eq_zero (fun s => (hV s).2) (hψr l).2)
      (fun l => constantCoeff_subst_eq_zero (fun _ => hL.2) (hru0 l).2) ?_
    intro m
    have e1 : subst V (map gh (mvTaylorSubValue y' (B m))) =
        map gh (subst (fun l => taylorSubValue (valueAt T₀' A) (U l)) (mvTaylorSubValue y' (B m))) :=
      (map_subst (fun s => (hru1 s).2) gh _).symm
    have e2 : subst (fun l => PowerSeries.subst L (taylorSubValue (valueAt T₀ A) (U l))) (mvTaylorSubValue y (B m)) =
        subst (fun _ : Unit => L) (subst (fun l => taylorSubValue (valueAt T₀ A) (U l)) (mvTaylorSubValue y (B m))) :=
      (subst_subst (fun l => (hru0 l).2) (fun _ => hL.2) _).symm
    have hsL : HasSubst (fun _ : Unit => L) := hasSubst_of_constantCoeff_eq_zero (fun _ => hL.2)
    rw [← subst_subst (fun l => (hψr l).2) (fun s => (hV s).2), hc3' m, e2, hL0 m,
      subst_mul (hasSubst_of_constantCoeff_eq_zero fun s => (hV s).2), subst_C, e1, hL1 m, subst_mul hsL, subst_C, subst_X (fun _ => hL.2),
      map_mul, map_C, map_X, hLdef, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hkey m]
  set w' : Fin j → PowerSeries P := fun l => PowerSeries.map gh (taylorSubValue T₀' (u l)) with hw'def
  have hw' : ∀ l, CoeffsNormLeOne (w' l) ∧ constantCoeff (w' l) = 0 := fun l =>
    ⟨coeffsNormLeOne_map hgh (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' (hu l).1).1, constantCoeff_map_eq_zero gh (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' (hu l).1).2.1⟩
  have hψ : ∀ l, CoeffsNormLeOne (mvTaylorSubValue gx' (τ1 l)) ∧ constantCoeff (mvTaylorSubValue gx' (τ1 l)) = 0 := fun l =>
    ⟨(coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hgx'D (hτ1I l)).1, (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hgx'D (hτ1I l)).2.1⟩
  set a : Fin j → PowerSeries P := fun m => subst w' (mvTaylorSubValue gx' (τ1 m)) with hadef
  have ha : ∀ m, CoeffsNormLeOne (a m) ∧ constantCoeff (a m) = 0 := fun m =>
    ⟨coeffsNormLeOne_subst (fun s => (hw' s).2) (fun s => (hw' s).1) (hψ m).1, constantCoeff_subst_eq_zero (fun s => (hw' s).2) (hψ m).2⟩
  set Ag : PowerSeries P := PowerSeries.map gh (taylorSubValue T₀' A) with hAgdef
  have hAg : CoeffsNormLeOne Ag ∧ constantCoeff Ag = 0 :=
    ⟨coeffsNormLeOne_map hgh (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' hAI).1, constantCoeff_map_eq_zero gh (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' hAI).2.1⟩
  set f : PowerSeries P := subst (fun _ : Unit => Ag) L with hfdef
  have hf : CoeffsNormLeOne f ∧ constantCoeff f = 0 :=
    ⟨coeffsNormLeOne_subst (fun _ => hAg.2) (fun _ => hAg.1) hL.1, constantCoeff_subst_eq_zero (fun _ => hAg.2) hL.2⟩
  obtain ⟨-, -, -, -, -, hid', -⟩ := hGood T₀' h0'
  obtain ⟨-, -, -, -, -, -, huniv⟩ := hGood T₀ h0
  have hidg : ∀ l, subst w' (map gh (mvTaylorSubValue x' (F l))) = subst (fun _ : Unit => Ag) (V l) := fun l => by
    have h1 := hid' l
    beta_reduce at h1
    have e : subst w' (map gh (mvTaylorSubValue x' (F l))) = map gh (subst (fun s => taylorSubValue T₀' (u s)) (mvTaylorSubValue x' (F l))) :=
      (map_subst (fun s => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' (hu s).1).2.1) gh _).symm
    rw [e, h1]
    exact PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h0' hAI).2.1) _
  have hkey2 : ∀ m, subst a (mvTaylorSubValue x (F m)) = PowerSeries.subst f (taylorSubValue (valueAt T₀ A) (U m)) := fun m => by
    have e1 := (mvTaylorSubValue_comp_and_evalAt_comp hgx'D hτ1 (hF m).1).1
    rw [hτ1x, c2 m, hc2', (mvTaylorSubValue_subst_and_evalAt_subst hgx'D hFg (hτrI m)).1, hrcFg, hevFg] at e1
    have e3 : subst a (mvTaylorSubValue x (F m)) = subst w' (subst (fun l => mvTaylorSubValue gx' (τ1 l)) (mvTaylorSubValue x (F m))) :=
      (subst_subst (fun l => (hψ l).2) (fun s => (hw' s).2) _).symm
    have e4 : subst (fun s => subst (fun _ : Unit => Ag) (V s)) (mvTaylorSubValue gy' (τr m)) =
        subst (fun _ : Unit => Ag) (subst V (mvTaylorSubValue gy' (τr m))) :=
      (subst_subst (fun s => (hV s).2) (fun _ => hAg.2) _).symm
    rw [e3, ← e1, subst_subst (fun l => constantCoeff_map_eq_zero gh (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx'D (hF l).1).2.1) (fun s => (hw' s).2)]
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
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower

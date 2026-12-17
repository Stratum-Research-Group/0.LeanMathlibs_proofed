import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArtinSchreierShift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RestrictionMap
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EtaleJacobianLift
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma rescale_line {S : P} (h : ‖S‖ < 1) {b c : P} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    rescale S (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) = PowerSeries.C c * PowerSeries.X := by
  have hX := unitRescale_X (P := P) h
  have hXI : IntegralityCondition (PowerSeries.X : PowerSeries P) := ExpansionDerivation.isIntegral_X ()
  have hCb : IntegralityCondition (PowerSeries.C b : PowerSeries P) := ExpansionDerivation.isIntegral_C hb
  have hCc : IntegralityCondition (PowerSeries.C c : PowerSeries P) := ExpansionDerivation.isIntegral_C hc
  obtain ⟨-, e2, -, -, -⟩ := unitRescale_ringHom h hCb (ExpansionDerivation.isIntegral_mul_coeff hCc hXI) 0 0
  obtain ⟨e1, -, -, -, -⟩ := unitRescale_ringHom h hCc hXI 0 0
  have hrX : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S PowerSeries.X = PowerSeries.X + PowerSeries.C S := by
    have := hX.1
    rw [rescale, hX.2] at this
    exact sub_eq_iff_eq_add.1 this
  have hR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S (PowerSeries.C b + PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C (b + c * S) + PowerSeries.C c * PowerSeries.X := by
    rw [e2, e1, rescale_recenter_C, rescale_recenter_C, hrX, map_add, map_mul]
    ring
  rw [rescale, valuation, hR]
  simp

lemma recenter_C_mul {x : Fin j → P} (hx : IsInDomain x) {G : series j P} (hG : IntegralityCondition G) {ν : P} (hν : ‖ν‖ ≤ 1) :
    recenter x (C ν * G) = C ν * recenter x G := by
  have hIntegralC : IntegralityCondition (C ν : series j P) := ExpansionDerivation.isIntegral_C hν
  have hCG : IntegralityCondition (C ν * G) := ExpansionDerivation.isIntegral_mul_coeff hIntegralC hG
  obtain ⟨e1, -, -, -, e5⟩ := recenter_ringHom hx hIntegralC hG ν 0
  simp only [recenter]
  rw [← rescale_constantCoeff_comp_recenter hx (rescale_isIntegral_bounded hCG), ← rescale_constantCoeff_comp_recenter hx (rescale_isIntegral_bounded hG), e1, e5, map_mul,
    constantCoeff_C, map_mul, mul_sub]

theorem transfer_of_linear {F B : Fin j → series j P} {i : Fin j} {μ ν : P}
    (hF : ∀ m, IntegralityCondition (F m) ∧ constantCoeff (F m) = 0) (hB : ∀ m, IntegralityCondition (B m)) (hμ : μ ≠ 0) (hν : ‖ν‖ = 1)
    {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (B m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (B m)) + if m = i then PowerSeries.C μ * PowerSeries.X else 0)
    (hFU : ∀ m, (subst u (F m) : PowerSeries P) = PowerSeries.subst A (U m))
    (hG : IsAdmissible F U u A) {g : P ≃+* P} (hg : iso g) {τ1 τr : Fin j → series j P} (hτ1 : IsAutomorphism τ1) (hτr : IsAutomorphism τr)
    (c2 : ∀ m, comparison τ1 (F m) = comparison (fun l => map (g : P →+* P) (F l)) (τr m))
    (c3 : ∀ m, comparison τr (B m) = C ν * map (g : P →+* P) (B m))
    (hjac : ∀ y : Fin j → P, IsInDomain y → evalAt y (jacobian B) ≠ 0)
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1)
    (hx : ∀ m, evalAt (fun l => g (valuation T₀' (u l))) (τ1 m) = valuation T₀ (u m)) :
    ∃ θ : PowerSeries P, IntegralityCondition θ ∧ PowerSeries.constantCoeff θ = 0 ∧
      ∀ m, PowerSeries.subst θ (rescale T₀ (u m)) =
        subst (fun l => PowerSeries.map (g : P →+* P) (rescale T₀' (u l))) (recenter (fun l => g (valuation T₀' (u l))) (τ1 m)) := by
  set gh : P →+* P := (g : P →+* P) with hghdef
  have hgh : iso gh := hg
  obtain ⟨hu, hAI, hA0, hGood⟩ := hG
  have hIntegralU : ∀ m, IntegralityCondition (U m) := fun m => (hU m).1
  have hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0 := fun m => (hU m).2
  have hτ1I : ∀ m, IntegralityCondition (τ1 m) := fun m => (hτ1.1 m).1
  have hτrI : ∀ m, IntegralityCondition (τr m) := fun m => (hτr.1 m).1
  set x : Fin j → P := fun l => valuation T₀ (u l) with hxdef
  set x' : Fin j → P := fun l => valuation T₀' (u l) with hx'def
  have ht₀ : ‖valuation T₀ A‖ < 1 := (unitRescale_isIntegral h0 hAI).2.2.2 hA0
  have ht₀' : ‖valuation T₀' A‖ < 1 := (unitRescale_isIntegral h0' hAI).2.2.2 hA0
  have hxD : IsInDomain x := fun l => (unitRescale_isIntegral h0 (hu l).1).2.2.2 (hu l).2
  have hx'D : IsInDomain x' := fun l => (unitRescale_isIntegral h0' (hu l).1).2.2.2 (hu l).2
  set gx' : Fin j → P := fun l => gh (x' l) with hgx'def
  have hgx'D : IsInDomain gx' := fun l => by simp only [gx']; rw [hgh]; exact hx'D l
  set y : Fin j → P := fun l => evalAt x (F l) with hydef
  set y' : Fin j → P := fun l => evalAt x' (F l) with hy'def
  have hyD : IsInDomain y := fun l => (recenter_isIntegral hxD (hF l).1).2.2.2 (hF l).2
  have hy'D : IsInDomain y' := fun l => (recenter_isIntegral hx'D (hF l).1).2.2.2 (hF l).2
  set gy' : Fin j → P := fun l => gh (y' l) with hgy'def
  have hgy'D : IsInDomain gy' := fun l => by simp only [gy']; rw [hgh]; exact hy'D l
  have hyU : (fun l => valuation (valuation T₀ A) (U l)) = y := funext fun l => by
    have := (unitRescale_curve h0 hu (hF l).1).2
    rw [hFU l, (unitRescale_subst h0 hAI hA0 (hIntegralU l)).2] at this
    exact this
  have hy'U : (fun l => valuation (valuation T₀' A) (U l)) = y' := funext fun l => by
    have := (unitRescale_curve h0' hu (hF l).1).2
    rw [hFU l, (unitRescale_subst h0' hAI hA0 (hIntegralU l)).2] at this
    exact this
  have hτ1x : (fun l => evalAt gx' (τ1 l)) = x := funext hx
  have hFg : ∀ l, IntegralityCondition (map gh (F l)) ∧ constantCoeff (map gh (F l)) = 0 := fun l =>
    ⟨isIntegral_map hgh (hF l).1, coeff_map gh (hF l).2⟩
  have hevFg : (fun l => evalAt gx' (map gh (F l))) = gy' :=
    funext fun l => ((recenter_map hgh hx'D (hF l).1).2).symm
  have hrcFg : (fun l => recenter gx' (map gh (F l))) = fun l => map gh (recenter x' (F l)) :=
    funext fun l => ((recenter_map hgh hx'D (hF l).1).1).symm
  have hc2' : ∀ m, comparison (fun l => map gh (F l)) (τr m) = subst (fun l => map gh (F l)) (τr m) :=
    fun m => comp_eq_subst (fun l => (hFg l).2) _
  have hyr : (fun l => evalAt gy' (τr l)) = y := funext fun m => by
    have e1 := (recenter_comp hgx'D hτ1 (hF m).1).2
    have e2 := (recenter_subst hgx'D hFg (hτrI m)).2
    rw [c2 m, hc2', e2, hevFg, hτ1x] at e1
    exact e1
  have hψr : ∀ l, IntegralityCondition (recenter gy' (τr l)) ∧ constantCoeff (recenter gy' (τr l)) = 0 := fun l =>
    ⟨(recenter_isIntegral hgy'D (hτrI l)).1, (recenter_isIntegral hgy'D (hτrI l)).2.1⟩
  have hc3' : ∀ m, subst (fun l => recenter gy' (τr l)) (recenter y (B m)) = C ν * map gh (recenter y' (B m)) := fun m => by
    have e1 := (recenter_comp hgy'D hτr (hB m)).1
    rw [hyr, c3 m, recenter_C_mul hgy'D (isIntegral_map hgh (hB m)) hν.le, ← (recenter_map hgh hy'D (hB m)).1] at e1
    exact e1.symm
  have hsUB : ∀ m, IntegralityCondition (subst U (B m) : PowerSeries P) := fun m => sub_mem_ideal hU0 hIntegralU (hB m)
  have hμ1 : ‖μ‖ ≤ 1 := by
    have : ‖PowerSeries.coeff 1 (subst U (B i) : PowerSeries P)‖ ≤ 1 := hsUB i _
    rw [hline i, if_pos rfl] at this
    simpa using this
  have hlin : ∀ S : P, ‖S‖ < 1 → ∀ m, rescale S (subst U (B m) : PowerSeries P) =
      PowerSeries.C (if m = i then μ else 0) * PowerSeries.X := fun S hS m => by
    have e : (subst U (B m) : PowerSeries P) = PowerSeries.C (constantCoeff (B m)) +
        PowerSeries.C (if m = i then μ else 0) * PowerSeries.X := by
      rw [hline m]; split_ifs <;> simp
    rw [e]
    refine rescale_line hS ?_ ?_
    · have := hB m 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
    · split_ifs <;> simp [hμ1]
  have hL0 : ∀ m, subst (fun l => rescale (valuation T₀ A) (U l)) (recenter y (B m)) =
      (C (if m = i then μ else 0) * X () : PowerSeries P) := fun m => by
    have := (unitRescale_curve ht₀ hU (hB m)).1
    rw [hlin _ ht₀ m, hyU] at this
    exact this.symm
  have hL1 : ∀ m, subst (fun l => rescale (valuation T₀' A) (U l)) (recenter y' (B m)) =
      (C (if m = i then μ else 0) * X () : PowerSeries P) := fun m => by
    have := (unitRescale_curve ht₀' hU (hB m)).1
    rw [hlin _ ht₀' m, hy'U] at this
    exact this.symm
  set c : P := ν * gh μ / μ with hcdef
  have hc1 : ‖c‖ = 1 := by
    rw [hcdef, norm_div, norm_mul, hgh, hν, one_mul, div_self (norm_ne_zero_iff.2 hμ)]
  have hru0 : ∀ l, IntegralityCondition (rescale (valuation T₀ A) (U l)) ∧ constantCoeff (rescale (valuation T₀ A) (U l)) = 0 := fun l =>
    ⟨(unitRescale_isIntegral ht₀ (hIntegralU l)).1, (unitRescale_isIntegral ht₀ (hIntegralU l)).2.1⟩
  have hru1 : ∀ l, IntegralityCondition (rescale (valuation T₀' A) (U l)) ∧ constantCoeff (rescale (valuation T₀' A) (U l)) = 0 := fun l =>
    ⟨(unitRescale_isIntegral ht₀' (hIntegralU l)).1, (unitRescale_isIntegral ht₀' (hIntegralU l)).2.1⟩
  set V : Fin j → PowerSeries P := fun l => PowerSeries.map gh (rescale (valuation T₀' A) (U l)) with hVdef
  have hV : ∀ l, IntegralityCondition (V l) ∧ constantCoeff (V l) = 0 := fun l =>
    ⟨isIntegral_map hgh (hru1 l).1, coeff_map gh (hru1 l).2⟩
  set L : PowerSeries P := C c * X () with hLdef
  have hL : IntegralityCondition L ∧ constantCoeff L = 0 :=
    ⟨ExpansionDerivation.isIntegral_mul_coeff (ExpansionDerivation.isIntegral_C hc1.le) (ExpansionDerivation.isIntegral_X ()), by simp [hLdef]⟩
  have hkey : ∀ m, ν * gh (if m = i then μ else 0) = (if m = i then μ else 0) * c := fun m => by
    split_ifs
    · rw [hcdef]; field_simp
    · simp
  have hΓ : (fun l => subst V (recenter gy' (τr l))) = fun l => PowerSeries.subst L (rescale (valuation T₀ A) (U l)) := by
    refine injective_of_etale hB hyD (hjac y hyD) (fun l => constantCoeff_subst (fun s => (hV s).2) (hψr l).2)
      (fun l => constantCoeff_subst (fun _ => hL.2) (hru0 l).2) ?_
    intro m
    have e1 : subst V (map gh (recenter y' (B m))) =
        map gh (subst (fun l => rescale (valuation T₀' A) (U l)) (recenter y' (B m))) :=
      (subst_map (fun s => (hru1 s).2) gh _).symm
    have e2 : subst (fun l => PowerSeries.subst L (rescale (valuation T₀ A) (U l))) (recenter y (B m)) =
        subst (fun _ : Unit => L) (subst (fun l => rescale (valuation T₀ A) (U l)) (recenter y (B m))) :=
      (subst_subst (fun l => (hru0 l).2) (fun _ => hL.2) _).symm
    have hsL : HasSubst (fun _ : Unit => L) := hasSubst (fun _ => hL.2)
    rw [← subst_subst (fun l => (hψr l).2) (fun s => (hV s).2), hc3' m, e2, hL0 m,
      subst_mul (hasSubst fun s => (hV s).2), subst_C, e1, hL1 m, subst_mul hsL, subst_C, subst_X (fun _ => hL.2),
      map_mul, map_C, map_X, hLdef, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hkey m]
  set w' : Fin j → PowerSeries P := fun l => PowerSeries.map gh (rescale T₀' (u l)) with hw'def
  have hw' : ∀ l, IntegralityCondition (w' l) ∧ constantCoeff (w' l) = 0 := fun l =>
    ⟨isIntegral_map hgh (unitRescale_isIntegral h0' (hu l).1).1, coeff_map gh (unitRescale_isIntegral h0' (hu l).1).2.1⟩
  have hψ : ∀ l, IntegralityCondition (recenter gx' (τ1 l)) ∧ constantCoeff (recenter gx' (τ1 l)) = 0 := fun l =>
    ⟨(recenter_isIntegral hgx'D (hτ1I l)).1, (recenter_isIntegral hgx'D (hτ1I l)).2.1⟩
  set a : Fin j → PowerSeries P := fun m => subst w' (recenter gx' (τ1 m)) with hadef
  have ha : ∀ m, IntegralityCondition (a m) ∧ constantCoeff (a m) = 0 := fun m =>
    ⟨sub_mem_ideal (fun s => (hw' s).2) (fun s => (hw' s).1) (hψ m).1, constantCoeff_subst (fun s => (hw' s).2) (hψ m).2⟩
  set Ag : PowerSeries P := PowerSeries.map gh (rescale T₀' A) with hAgdef
  have hAg : IntegralityCondition Ag ∧ constantCoeff Ag = 0 :=
    ⟨isIntegral_map hgh (unitRescale_isIntegral h0' hAI).1, coeff_map gh (unitRescale_isIntegral h0' hAI).2.1⟩
  set f : PowerSeries P := subst (fun _ : Unit => Ag) L with hfdef
  have hf : IntegralityCondition f ∧ constantCoeff f = 0 :=
    ⟨sub_mem_ideal (fun _ => hAg.2) (fun _ => hAg.1) hL.1, constantCoeff_subst (fun _ => hAg.2) hL.2⟩
  obtain ⟨-, -, -, -, -, hid', -⟩ := hGood T₀' h0'
  obtain ⟨-, -, -, -, -, -, huniv⟩ := hGood T₀ h0
  have hidg : ∀ l, subst w' (map gh (recenter x' (F l))) = subst (fun _ : Unit => Ag) (V l) := fun l => by
    have h1 := hid' l
    beta_reduce at h1
    have e : subst w' (map gh (recenter x' (F l))) = map gh (subst (fun s => rescale T₀' (u s)) (recenter x' (F l))) :=
      (subst_map (fun s => (unitRescale_isIntegral h0' (hu s).1).2.1) gh _).symm
    rw [e, h1]
    exact PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (unitRescale_isIntegral h0' hAI).2.1) _
  have hkey2 : ∀ m, subst a (recenter x (F m)) = PowerSeries.subst f (rescale (valuation T₀ A) (U m)) := fun m => by
    have e1 := (recenter_comp hgx'D hτ1 (hF m).1).1
    rw [hτ1x, c2 m, hc2', (recenter_subst hgx'D hFg (hτrI m)).1, hrcFg, hevFg] at e1
    have e3 : subst a (recenter x (F m)) = subst w' (subst (fun l => recenter gx' (τ1 l)) (recenter x (F m))) :=
      (subst_subst (fun l => (hψ l).2) (fun s => (hw' s).2) _).symm
    have e4 : subst (fun s => subst (fun _ : Unit => Ag) (V s)) (recenter gy' (τr m)) =
        subst (fun _ : Unit => Ag) (subst V (recenter gy' (τr m))) :=
      (subst_subst (fun s => (hV s).2) (fun _ => hAg.2) _).symm
    rw [e3, ← e1, subst_subst (fun l => coeff_map gh (recenter_isIntegral hx'D (hF l).1).2.1) (fun s => (hw' s).2)]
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
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection

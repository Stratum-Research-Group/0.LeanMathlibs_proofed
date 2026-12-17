import Foliation.CodimOne.CurvesInputs.RingHypothesesOfIntegralSetting
import Foliation.CodimOne.CurvesInputs.EvaluationOnSharpRing
import Foliation.CodimOne.CurvesInputs.DerivationsOfLiftedField
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.StrictHenselizationIsHenselization
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.LocalToGlobal Statement Curves.Local.Derivations Curves.Local.BoundedCase CoordinateDerivation CurvesInputs StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem coefficientFieldLifts_of_isStandardLocalSetting (hS : IsStandardLocalSetting S) : CoefficientFieldLifts S :=
  coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS.isStdRg regularSystemOfParametersAlgebraicIndependent (isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS.isStdRg)

theorem kerEvGeneratedByParams_of_isStandardRings (hS : S.IsStandardRings) : S.KerEvGeneratedByParams := by
  intro h hh h0
  obtain ⟨hreg, hspanN, -⟩ := hS.kummerNormalization_regular
  obtain ⟨hH, hmem⟩ := hS.strictHenselization_henselian
  obtain ⟨hle, hIE⟩ := hS.strictHenselization_indEtale
  letI : Algebra S.kummerNormalization S.strictHenselization := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := hreg
  haveI : IsLocalRing S.strictHenselization := hH.toIsLocalRing
  have hm : (⟨h, hh⟩ : S.strictHenselization) ∈ maximalIdeal S.strictHenselization := (hmem ⟨h, hh⟩).mpr h0
  let n' : Fin S.dim → S.strictHenselization := fun i => ⟨S.regularParams i, hS.kummerNormalization_le (hS.regularParams_mem i)⟩
  have hle2 : maximalIdeal S.strictHenselization ≤ Ideal.span (Set.range n') := by
    rw [← Curves.Local.Uniformization.map_maximalIdeal_of_localIndEtale hIE, ← hspanN, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨a, ⟨i, hi⟩, rfl⟩
    apply Ideal.subset_span
    exact ⟨i, Subtype.ext hi.symm⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hle2 hm)
  refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
  have := congrArg Subtype.val hc
  rw [AddSubmonoidClass.coe_finsetSum] at this
  simp only [MulMemClass.coe_mul] at this
  show h = ∑ i, S.regularParams i * (c i : E)
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

noncomputable def evDerivationDefect (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (h : E) : Ω :=
  S.residueEval (X h) - derivationToFun (Statement.residueDerivation S X) (S.residueEval h)

section PartA
variable (hS : S.IsStandardRings) {X : Derivation k E E} (hX : ∀ h ∈ S.kummerNormalization, X h ∈ S.kummerNormalization)
include hS hX

theorem evDerivationDefect_add {a b : E} (ha : a ∈ S.kummerNormalization) (hb : b ∈ S.kummerNormalization) :
    evDerivationDefect S X (a + b) = evDerivationDefect S X a + evDerivationDefect S X b := by
  unfold evDerivationDefect
  rw [map_add, hS.residueEval_add _ (hS.kummerNormalization_le (hX a ha)) _ (hS.kummerNormalization_le (hX b hb)),
    hS.residueEval_add _ (hS.kummerNormalization_le ha) _ (hS.kummerNormalization_le hb), derivationToFun_add_of_mem _ (ev_mem_Ka_of_mem_Osharp hS ha) (ev_mem_Ka_of_mem_Osharp hS hb)]
  ring

theorem evDerivationDefect_mul {a b : E} (ha : a ∈ S.kummerNormalization) (hb : b ∈ S.kummerNormalization) :
    evDerivationDefect S X (a * b) = S.residueEval a * evDerivationDefect S X b + S.residueEval b * evDerivationDefect S X a := by
  have hA := hS.kummerNormalization_le ha
  have hB := hS.kummerNormalization_le hb
  have hdA := hS.kummerNormalization_le (hX a ha)
  have hdB := hS.kummerNormalization_le (hX b hb)
  unfold evDerivationDefect
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hS.residueEval_add _ (S.strictHenselization.mul_mem hA hdB) _ (S.strictHenselization.mul_mem hB hdA),
    hS.residueEval_mul _ hA _ hdB, hS.residueEval_mul _ hB _ hdA, hS.residueEval_mul _ hA _ hB,
    derivationToFun_mul_of_mem _ (ev_mem_Ka_of_mem_Osharp hS ha) (ev_mem_Ka_of_mem_Osharp hS hb)]
  ring

theorem evDerivationDefect_zero : evDerivationDefect S X 0 = 0 := by
  have h := evDerivationDefect_add hS hX S.kummerNormalization.zero_mem S.kummerNormalization.zero_mem
  rw [add_zero] at h
  have h2 : evDerivationDefect S X 0 + evDerivationDefect S X 0 = evDerivationDefect S X 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem evDerivationDefect_one : evDerivationDefect S X 1 = 0 := by
  have h := evDerivationDefect_mul hS hX S.kummerNormalization.one_mem S.kummerNormalization.one_mem
  rw [mul_one, ev_one hS, one_mul] at h
  have h2 : evDerivationDefect S X 1 + evDerivationDefect S X 1 = evDerivationDefect S X 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem evDerivationDefect_pow {a : E} (ha : a ∈ S.kummerNormalization) (n : ℕ) :
    evDerivationDefect S X (a ^ n) = n * S.residueEval a ^ (n - 1) * evDerivationDefect S X a := by
  induction n with
  | zero => simp [evDerivationDefect_one hS hX]
  | succ n ih =>
    rw [pow_succ, evDerivationDefect_mul hS hX (pow_mem ha n) ha, ih, ev_pow_of_mem_Osh hS (hS.kummerNormalization_le ha)]
    rcases n with _ | n
    · simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      push_cast
      ring

theorem evDerivationDefect_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.kummerNormalization) :
    evDerivationDefect S X (∑ i ∈ s, f i) = ∑ i ∈ s, evDerivationDefect S X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evDerivationDefect_zero hS hX]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      evDerivationDefect_add hS hX (hf i (Finset.mem_insert_self _ _)) (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem evDerivationDefect_n (hXm : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) (i : Fin S.dim) : evDerivationDefect S X (S.regularParams i) = 0 := by
  unfold evDerivationDefect
  rw [ev_n_eq_zero hS i, derivationToFun_eq_apply _ (algClosureInCompletion S.residueField).zero_mem]
  have h0 : (⟨0, (algClosureInCompletion S.residueField).zero_mem⟩ : algClosureInCompletion S.residueField) = 0 := rfl
  rw [h0, map_zero, ZeroMemClass.coe_zero, sub_zero]
  exact hXm _ (hS.regularParams_mem i) (ev_n_eq_zero hS i)

theorem evDerivationDefect_eq_zero_on_maxIdeal (hXm : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) :
    ∀ x : S.kummerNormalization, x ∈ paramIdeal S → evDerivationDefect S X x = 0 := by
  intro x hx
  unfold paramIdeal at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi⟩ := hy
    rw [hi]; exact evDerivationDefect_n hS hX hXm i
  | zero => exact evDerivationDefect_zero hS hX
  | add y z _ _ hy hz =>
    show evDerivationDefect S X ((y : E) + (z : E)) = 0
    rw [evDerivationDefect_add hS hX y.2 z.2, hy, hz, add_zero]
  | smul r y hy ih =>
    show evDerivationDefect S X ((r : E) * (y : E)) = 0
    rw [evDerivationDefect_mul hS hX r.2 y.2, ih, (mem_paramIdeal_iff hS y).1 hy]
    ring

theorem derivCoordCoeff_mem_Osharp (p : S.CoordIndex) : Statement.derivCoordCoeff S X p ∈ S.kummerNormalization := by
  have hB := O_le_Osharp hS (residueCoordLift_mem_O_and_inv_mem_O hS p).1
  rcases p with i | j | q
  · show X (S.monomialCoordLift i) / S.monomialCoordLift i ∈ S.kummerNormalization
    rw [div_eq_mul_inv]
    exact S.kummerNormalization.mul_mem (hX _ hB) (O_le_Osharp hS (residueCoordLift_mem_O_and_inv_mem_O hS (.inl i)).2)
  · exact hX _ hB
  · exact hX _ hB

theorem derivationToFun_residueDerivation_residueCoord (hTau : ∀ p, S.IsCoordDerivation p (S.coordDerivation p)) (p' : S.CoordIndex) :
    derivationToFun (Statement.residueDerivation S X) (S.residueCoord p') = S.residueEval (Statement.derivCoordCoeff S X p') * (if p'.isLeft then S.residueCoord p' else 1) := by
  rw [derivationToFun_eq_apply _ (residueCoord_mem_Ka hS p')]
  unfold Statement.residueDerivation
  rw [Curves.Local.Derivations.derivation_finset_sum_apply]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
  rw [Finset.sum_eq_single p']
  · rw [hTau p' p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl, if_pos rfl,
      coe_toAlgClosureInCompletion_of_mem_Ka (ev_mem_Ka_of_mem_Osharp hS (derivCoordCoeff_mem_Osharp hS hX p'))]
  · intro p _ hp
    rw [hTau p p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl, if_neg hp]; simp
  · simp

theorem evDerivationDefect_residueCoordLift (hTau : ∀ p, S.IsCoordDerivation p (S.coordDerivation p)) (p : S.CoordIndex) : evDerivationDefect S X (S.residueCoordLift p) = 0 := by
  unfold evDerivationDefect
  rw [ev_residueCoordLift_eq_residueCoord hS p, derivationToFun_residueDerivation_residueCoord hS hX hTau p]
  rcases p with i | j | q
  · have hne : S.residueCoordLift (.inl i) ≠ 0 := residueCoordLift_ne_zero hS _ ((isMonomialFrame_of_isStdRg' hS).valueCoord_ne_zero i)
    have hfp : X (S.residueCoordLift (.inl i)) = Statement.derivCoordCoeff S X (.inl i) * S.residueCoordLift (.inl i) := by
      show X (S.monomialCoordLift i) = X (S.monomialCoordLift i) / S.monomialCoordLift i * S.monomialCoordLift i
      have hne' : S.monomialCoordLift i ≠ 0 := hne
      rw [div_mul_cancel₀ _ hne']
    rw [hfp, hS.residueEval_mul _ (hS.kummerNormalization_le (derivCoordCoeff_mem_Osharp hS hX _)) _
      (hS.kummerNormalization_le (O_le_Osharp hS (residueCoordLift_mem_O_and_inv_mem_O hS _).1)), ev_residueCoordLift_eq_residueCoord hS]
    simp
  · show S.residueEval (Statement.derivCoordCoeff S X (.inr (.inl j))) - _ = 0
    simp
  · show S.residueEval (Statement.derivCoordCoeff S X (.inr (.inr q))) - _ = 0
    simp

def evDefectFreeSubfield : IntermediateField k Ω where
  carrier := {c | ∃ b ∈ S.kummerNormalization, S.residueEval b = c ∧ evDerivationDefect S X b = 0}
  mul_mem' := by
    rintro _ _ ⟨b1, hb1, rfl, hd1⟩ ⟨b2, hb2, rfl, hd2⟩
    refine ⟨b1 * b2, S.kummerNormalization.mul_mem hb1 hb2, hS.residueEval_mul _ (hS.kummerNormalization_le hb1) _ (hS.kummerNormalization_le hb2), ?_⟩
    rw [evDerivationDefect_mul hS hX hb1 hb2, hd1, hd2]; ring
  add_mem' := by
    rintro _ _ ⟨b1, hb1, rfl, hd1⟩ ⟨b2, hb2, rfl, hd2⟩
    refine ⟨b1 + b2, S.kummerNormalization.add_mem hb1 hb2, hS.residueEval_add _ (hS.kummerNormalization_le hb1) _ (hS.kummerNormalization_le hb2), ?_⟩
    rw [evDerivationDefect_add hS hX hb1 hb2, hd1, hd2, add_zero]
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap k E c, S.kummerNormalization.algebraMap_mem c, hS.residueEval_algebraMap c, ?_⟩
    unfold evDerivationDefect
    rw [Derivation.map_algebraMap, ev_zero hS, hS.residueEval_algebraMap c, derivationToFun_eq_apply _ ((algClosureInCompletion S.residueField).algebraMap_mem c)]
    have : (⟨algebraMap k Ω c, (algClosureInCompletion S.residueField).algebraMap_mem c⟩ : algClosureInCompletion S.residueField) = algebraMap k (algClosureInCompletion S.residueField) c := rfl
    rw [this, Derivation.map_algebraMap]; simp
  inv_mem' := by
    rintro _ ⟨b, hb, rfl, hd⟩
    by_cases hc : S.residueEval b = 0
    · refine ⟨0, S.kummerNormalization.zero_mem, ?_, evDerivationDefect_zero hS hX⟩
      rw [hc, inv_zero, ev_zero hS]
    · have hbi := inv_mem_Osharp_of_ev_ne_zero' hS hb hc
      have hb0 : b ≠ 0 := fun h0 => hc (by rw [h0, ev_zero hS])
      have h1 : S.residueEval b * S.residueEval b⁻¹ = 1 := by
        rw [← hS.residueEval_mul _ (hS.kummerNormalization_le hb) _ (hS.kummerNormalization_le hbi), mul_inv_cancel₀ hb0, ev_one hS]
      refine ⟨b⁻¹, hbi, (eq_inv_of_mul_eq_one_right h1), ?_⟩
      have h2 := evDerivationDefect_mul hS hX hb hbi
      rw [mul_inv_cancel₀ hb0, evDerivationDefect_one hS hX, hd, mul_zero, add_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hc

theorem ev_apply_eq_derivationToFun_residueDerivation (hTau : ∀ p, S.IsCoordDerivation p (S.coordDerivation p)) (hXm : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) :
    ∀ h ∈ S.kummerNormalization, S.residueEval (X h) = derivationToFun (Statement.residueDerivation S X) (S.residueEval h) := by
  have : CharZero k := hS.charZero
  set F0 : IntermediateField k Ω := IntermediateField.adjoin k (Set.range S.residueCoord) with hF0
  have : CharZero F0 := charZero_of_injective_algebraMap (algebraMap k F0).injective
  have hF01 : F0 ≤ evDefectFreeSubfield hS hX := by
    rw [hF0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    exact ⟨S.residueCoordLift p, O_le_Osharp hS (residueCoordLift_mem_O_and_inv_mem_O hS p).1, ev_residueCoordLift_eq_residueCoord hS p, evDerivationDefect_residueCoordLift hS hX hTau p⟩
  intro h hh
  suffices hD : evDerivationDefect S X h = 0 by unfold evDerivationDefect at hD; exact sub_eq_zero.1 hD
  have haJ : S.residueEval h ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := by rw [tower_L_top_eq_Ka hS]; exact ev_mem_Ka_of_mem_Osharp hS hh
  have ha : S.residueEval h ∈ relAlgClosure F0 := tower_L_le_relAlgClosure_adjoin_residueCoord hS S.extendedTower.numBlocks haJ
  have hint : IsIntegral F0 (S.residueEval h) := (mem_relAlgClosure_iff F0 _).1 ha
  set P := minpoly F0 (S.residueEval h) with hP
  set Q : Polynomial Ω := P.map (algebraMap F0 Ω) with hQ
  have hQ0 : Q.eval (S.residueEval h) = 0 := by rw [hQ, Polynomial.eval_map_algebraMap, hP, minpoly.aeval]
  have hQd : Q.derivative.eval (S.residueEval h) ≠ 0 := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval F0 _)
  have hcoef : ∀ i, ∃ b, b ∈ S.kummerNormalization ∧ S.residueEval b = Q.coeff i ∧ evDerivationDefect S X b = 0 := by
    intro i
    rw [hQ, Polynomial.coeff_map]
    exact hF01 (P.coeff i).2
  choose b hb using hcoef
  set N := Q.natDegree + 1
  set H : E := ∑ i ∈ Finset.range N, b i * h ^ i with hH
  have hmem : ∀ i ∈ Finset.range N, b i * h ^ i ∈ S.kummerNormalization := fun i _ =>
    S.kummerNormalization.mul_mem (hb i).1 (pow_mem hh i)
  have hHm : H ∈ S.kummerNormalization := sum_mem hmem
  have hevH : S.residueEval H = 0 := by
    rw [hH, ev_finsetSum_of_mem_Osh hS _ _ (fun i hi => hS.kummerNormalization_le (hmem i hi))]
    rw [← hQ0, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS.residueEval_mul _ (hS.kummerNormalization_le (hb i).1) _ (hS.kummerNormalization_le (pow_mem hh i)), (hb i).2.1,
      ev_pow_of_mem_Osh hS (hS.kummerNormalization_le hh)]
  have hDH : evDerivationDefect S X H = Q.derivative.eval (S.residueEval h) * evDerivationDefect S X h := by
    rw [hH, evDerivationDefect_sum hS hX _ _ hmem, Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evDerivationDefect_mul hS hX (hb i).1 (pow_mem hh i), (hb i).2.2, mul_zero, add_zero, evDerivationDefect_pow hS hX hh, (hb i).2.1]
    ring
  have hH0 : evDerivationDefect S X H = 0 := evDerivationDefect_eq_zero_on_maxIdeal hS hX hXm ⟨H, hHm⟩ ((mem_paramIdeal_iff hS _).2 hevH)
  rw [hDH] at hH0
  exact (mul_eq_zero.1 hH0).resolve_left hQd

end PartA

end

open CurvesInputs in

theorem ev_derivation_expansion_of_isStandardLocalSetting : FrameDerivationsExist (k := k) (Ω := Ω) (E := E) := by
  intro S hS
  have hR := hS.isStdRg
  have hL1 := coefficientFieldLifts_of_isStandardLocalSetting hS
  have hDer := dualDerivationsExist_of_coefficientFieldLifts S hR hL1
  refine ⟨hDer, fun h hh => eq_up_ev_add_sum_n_mul hR hL1 (kerEvGeneratedByParams_of_isStandardRings hR) hh, ?_⟩
  intro X hXO hXm h hh
  have hO := hS.kummerNormalization_eq_localRing
  have hX : ∀ h ∈ S.kummerNormalization, X h ∈ S.kummerNormalization := by
    intro h hh; rw [hO] at hh ⊢; exact hXO.1 h hh
  have hXm' : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0 := by
    intro h hh; rw [hO] at hh; exact hXm h hh
  exact ev_apply_eq_derivationToFun_residueDerivation hR hX hDer.1 hXm' h (by rw [hO]; exact hh)

end Foliation.CodimOne.CurvesInputs

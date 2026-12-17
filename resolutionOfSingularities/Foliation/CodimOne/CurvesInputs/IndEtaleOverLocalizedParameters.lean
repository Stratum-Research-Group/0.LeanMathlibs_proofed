import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale

set_option linter.style.haveILetI false

universe u

open Polynomial IsLocalRing

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem localizationAtPw_adjoin_Ov_omega_le_strictHensel (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)) ≤ S.strictHenselization :=
  (localizationAtPw_le_Oc_of_isStdRg hS _).trans (oc_le_strictHensel_of_isStdRg hS)

theorem mem_localizationAtPw_adjoin_Ov_omega_of_mem (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {x : E}
    (hx : x ∈ S.valuationRingLift ∪ Set.range (S.scaledParam M)) :
    x ∈ localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)) :=
  le_localizationAtPw_of_isStdRg hS _ (Algebra.subset_adjoin hx)

theorem liftFieldAlgClosure_subset_localizationAt_localizationAtPw_Pn (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.liftFieldAlgClosure ⊆ Curves.LocalToGlobal.localizationAt (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)))
      S.residueEvalKernel := by
  intro f hf
  by_cases h1 : ‖S.residueEval f‖ ≤ 1
  · exact le_localizationAt_Pn_of_isStdRg hS _ (mem_localizationAtPw_adjoin_Ov_omega_of_mem hS hM (Or.inl ⟨hf, hS.residueEval_mem f hf.1, h1⟩))
  · push_neg at h1
    have h0 : S.residueEval f ≠ 0 := by intro e; rw [e, norm_zero] at h1; linarith
    have hfi : f⁻¹ ∈ S.liftFieldAlgClosure := (FTaField_of_isStdRg hS).inv_mem hf
    have hevi := ev_inv_of_mem_Osh_of_isStdRg hS hf.1 h0
    have hOv : f⁻¹ ∈ S.valuationRingLift := by
      refine ⟨hfi, ?_, ?_⟩
      · rw [hevi]; exact (algClosureInCompletion S.residueField).inv_mem (hS.residueEval_mem f hf.1)
      · rw [hevi, norm_inv]; exact inv_le_one_of_one_le₀ h1.le
    have hne : S.residueEval f⁻¹ ≠ 0 := by rw [hevi]; exact inv_ne_zero h0
    have := inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (localizationAtPw_adjoin_Ov_omega_le_strictHensel hS hM) (le_localizationAt_Pn_of_isStdRg hS _ (mem_localizationAtPw_adjoin_Ov_omega_of_mem hS hM (Or.inl hOv))) hne
    rwa [inv_inv] at this

theorem localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_localizationAtPw (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤
      Curves.LocalToGlobal.localizationAt (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM))) S.residueEvalKernel := by
  have hD : Algebra.adjoin k S.coefficientFieldAndParams ≤
      Curves.LocalToGlobal.localizationAt (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM))) S.residueEvalKernel := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact liftFieldAlgClosure_subset_localizationAt_localizationAtPw_Pn hS hM hx
    · obtain ⟨hXF, -, hX0, -⟩ := X_mem_liftFieldAlgClosure_ev_X_ne_zero_inv_mem_Osh_of_isStdRg hS (hM i)
      have e : S.regularParams i = S.scaledParam M i * S.liftedMonomial (M i) := by
        unfold scaledParam; rw [div_mul_cancel₀ _ hX0]
      rw [e]
      exact Subalgebra.mul_mem _ (le_localizationAt_Pn_of_isStdRg hS _ (mem_localizationAtPw_adjoin_Ov_omega_of_mem hS hM (Or.inr ⟨i, rfl⟩))) (liftFieldAlgClosure_subset_localizationAt_localizationAtPw_Pn hS hM hXF)
  apply Algebra.adjoin_le
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hD ha) (inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (localizationAtPw_adjoin_Ov_omega_le_strictHensel hS hM) (hD hb) hbP)

theorem localizationAtPw_le_localizationAt_adjoin_coefficientFieldAndParams (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM)) ≤
      Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel := by
  have hDO := adjoin_coefficientFieldAndParams_le_Osh_of_isStdRg hS
  have hB : Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M)) ≤ Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact le_localizationAt_Pn_of_isStdRg hS _ (Algebra.subset_adjoin (Or.inl hx.1))
    · obtain ⟨hXF, -, -, -⟩ := X_mem_liftFieldAlgClosure_ev_X_ne_zero_inv_mem_Osh_of_isStdRg hS (hM i)
      show S.regularParams i / S.liftedMonomial (M i) ∈ _
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt_Pn_of_isStdRg hS _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
        (le_localizationAt_Pn_of_isStdRg hS _ (Algebra.subset_adjoin (Or.inl ((FTaField_of_isStdRg hS).inv_mem hXF))))
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  have hb1 := norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS (adjoin_le_Oc_of_subset_of_isStdRg hS (Ov_union_range_omega_subset_Oc_of_isStdRg hS hM) hb) hbP
  have hb0 : S.residueEval b ≠ 0 := by intro e; rw [e, norm_zero] at hb1; exact zero_ne_one hb1
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hB ha) (inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hDO (hB hb) hb0)

end Foliation.CodimOne.CurvesInputs

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem localIndEtale_localizationAt_valuationRingScaledHenselization_over_localizationAt_adjoin_coefficientFieldAndParams (hS : S.IsStandardRings) (hReg : Curves.LocalToGlobal.RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) :
    ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
      ∀ hle : Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel,
        @Algebra.LocalIndEtale (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  intro M hM hle
  have hC := Ov_union_range_omega_subset_Oc_of_isStdRg hS hM
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1.trans (oc_le_strictHensel_of_isStdRg hS)
  have hClO := localizationAtPw_adjoin_Ov_omega_le_strictHensel hS hM
  have hClA : localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS hC) ≤ S.valuationRingScaledHenselization M :=
    localizationAtPw_adjoin_le_henselizationIn_of_isStdRg hS hC
  have hInd := henselizationIn_localIndEtale_of_existsHenselizationOfNormalLocalDomain hS hEx hC (isIntegrallyClosed_localizationAtPw_valuationRingLiftAdjoinScaledParams_of_isStdRg hS hReg hM)
  letI algCA : Algebra (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS hC)) (S.valuationRingScaledHenselization M) :=
    algebraLocalizedAdjoinHensIn hS hC
  have hInd' : @Algebra.LocalIndEtale (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS hC))
      (S.valuationRingScaledHenselization M) _ _ algCA := hInd
  obtain ⟨-, ι, Rα, hdir, hcov, hR⟩ := hInd'

  let Rk : ι → Subalgebra k E := fun i =>
    { carrier := {x | ∃ h : x ∈ S.valuationRingScaledHenselization M, (⟨x, h⟩ : S.valuationRingScaledHenselization M) ∈ Rα i}
      mul_mem' := by
        rintro _ _ ⟨h1, r1⟩ ⟨h2, r2⟩
        exact ⟨_, (Rα i).mul_mem r1 r2⟩
      add_mem' := by
        rintro _ _ ⟨h1, r1⟩ ⟨h2, r2⟩
        exact ⟨_, (Rα i).add_mem r1 r2⟩
      algebraMap_mem' := fun c =>
        ⟨_, (Rα i).algebraMap_mem (algebraMap k (localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M)))
          (adjoin_le_Oc_of_subset_of_isStdRg hS hC)) c)⟩ }
  have hRkA : ∀ i, Rk i ≤ S.valuationRingScaledHenselization M := fun i _ ⟨h, _⟩ => h
  have hRkO : ∀ i, Rk i ≤ S.strictHenselization := fun i => (hRkA i).trans hAO
  have hClRk : ∀ i, localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS hC) ≤ Rk i :=
    fun i c hc => ⟨hClA hc, (Rα i).algebraMap_mem ⟨c, hc⟩⟩
  have hRkmono : ∀ i j, Rα i ≤ Rα j → Rk i ≤ Rk j := fun i j hij x ⟨h, hx⟩ => ⟨h, hij hx⟩
  have hPX : ∀ i, Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel :=
    fun i => (localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_localizationAtPw hS hM).trans (localizationAt_mono_left (hClRk i) _)
  letI algPQ : Algebra (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let R' : ι → Subalgebra (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) := fun i =>
    { carrier := {z | (z : E) ∈ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, MulMemClass.coe_mul] at ha hb ⊢
        exact (Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel).mul_mem ha hb
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at ha hb ⊢
        exact (Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel).add_mem ha hb
      algebraMap_mem' := fun p => by
        have h := hPX i p.2
        rw [Set.mem_ofPred_eq, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Subalgebra.coe_inclusion]
        exact h }
  have hQO : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel ≤ S.strictHenselization := localizationAt_Pn_le_Osh_of_isStdRg hS hAO
  refine ⟨⟨fun p hu => ?_⟩, ι, R', fun i j => ?_, fun z => ?_, fun i => ⟨⟨fun x hu => ?_⟩, ?_⟩⟩
  ·
    have h0 : S.residueEval p ≠ 0 := ev_ne_zero_of_isUnit_of_le_strictHensel hS hQO _ hu
    have hpne : (p : E) ≠ 0 := by intro e; rw [e, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStdRg hS] at h0; exact h0 rfl
    exact IsUnit.of_mul_eq_one (⟨(p : E)⁻¹, inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoin_coefficientFieldAndParams_le_Osh_of_isStdRg hS) p.2 h0⟩ : Curves.LocalToGlobal.localizationAt _ _)
      (Subtype.ext (mul_inv_cancel₀ hpne))
  ·
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, fun z hz => localizationAt_mono_left (hRkmono i l hil) _ hz, fun z hz => localizationAt_mono_left (hRkmono j l hjl) _ hz⟩
  ·
    obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS hAO z.2
    obtain ⟨i, hi⟩ := hcov ⟨a, ha⟩
    obtain ⟨j, hj⟩ := hcov ⟨b, hb⟩
    obtain ⟨l, hil, hjl⟩ := hdir i j
    refine ⟨l, ?_⟩
    show (z : E) ∈ Curves.LocalToGlobal.localizationAt (Rk l) S.residueEvalKernel
    rw [e]
    exact div_mem_localizationAt_Pn_ringPart ⟨ha, hil hi⟩ ⟨hb, hjl hj⟩ hb0
  ·
    have h0 : S.residueEval ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E) ≠ 0 := ev_ne_zero_of_isUnit_of_le_strictHensel hS hQO _ hu
    have hxne : ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E) ≠ 0 := by
      intro e; rw [e, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStdRg hS] at h0; exact h0 rfl
    have hQ : ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel :=
      inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hAO (x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel).2 h0
    have hX : ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel :=
      inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (hRkO i) x.2 h0
    exact IsUnit.of_mul_eq_one (⟨⟨_, hQ⟩, hX⟩ : R' i) (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hxne)))
  ·
    let Cl := localizationAtPw_of_isStdRg hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc_of_subset_of_isStdRg hS hC)
    let f : Rα i →+* R' i :=
      { toFun := fun x => ⟨⟨((x : S.valuationRingScaledHenselization M) : E), le_localizationAt_Pn_of_isStdRg hS _ (x : S.valuationRingScaledHenselization M).2⟩,
          le_localizationAt_Pn_of_isStdRg hS (Rk i) ⟨(x : S.valuationRingScaledHenselization M).2, x.2⟩⟩
        map_one' := Subtype.ext (Subtype.ext (by simp only [OneMemClass.coe_one]))
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext (by simp only [MulMemClass.coe_mul]))
        map_zero' := Subtype.ext (Subtype.ext (by simp only [ZeroMemClass.coe_zero]))
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (by simp only [AddMemClass.coe_add])) }
    letI alg1 : Algebra (Rα i) (R' i) := f.toAlgebra
    let q : Ideal (Rα i) := (evKernelIdeal hS (S.valuationRingScaledHenselization M) hAO).comap ((Rα i).val.toRingHom)
    haveI : q.IsPrime := Ideal.comap_isPrime _ _
    have hmemq : ∀ b : Rα i, b ∈ q ↔ S.residueEval (((b : S.valuationRingScaledHenselization M)) : E) = 0 := fun _ => Iff.rfl
    haveI hlocq : IsLocalization.AtPrime (R' i) q := by
      refine isLocalizationAtPrime_of_injective_of_fractions q (fun x y h => ?_) (fun b hb => ?_) (fun z => ?_)
      · have := congrArg (fun w : R' i => ((w : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E)) h
        exact Subtype.ext (Subtype.ext this)
      · have h0 : S.residueEval ((b : S.valuationRingScaledHenselization M) : E) ≠ 0 := fun h => hb ((hmemq b).2 h)
        have hbne : ((b : S.valuationRingScaledHenselization M) : E) ≠ 0 := by intro e; rw [e, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStdRg hS] at h0; exact h0 rfl
        have hQ : ((b : S.valuationRingScaledHenselization M) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel :=
          inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hAO (le_localizationAt_Pn_of_isStdRg hS _ (b : S.valuationRingScaledHenselization M).2) h0
        have hX : ((b : S.valuationRingScaledHenselization M) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel :=
          inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (hRkO i) (le_localizationAt_Pn_of_isStdRg hS _ ⟨(b : S.valuationRingScaledHenselization M).2, b.2⟩) h0
        exact IsUnit.of_mul_eq_one (⟨⟨_, hQ⟩, hX⟩ : R' i) (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hbne)))
      · obtain ⟨a, ⟨haA, haR⟩, b, ⟨hbA, hbR⟩, hb0, e⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS (hRkO i) z.2
        have hbne : b ≠ 0 := by intro e; rw [e, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStdRg hS] at hb0; exact hb0 rfl
        refine ⟨⟨⟨a, haA⟩, haR⟩, ⟨⟨b, hbA⟩, hbR⟩, fun h => hb0 ((hmemq _).1 h), ?_⟩
        apply Subtype.ext; apply Subtype.ext
        show ((z : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E) * b = a
        rw [e, div_mul_cancel₀ _ hbne]
    have e1 : Algebra.EssentiallyEtale (Rα i) (R' i) := Curves.LocalToGlobal.essentiallyEtale_of_isLocalization_atPrime q
    letI alg2 : Algebra Cl (R' i) := (f.comp (algebraMap Cl (Rα i))).toAlgebra
    have tow := @IsScalarTower.of_algebraMap_eq Cl (Rα i) (R' i) _ _ _ _ alg1 alg2 (fun _ => rfl)
    have e2 : Algebra.EssentiallyEtale Cl (R' i) :=
      @Algebra.essentiallyEtaleTrans Cl (Rα i) (R' i) _ _ _ _ alg1 alg2 tow (hR i).2 e1
    letI alg3 : Algebra Cl (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) :=
      (Subalgebra.inclusion (localizationAtPw_le_localizationAt_adjoin_coefficientFieldAndParams hS hM)).toRingHom.toAlgebra
    let P := Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel
    let B := R' i
    letI : CommRing B := B.toCommRing
    let algPB : Algebra P B := B.algebra
    letI : @IsScalarTower Cl P B alg3.toSMul algPB.toSMul alg2.toSMul :=
      @IsScalarTower.of_algebraMap_eq Cl P B Cl.toCommSemiring P.toCommSemiring B.toSemiring
        alg3 algPB alg2 (fun _ => Subtype.ext (Subtype.ext rfl))
    haveI : IsNoetherianRing (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) := isNoetherianRing_localizationAt_adjoin_coefficientFieldAndParams_Pn hS
    haveI hlocP : IsLocalization.AtPrime (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (evKernelIdeal hS Cl hClO) :=
      isLocalizationAtPrime_evKernelIdeal_of_between hS hClO (localizationAtPw_le_localizationAt_adjoin_coefficientFieldAndParams hS hM) (localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_localizationAtPw hS hM)
        (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoin_coefficientFieldAndParams_le_Osh_of_isStdRg hS) (localizationAtPw_le_localizationAt_adjoin_coefficientFieldAndParams hS hM hb) h0)
    haveI : Algebra.FormallyEtale Cl (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) :=
      Algebra.FormallyEtale.of_isLocalization (evKernelIdeal hS Cl hClO).primeCompl
    exact Curves.LocalToGlobal.essentiallyEtale_of_formallyUnramified_base (A := Cl) e2

end Foliation.CodimOne.CurvesInputs

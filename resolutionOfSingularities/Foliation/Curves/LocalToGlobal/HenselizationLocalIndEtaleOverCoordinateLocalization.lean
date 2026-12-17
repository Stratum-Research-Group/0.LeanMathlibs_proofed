import Foliation.Curves.LocalToGlobal.LocalizationAtKerEv
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

set_option linter.style.haveILetI false

universe u

open Polynomial IsLocalRing

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_Osh (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM)) ≤ S.strictHenselization :=
  (localizationAtPw_le_Oc hS _).trans (Curves.LocalToGlobal.StrictHenselianSetting.Oc_le_Osh hS)

theorem _root_.Foliation.Curves.LocalToGlobal.mem_localizationAtPw_adjoin_Ov_omega_of_mem_generators (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {x : E}
    (hx : x ∈ S.valuationRingLift ∪ Set.range (S.scaledParam M)) :
    x ∈ localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM)) :=
  le_localizationAtPw hS _ (Algebra.subset_adjoin hx)

theorem _root_.Foliation.Curves.LocalToGlobal.liftFieldAlgClosure_subset_localizationAt_localizationAtPw_adjoin_Ov_omega (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.liftFieldAlgClosure ⊆ Curves.LocalToGlobal.localizationAt (localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM)))
      S.residueEvalKernel := by
  intro f hf
  by_cases h1 : ‖S.residueEval f‖ ≤ 1
  · exact le_localizationAt hS _ (Curves.LocalToGlobal.mem_localizationAtPw_adjoin_Ov_omega_of_mem_generators hS hM (Or.inl ⟨hf, hS.residueEval_mem f hf.1, h1⟩))
  · push_neg at h1
    have h0 : S.residueEval f ≠ 0 := by intro e; rw [e, norm_zero] at h1; linarith
    have hfi : f⁻¹ ∈ S.liftFieldAlgClosure := (FTaField hS).inv_mem hf
    have hevi := residueEval_inv_of_mem_strictHenselization hS hf.1 h0
    have hOv : f⁻¹ ∈ S.valuationRingLift := by
      refine ⟨hfi, ?_, ?_⟩
      · rw [hevi]; exact (algClosureInCompletion S.residueField).inv_mem (hS.residueEval_mem f hf.1)
      · rw [hevi, norm_inv]; exact inv_le_one_of_one_le₀ h1.le
    have hne : S.residueEval f⁻¹ ≠ 0 := by rw [hevi]; exact inv_ne_zero h0
    have := inv_mem_localizationAt hS (Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_Osh hS hM) (le_localizationAt hS _ (Curves.LocalToGlobal.mem_localizationAtPw_adjoin_Ov_omega_of_mem_generators hS hM (Or.inl hOv))) hne
    rwa [inv_inv] at this

theorem _root_.Foliation.Curves.LocalToGlobal.localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_localizationAtPw_adjoin_Ov_omega (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤
      Curves.LocalToGlobal.localizationAt (localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM))) S.residueEvalKernel := by
  have hD : Algebra.adjoin k S.coefficientFieldAndParams ≤
      Curves.LocalToGlobal.localizationAt (localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM))) S.residueEvalKernel := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact Curves.LocalToGlobal.liftFieldAlgClosure_subset_localizationAt_localizationAtPw_adjoin_Ov_omega hS hM hx
    · obtain ⟨hXF, -, hX0, -⟩ := X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow hS (hM i)
      have e : S.regularParams i = S.scaledParam M i * S.liftedMonomial (M i) := by
        unfold scaledParam; rw [div_mul_cancel₀ _ hX0]
      rw [e]
      exact Subalgebra.mul_mem _ (le_localizationAt hS _ (Curves.LocalToGlobal.mem_localizationAtPw_adjoin_Ov_omega_of_mem_generators hS hM (Or.inr ⟨i, rfl⟩))) (Curves.LocalToGlobal.liftFieldAlgClosure_subset_localizationAt_localizationAtPw_adjoin_Ov_omega hS hM hXF)
  apply Algebra.adjoin_le
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hD ha) (inv_mem_localizationAt hS (Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_Osh hS hM) (hD hb) hbP)

theorem _root_.Foliation.Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_localizationAt_adjoin_coefficientFieldAndParams (hS : S.IsStandard) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM)) ≤
      Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel := by
  have hDO := adjoin_coefficientFieldAndParams_le_Osh hS
  have hB : Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M)) ≤ Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact le_localizationAt hS _ (Algebra.subset_adjoin (Or.inl hx.1))
    · obtain ⟨hXF, -, -, -⟩ := X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow hS (hM i)
      show S.regularParams i / S.liftedMonomial (M i) ∈ _
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt hS _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
        (le_localizationAt hS _ (Algebra.subset_adjoin (Or.inl ((FTaField hS).inv_mem hXF))))
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  have hb1 := norm_eq_one_of_not_Pw hS (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM) hb) hbP
  have hb0 : S.residueEval b ≠ 0 := by intro e; rw [e, norm_zero] at hb1; exact zero_ne_one hb1
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hB ha) (inv_mem_localizationAt hS hDO (hB hb) hb0)

end Foliation.CodimOne.CurvesInputs

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.localIndEtale_localizationAt_valuationRingScaledHenselization_over_localizationAt_adjoin_coefficientFieldAndParams (hS : S.IsStandard) (hReg : Curves.LocalToGlobal.RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) :
    ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
      ∀ hle : Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel,
        @Algebra.LocalIndEtale (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  intro M hM hle
  have hC := Ov_union_range_omega_subset_Oc hS hM
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (Ov_omega_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt hS hM).2.1.trans (Curves.LocalToGlobal.StrictHenselianSetting.Oc_le_Osh hS)
  have hClO := Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_Osh hS hM
  have hClA : localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS hC) ≤ S.valuationRingScaledHenselization M :=
    localizationAtPw_adjoin_le_henselizationIn hS hC
  have hInd := Curves.LocalToGlobal.henselizationIn_localIndEtale_localizationAtPw hS hEx hC (localizationAtPw_valuationRingLiftAdjoinScaledParams_isIntegrallyClosed hS hReg hM)
  letI algCA : Algebra (localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS hC)) (S.valuationRingScaledHenselization M) :=
    Curves.LocalToGlobal.algebraLocalizationToHenselization hS hC
  have hInd' : @Algebra.LocalIndEtale (localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS hC))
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
        ⟨_, (Rα i).algebraMap_mem (algebraMap k (localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M)))
          (adjoin_le_Oc hS hC)) c)⟩ }
  have hRkA : ∀ i, Rk i ≤ S.valuationRingScaledHenselization M := fun i _ ⟨h, _⟩ => h
  have hRkO : ∀ i, Rk i ≤ S.strictHenselization := fun i => (hRkA i).trans hAO
  have hClRk : ∀ i, localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS hC) ≤ Rk i :=
    fun i c hc => ⟨hClA hc, (Rα i).algebraMap_mem ⟨c, hc⟩⟩
  have hRkmono : ∀ i j, Rα i ≤ Rα j → Rk i ≤ Rk j := fun i j hij x ⟨h, hx⟩ => ⟨h, hij hx⟩
  have hPX : ∀ i, Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel :=
    fun i => (Curves.LocalToGlobal.localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_localizationAtPw_adjoin_Ov_omega hS hM).trans (Curves.LocalToGlobal.localizationAt_mono (hClRk i) _)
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
  have hQO : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel ≤ S.strictHenselization := localizationAt_le_Osh hS hAO
  refine ⟨⟨fun p hu => ?_⟩, ι, R', fun i j => ?_, fun z => ?_, fun i => ⟨⟨fun x hu => ?_⟩, ?_⟩⟩
  ·
    have h0 : S.residueEval p ≠ 0 := Curves.LocalToGlobal.ev_ne_zero_of_isUnit_of_le_Osh hS hQO _ hu
    have hpne : (p : E) ≠ 0 := by intro e; rw [e, ev_map_zero hS] at h0; exact h0 rfl
    exact IsUnit.of_mul_eq_one (⟨(p : E)⁻¹, inv_mem_localizationAt hS (adjoin_coefficientFieldAndParams_le_Osh hS) p.2 h0⟩ : Curves.LocalToGlobal.localizationAt _ _)
      (Subtype.ext (mul_inv_cancel₀ hpne))
  ·
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, fun z hz => Curves.LocalToGlobal.localizationAt_mono (hRkmono i l hil) _ hz, fun z hz => Curves.LocalToGlobal.localizationAt_mono (hRkmono j l hjl) _ hz⟩
  ·
    obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_div_of_mem_localizationAt hS hAO z.2
    obtain ⟨i, hi⟩ := hcov ⟨a, ha⟩
    obtain ⟨j, hj⟩ := hcov ⟨b, hb⟩
    obtain ⟨l, hil, hjl⟩ := hdir i j
    refine ⟨l, ?_⟩
    show (z : E) ∈ Curves.LocalToGlobal.localizationAt (Rk l) S.residueEvalKernel
    rw [e]
    exact div_mem_localizationAt ⟨ha, hil hi⟩ ⟨hb, hjl hj⟩ hb0
  ·
    have h0 : S.residueEval ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E) ≠ 0 := Curves.LocalToGlobal.ev_ne_zero_of_isUnit_of_le_Osh hS hQO _ hu
    have hxne : ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E) ≠ 0 := by
      intro e; rw [e, ev_map_zero hS] at h0; exact h0 rfl
    have hQ : ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel :=
      inv_mem_localizationAt hS hAO (x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel).2 h0
    have hX : ((x : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel :=
      inv_mem_localizationAt hS (hRkO i) x.2 h0
    exact IsUnit.of_mul_eq_one (⟨⟨_, hQ⟩, hX⟩ : R' i) (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hxne)))
  ·
    let Cl := localizationAtPw hS (Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS hC)
    let f : Rα i →+* R' i :=
      { toFun := fun x => ⟨⟨((x : S.valuationRingScaledHenselization M) : E), le_localizationAt hS _ (x : S.valuationRingScaledHenselization M).2⟩,
          le_localizationAt hS (Rk i) ⟨(x : S.valuationRingScaledHenselization M).2, x.2⟩⟩
        map_one' := Subtype.ext (Subtype.ext (by simp only [OneMemClass.coe_one]))
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext (by simp only [MulMemClass.coe_mul]))
        map_zero' := Subtype.ext (Subtype.ext (by simp only [ZeroMemClass.coe_zero]))
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (by simp only [AddMemClass.coe_add])) }
    letI alg1 : Algebra (Rα i) (R' i) := f.toAlgebra
    let q : Ideal (Rα i) := (Curves.LocalToGlobal.kerEvPrime hS (S.valuationRingScaledHenselization M) hAO).comap ((Rα i).val.toRingHom)
    haveI : q.IsPrime := Ideal.comap_isPrime _ _
    have hmemq : ∀ b : Rα i, b ∈ q ↔ S.residueEval (((b : S.valuationRingScaledHenselization M)) : E) = 0 := fun _ => Iff.rfl
    haveI hlocq : IsLocalization.AtPrime (R' i) q := by
      refine Curves.LocalToGlobal.isLocalization_atPrime_of_units_of_fractions q (fun x y h => ?_) (fun b hb => ?_) (fun z => ?_)
      · have := congrArg (fun w : R' i => ((w : Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) : E)) h
        exact Subtype.ext (Subtype.ext this)
      · have h0 : S.residueEval ((b : S.valuationRingScaledHenselization M) : E) ≠ 0 := fun h => hb ((hmemq b).2 h)
        have hbne : ((b : S.valuationRingScaledHenselization M) : E) ≠ 0 := by intro e; rw [e, ev_map_zero hS] at h0; exact h0 rfl
        have hQ : ((b : S.valuationRingScaledHenselization M) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel :=
          inv_mem_localizationAt hS hAO (le_localizationAt hS _ (b : S.valuationRingScaledHenselization M).2) h0
        have hX : ((b : S.valuationRingScaledHenselization M) : E)⁻¹ ∈ Curves.LocalToGlobal.localizationAt (Rk i) S.residueEvalKernel :=
          inv_mem_localizationAt hS (hRkO i) (le_localizationAt hS _ ⟨(b : S.valuationRingScaledHenselization M).2, b.2⟩) h0
        exact IsUnit.of_mul_eq_one (⟨⟨_, hQ⟩, hX⟩ : R' i) (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hbne)))
      · obtain ⟨a, ⟨haA, haR⟩, b, ⟨hbA, hbR⟩, hb0, e⟩ := exists_div_of_mem_localizationAt hS (hRkO i) z.2
        have hbne : b ≠ 0 := by intro e; rw [e, ev_map_zero hS] at hb0; exact hb0 rfl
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
      (Subalgebra.inclusion (Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_localizationAt_adjoin_coefficientFieldAndParams hS hM)).toRingHom.toAlgebra
    let P := Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel
    let B := R' i
    letI : CommRing B := B.toCommRing
    let algPB : Algebra P B := B.algebra
    letI : @IsScalarTower Cl P B alg3.toSMul algPB.toSMul alg2.toSMul :=
      @IsScalarTower.of_algebraMap_eq Cl P B Cl.toCommSemiring P.toCommSemiring B.toSemiring
        alg3 algPB alg2 (fun _ => Subtype.ext (Subtype.ext rfl))
    haveI : IsNoetherianRing (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) := Curves.LocalToGlobal.localizationAt_adjoin_coefficientFieldAndParams_Pn_isNoetherianRing hS
    haveI hlocP : IsLocalization.AtPrime (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (Curves.LocalToGlobal.kerEvPrime hS Cl hClO) :=
      Curves.LocalToGlobal.isLocalization_atPrime_kerEvPrime_of_between hS hClO (Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_localizationAt_adjoin_coefficientFieldAndParams hS hM) (Curves.LocalToGlobal.localizationAt_adjoin_coefficientFieldAndParams_le_localizationAt_localizationAtPw_adjoin_Ov_omega hS hM)
        (fun b hb h0 => inv_mem_localizationAt hS (adjoin_coefficientFieldAndParams_le_Osh hS) (Curves.LocalToGlobal.localizationAtPw_adjoin_Ov_omega_le_localizationAt_adjoin_coefficientFieldAndParams hS hM hb) h0)
    haveI : Algebra.FormallyEtale Cl (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) :=
      Algebra.FormallyEtale.of_isLocalization (Curves.LocalToGlobal.kerEvPrime hS Cl hClO).primeCompl
    exact Curves.LocalToGlobal.essentiallyEtale_of_formallyUnramified_base (A := Cl) e2

end Foliation.CodimOne.CurvesInputs

import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem exists_mem_aeval_sub_aeval_eq_sub_mul_ringPart {I H : Subalgebra k E} (hIH : I ≤ H) (P : Polynomial I) {x y : E} (hx : x ∈ H)
    (hy : y ∈ H) : ∃ d ∈ H, aeval x P - aeval y P = (x - y) * d := by
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (⟨x, hx⟩ : H) ⟨y, hy⟩ (P.map (Subalgebra.inclusion hIH : I →+* H))
  refine ⟨d, d.2, ?_⟩
  have := congrArg Subtype.val hd
  rw [Subalgebra.coe_sub, coe_eval_map_inclusion_eq_aeval', coe_eval_map_inclusion_eq_aeval', Subalgebra.coe_mul, Subalgebra.coe_sub] at this
  exact this

theorem aeval_mem_subalgebra_of_le_ringPart {I H : Subalgebra k E} (hIH : I ≤ H) (P : Polynomial I) {x : E} (hx : x ∈ H) :
    aeval x P ∈ H := by
  rw [← coe_eval_map_inclusion_eq_aeval' hIH P ⟨x, hx⟩]; exact Subtype.property _

theorem ev_aeval_eq_of_ev_eq_of_isStdRg (hS : S.IsStandardRings) {I H : Subalgebra k E} (hIH : I ≤ H) (hHO : H ≤ S.strictHenselization)
    (P : Polynomial I) {x y : E} (hx : x ∈ H) (hy : y ∈ H) (hxy : S.residueEval x = S.residueEval y) :
    S.residueEval (aeval x P) = S.residueEval (aeval y P) := by
  obtain ⟨d, hd, he⟩ := exists_mem_aeval_sub_aeval_eq_sub_mul_ringPart hIH P hx hy
  have h1 := ev_sub_of_isStdRg hS (hHO (aeval_mem_subalgebra_of_le_ringPart hIH P hx)) (hHO (aeval_mem_subalgebra_of_le_ringPart hIH P hy))
  rw [he, hS.residueEval_mul _ (S.strictHenselization.sub_mem (hHO hx) (hHO hy)) _ (hHO hd), ev_sub_of_isStdRg hS (hHO hx) (hHO hy), hxy,
    sub_self, zero_mul] at h1
  exact (sub_eq_zero.1 h1.symm)

theorem norm_ev_aeval_sub_aeval_lt_one_of_isStdRg (hS : S.IsStandardRings) {I H : Subalgebra k E} (hIH : I ≤ H) (hHO : H ≤ S.valuationRingPreimage)
    (P : Polynomial I) {x y : E} (hx : x ∈ H) (hy : y ∈ H) (hxy : ‖S.residueEval (x - y)‖ < 1) :
    ‖S.residueEval (aeval x P - aeval y P)‖ < 1 := by
  have hO : H ≤ S.strictHenselization := hHO.trans (oc_le_strictHensel_of_isStdRg hS)
  obtain ⟨d, hd, he⟩ := exists_mem_aeval_sub_aeval_eq_sub_mul_ringPart hIH P hx hy
  rw [he, hS.residueEval_mul _ (S.strictHenselization.sub_mem (hO hx) (hO hy)) _ (hO hd), norm_mul]
  calc ‖S.residueEval (x - y)‖ * ‖S.residueEval d‖ ≤ ‖S.residueEval (x - y)‖ * 1 :=
        mul_le_mul_of_nonneg_left ((mem_Oc_iff_of_isStdRg hS).1 (hHO hd)).2 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hxy

noncomputable def ovAddOmegaIdealSubalgebra_of_IsStandardRings (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : Subalgebra k E where
  carrier := {h | ∃ hK : h ∈ S.valuationRingScaledHenselization M, ∃ c ∈ S.valuationRingLift, ∃ hc : c ∈ S.valuationRingScaledHenselization M,
    (⟨h, hK⟩ - ⟨c, hc⟩ : S.valuationRingScaledHenselization M) ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M}
  mul_mem' {a b} ha hb := by
    obtain ⟨haK, c1, hc1, hc1K, h1⟩ := ha
    obtain ⟨hbK, c2, hc2, hc2K, h2⟩ := hb
    refine ⟨(S.valuationRingScaledHenselization M).mul_mem haK hbK, c1 * c2, (ovSubalgebra_of_isStdRg hS).mul_mem hc1 hc2, (S.valuationRingScaledHenselization M).mul_mem hc1K hc2K, ?_⟩
    have e : (⟨a * b, (S.valuationRingScaledHenselization M).mul_mem haK hbK⟩ : S.valuationRingScaledHenselization M) - ⟨c1 * c2, (S.valuationRingScaledHenselization M).mul_mem hc1K hc2K⟩ =
        (⟨a, haK⟩ - ⟨c1, hc1K⟩) * ⟨b, hbK⟩ + ⟨c1, hc1K⟩ * (⟨b, hbK⟩ - ⟨c2, hc2K⟩) := by
      rw [show (⟨a * b, (S.valuationRingScaledHenselization M).mul_mem haK hbK⟩ : S.valuationRingScaledHenselization M) = ⟨a, haK⟩ * ⟨b, hbK⟩ from rfl,
        show (⟨c1 * c2, (S.valuationRingScaledHenselization M).mul_mem hc1K hc2K⟩ : S.valuationRingScaledHenselization M) = ⟨c1, hc1K⟩ * ⟨c2, hc2K⟩ from rfl]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)
  add_mem' {a b} ha hb := by
    obtain ⟨haK, c1, hc1, hc1K, h1⟩ := ha
    obtain ⟨hbK, c2, hc2, hc2K, h2⟩ := hb
    refine ⟨(S.valuationRingScaledHenselization M).add_mem haK hbK, c1 + c2, (ovSubalgebra_of_isStdRg hS).add_mem hc1 hc2, (S.valuationRingScaledHenselization M).add_mem hc1K hc2K, ?_⟩
    have e : (⟨a + b, (S.valuationRingScaledHenselization M).add_mem haK hbK⟩ : S.valuationRingScaledHenselization M) - ⟨c1 + c2, (S.valuationRingScaledHenselization M).add_mem hc1K hc2K⟩ =
        (⟨a, haK⟩ - ⟨c1, hc1K⟩) + (⟨b, hbK⟩ - ⟨c2, hc2K⟩) := by
      rw [show (⟨a + b, (S.valuationRingScaledHenselization M).add_mem haK hbK⟩ : S.valuationRingScaledHenselization M) = ⟨a, haK⟩ + ⟨b, hbK⟩ from rfl,
        show (⟨c1 + c2, (S.valuationRingScaledHenselization M).add_mem hc1K hc2K⟩ : S.valuationRingScaledHenselization M) = ⟨c1, hc1K⟩ + ⟨c2, hc2K⟩ from rfl]
      ring
    rw [e]
    exact Ideal.add_mem _ h1 h2
  algebraMap_mem' r := by
    refine ⟨(S.valuationRingScaledHenselization M).algebraMap_mem r, algebraMap k E r, (ovSubalgebra_of_isStdRg hS).algebraMap_mem r,
      (S.valuationRingScaledHenselization M).algebraMap_mem r, ?_⟩
    rw [sub_self]; exact Ideal.zero_mem _

theorem ovAddOmIdealSubalgebra_le_valuationRingScaledHenselization_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM ≤ S.valuationRingScaledHenselization M := fun _ h => h.1

theorem Ov_union_range_omega_subset_ovAddOmIdealSubalgebra_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.valuationRingLift ∪ Set.range (S.scaledParam M) ⊆ ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM := by
  have hC := (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).1
  rintro x (hx | ⟨i, rfl⟩)
  · exact ⟨hC (Or.inl hx), x, hx, hC (Or.inl hx), by rw [sub_self]; exact Ideal.zero_mem _⟩
  · refine ⟨hC (Or.inr ⟨i, rfl⟩), 0, (ovSubalgebra_of_isStdRg hS).zero_mem, (S.valuationRingScaledHenselization M).zero_mem, ?_⟩
    have : (⟨S.scaledParam M i, hC (Or.inr ⟨i, rfl⟩)⟩ : S.valuationRingScaledHenselization M) - ⟨0, (S.valuationRingScaledHenselization M).zero_mem⟩ =
        ⟨S.scaledParam M i, hC (Or.inr ⟨i, rfl⟩)⟩ := by
      rw [show (⟨0, (S.valuationRingScaledHenselization M).zero_mem⟩ : S.valuationRingScaledHenselization M) = 0 from rfl, sub_zero]
    rw [this]
    exact Ideal.subset_span ⟨i, rfl⟩

theorem ev_eq_of_sub_mem_scaledParamIdeal_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {h c : E}
    (hK : h ∈ S.valuationRingScaledHenselization M) (hc : c ∈ S.valuationRingScaledHenselization M) (hI : (⟨h, hK⟩ - ⟨c, hc⟩ : S.valuationRingScaledHenselization M) ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M) :
    S.residueEval c = S.residueEval h := by
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1.trans (oc_le_strictHensel_of_isStdRg hS)
  have := ev_eq_zero_of_mem_scaledParamIdeal_of_isStdRg hS hM hAO hI
  rw [Subalgebra.coe_sub, ev_sub_of_isStdRg hS (hAO hK) (hAO hc), sub_eq_zero] at this
  exact this.symm

theorem isHenselianLocalAt_ovAddOmIdealSubalgebra_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsHenselianLocalAt (ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM) S.positiveValuationSet := by
  obtain ⟨hC, hAOc, hAH⟩ := generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := hAOc.trans (oc_le_strictHensel_of_isStdRg hS)
  have hAD := isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg hS hAO hAH
  have hJA := ovAddOmIdealSubalgebra_le_valuationRingScaledHenselization_of_isStdRg hS hM
  refine isHenselianLocalAt_of_isLocalInNormBall_of_isStdRg hS ⟨hJA.trans hAOc, ?_⟩ ?_
  · intro h hh h1
    obtain ⟨hK, c, hc, hcK, hI⟩ := hh
    have hhi : h⁻¹ ∈ S.valuationRingScaledHenselization M := hAD.2 h hK h1
    have hevc := ev_eq_of_sub_mem_scaledParamIdeal_of_isStdRg hS hM hK hcK hI
    have hc1 : ‖S.residueEval c‖ = 1 := by rw [hevc]; exact h1
    have hci : c⁻¹ ∈ S.valuationRingLift := inv_mem_Ov_of_norm_ev_eq_one_of_isStdRg hS hc hc1
    have hciK : c⁻¹ ∈ S.valuationRingScaledHenselization M := hC (Or.inl hci)
    have hh0 : h ≠ 0 := by intro e; rw [e, ev_zero_of_isStdRg hS, norm_zero] at h1; exact zero_ne_one h1
    have hc0 : c ≠ 0 := by intro e; rw [e, ev_zero_of_isStdRg hS, norm_zero] at hc1; exact zero_ne_one hc1
    refine ⟨hhi, c⁻¹, hci, hciK, ?_⟩
    have e : (⟨h⁻¹, hhi⟩ : S.valuationRingScaledHenselization M) - ⟨c⁻¹, hciK⟩ =
        (⟨h, hK⟩ - ⟨c, hcK⟩) * (-(⟨h⁻¹, hhi⟩ * ⟨c⁻¹, hciK⟩)) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_neg]
      field_simp
      ring
    rw [e]
    exact Ideal.mul_mem_right _ _ hI
  · intro f hf a0 h1 h2
    obtain ⟨a, haA, hra, hsa⟩ := exists_root_of_isHenselianLocalAt_of_isStdRg hS hJA hAO hAH f hf a0 h1 h2
    have haOc := (mem_Oc_iff_of_isStdRg hS).1 (hAOc haA)
    obtain ⟨hcF, hevc⟩ := up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS (hS.residueEval_mem a haOc.1)
    set c := S.residueEvalInv (S.residueEval a) with hcdef
    have hcOv : c ∈ S.valuationRingLift := ⟨hcF, by rw [hevc]; exact ⟨hS.residueEval_mem a haOc.1, haOc.2⟩⟩
    have hcA : c ∈ S.valuationRingScaledHenselization M := hC (Or.inl hcOv)
    have hcJ : c ∈ ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM := Ov_union_range_omega_subset_ovAddOmIdealSubalgebra_of_isStdRg hS hM (Or.inl hcOv)

    have hfcJ : aeval c f ∈ ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM := by
      rw [← coe_eval_eq_aeval' f ⟨c, hcJ⟩]; exact Subtype.property _
    have hevfc : S.residueEval (aeval c f) = 0 := by
      rw [ev_aeval_eq_of_ev_eq_of_isStdRg hS hJA hAO f hcA haA hevc, hra, ev_zero_of_isStdRg hS]
    obtain ⟨hfcK, c', hc', hc'K, hI'⟩ := hfcJ
    have hc'0 : c' = 0 := by
      by_contra hne
      have := ev_eq_of_sub_mem_scaledParamIdeal_of_isStdRg hS hM hfcK hc'K hI'
      rw [hevfc] at this
      exact ev_ne_zero_of_mem_liftFieldAlgClosure_of_isStdRg hS hc'.1 hne this
    have hfcI : (⟨aeval c f, hfcK⟩ : S.valuationRingScaledHenselization M) ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M := by
      have : (⟨c', hc'K⟩ : S.valuationRingScaledHenselization M) = 0 := Subtype.ext hc'0
      rw [this, sub_zero] at hI'
      exact hI'

    set fA := f.map (Subalgebra.inclusion hJA : _ →+* S.valuationRingScaledHenselization M) with hfA
    set T := taylor (⟨c, hcA⟩ : S.valuationRingScaledHenselization M) fA with hT
    set δ : S.valuationRingScaledHenselization M := ⟨a, haA⟩ - ⟨c, hcA⟩ with hδ
    have hevδ : S.residueEval (δ : E) = 0 := by
      rw [hδ, Subalgebra.coe_sub, ev_sub_of_isStdRg hS (hAO haA) (hAO hcA), hevc, sub_self]
    have hTδ : T.eval δ = 0 := by
      rw [hT, taylor_eval, hδ, sub_add_cancel]
      apply Subtype.ext
      rw [coe_eval_map_inclusion_eq_aeval', ZeroMemClass.coe_zero]; exact hra
    have hT0 : T.coeff 0 = ⟨aeval c f, hfcK⟩ := by
      rw [hT, taylor_coeff_zero]; apply Subtype.ext; rw [coe_eval_map_inclusion_eq_aeval']
    have hsplit := congrArg (Polynomial.eval δ) (divX_mul_X_add T)
    rw [eval_add, eval_mul, eval_X, eval_C, hTδ] at hsplit
    set u := T.divX.eval δ with hu
    have hsplit2 := congrArg (Polynomial.eval δ) (divX_mul_X_add T.divX)
    rw [eval_add, eval_mul, eval_X, eval_C, ← hu, coeff_divX, zero_add] at hsplit2
    have hevu : S.residueEval (u : E) = S.residueEval ((T.coeff 1 : S.valuationRingScaledHenselization M) : E) := by
      have e : (u : E) = ((T.divX.divX.eval δ : S.valuationRingScaledHenselization M) : E) * δ + ((T.coeff 1 : S.valuationRingScaledHenselization M) : E) := by
        rw [← hsplit2]; simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      rw [e, hS.residueEval_add _ (S.strictHenselization.mul_mem (hAO (T.divX.divX.eval δ).2) (hAO δ.2)) _ (hAO (T.coeff 1).2),
        hS.residueEval_mul _ (hAO (T.divX.divX.eval δ).2) _ (hAO δ.2), hevδ, mul_zero, zero_add]
    have hT1 : ((T.coeff 1 : S.valuationRingScaledHenselization M) : E) = aeval c (derivative f) := by
      rw [hT, taylor_coeff_one, hfA, derivative_map, coe_eval_map_inclusion_eq_aeval']
    have hnorm1 : ‖S.residueEval (aeval a (derivative f))‖ = 1 := by
      have hd := norm_ev_aeval_sub_aeval_lt_one_of_isStdRg hS hJA hAOc (derivative f) haA (hJA a0.2) hsa
      have h2' : ‖S.residueEval (aeval ((a0 : ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM) : E) (derivative f))‖ = 1 := by
        rw [← coe_eval_eq_aeval']; exact h2
      have e : aeval a (derivative f) = aeval ((a0 : ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM) : E) (derivative f) +
          (aeval a (derivative f) - aeval ((a0 : ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM) : E) (derivative f)) := (add_sub_cancel _ _).symm
      rw [e, hS.residueEval_add _ (hAO (aeval_mem_subalgebra_of_le_ringPart hJA _ (hJA a0.2))) _
        (S.strictHenselization.sub_mem (hAO (aeval_mem_subalgebra_of_le_ringPart hJA _ haA)) (hAO (aeval_mem_subalgebra_of_le_ringPart hJA _ (hJA a0.2)))),
        ultrametric_norm_add_eq_left (by rw [h2']; exact hd), h2']
    have hu1 : ‖S.residueEval (u : E)‖ = 1 := by
      rw [hevu, hT1, ev_aeval_eq_of_ev_eq_of_isStdRg hS hJA hAO (derivative f) hcA haA hevc]; exact hnorm1
    have hui : (u : E)⁻¹ ∈ S.valuationRingScaledHenselization M := hAD.2 _ u.2 hu1
    have hu0 : (u : E) ≠ 0 := by intro e; rw [e, ev_zero_of_isStdRg hS, norm_zero] at hu1; exact zero_ne_one hu1
    have hδI : δ ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M := by
      have e : δ = T.coeff 0 * (-⟨(u : E)⁻¹, hui⟩) := by
        apply Subtype.ext
        have h3 : (u : E) * δ + ((T.coeff 0 : S.valuationRingScaledHenselization M) : E) = 0 := by
          have := congrArg Subtype.val hsplit
          simpa [Subalgebra.coe_add, Subalgebra.coe_mul] using this
        simp only [Subalgebra.coe_mul, Subalgebra.coe_neg]
        field_simp
        linear_combination h3
      rw [e, hT0]
      exact Ideal.mul_mem_right _ _ hfcI
    refine ⟨⟨a, haA, c, hcOv, hcA, hδI⟩, ?_, ?_⟩
    · apply Subtype.ext
      rw [coe_eval_eq_aeval', ZeroMemClass.coe_zero]; exact hra
    · exact hsa

theorem valuationRingScaledHenselization_le_ovAddOmIdealSubalgebra_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.valuationRingScaledHenselization M ≤ ovAddOmegaIdealSubalgebra_of_IsStandardRings hS hM :=
  sInf_le ⟨(ovAddOmIdealSubalgebra_le_valuationRingScaledHenselization_of_isStdRg hS hM).trans ((generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1.trans (oc_le_strictHensel_of_isStdRg hS)), Ov_union_range_omega_subset_ovAddOmIdealSubalgebra_of_isStdRg hS hM,
    isHenselianLocalAt_ovAddOmIdealSubalgebra_of_isStdRg hS hM⟩

theorem mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (h : S.valuationRingScaledHenselization M) :
    h ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M ↔ S.residueEval h = 0 := by
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1.trans (oc_le_strictHensel_of_isStdRg hS)
  refine ⟨fun hI => ev_eq_zero_of_mem_scaledParamIdeal_of_isStdRg hS hM hAO hI, fun h0 => ?_⟩
  obtain ⟨hK, c, hc, hcK, hI⟩ := valuationRingScaledHenselization_le_ovAddOmIdealSubalgebra_of_isStdRg hS hM h.2
  have hevc := ev_eq_of_sub_mem_scaledParamIdeal_of_isStdRg hS hM hK hcK hI
  rw [h0] at hevc
  have hc0 : c = 0 := by
    by_contra hne; exact ev_ne_zero_of_mem_liftFieldAlgClosure_of_isStdRg hS hc.1 hne hevc
  have : (⟨c, hcK⟩ : S.valuationRingScaledHenselization M) = 0 := Subtype.ext hc0
  rw [this, sub_zero] at hI
  exact hI

theorem scaledParamIdeal_valuationRingScaledHenselization_isPrime_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    (S.scaledParamIdeal (S.valuationRingScaledHenselization M) M).IsPrime := by
  have hAO : S.valuationRingScaledHenselization M ≤ S.strictHenselization := (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1.trans (oc_le_strictHensel_of_isStdRg hS)
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · intro htop
    have h1 : (1 : S.valuationRingScaledHenselization M) ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M := htop ▸ Submodule.mem_top
    rw [mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero_of_isStdRg hS hM, Subalgebra.coe_one, ev_one_of_isStdRg hS] at h1
    exact one_ne_zero h1
  · rw [mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero_of_isStdRg hS hM, Subalgebra.coe_mul, hS.residueEval_mul _ (hAO x.2) _ (hAO y.2)] at hxy
    rcases mul_eq_zero.1 hxy with h | h
    · exact Or.inl ((mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero_of_isStdRg hS hM x).2 h)
    · exact Or.inr ((mem_scaledParamIdeal_valuationRingScaledHenselization_iff_ev_eq_zero_of_isStdRg hS hM y).2 h)

theorem ev_mem_normLeOneIn_of_mem_valuationRingScaledHenselization_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∀ h ∈ S.valuationRingScaledHenselization M, S.residueEval h ∈ normLeOneIn (algClosureInCompletion S.residueField) := fun h hh => by
  have := (mem_Oc_iff_of_isStdRg hS).1 ((generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).2.1 hh)
  exact ⟨hS.residueEval_mem h this.1, this.2⟩

theorem exists_mem_valuationRingScaledHenselization_ev_eq_of_mem_normLeOneIn_of_isStdRg (hS : S.IsStandardRings) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∀ a ∈ normLeOneIn (algClosureInCompletion S.residueField), ∃ h ∈ S.valuationRingScaledHenselization M, S.residueEval h = a := fun a ha => by
  obtain ⟨h1, h2⟩ := up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS ha.1
  exact ⟨S.residueEvalInv a, (generators_subset_valuationRingScaledHenselization_le_Oc_isHenselianLocalAt_of_isStdRg hS hM).1 (Or.inl ⟨h1, by rw [h2]; exact ha⟩), h2⟩

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

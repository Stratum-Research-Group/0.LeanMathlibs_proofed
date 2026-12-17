import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartCriteria
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ToricMonomialization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

namespace DerivationValuationBounds
section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem valuation_derivation_le_of_le_on_centerRing (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} 
    (i : C.CoordinateIndex) (hR : ∀ (f : K), (f : Ω) ∈ C.R → w (d i f) ≤ w (f : Ω)) (f : K) : w (d i f) ≤ w (f : Ω) := by
  obtain ⟨g, hg, h, hh, h0, e⟩ := C.exists_eq_div f.2
  set gK : K := ⟨g, C.mem_of_mem_centerRing hg⟩
  set hK : K := ⟨h, C.mem_of_mem_centerRing hh⟩
  have hfe : f * hK = gK := Subtype.ext (by
    change (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have key : (h : Ω) * d i f = d i gK - (f : Ω) * d i hK := by
    rw [← hfe, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    ring
  have h1 := hR gK hg
  have h2 := hR hK hh
  have hwh : 0 < w h := (Valuation.pos_iff w).2 h0
  have hgw : w g = w (f : Ω) * w h := by
    rw [← map_mul]; congr 1; rw [e, div_mul_cancel₀ _ h0]
  have hb : w h * w (d i f) ≤ w h * w (f : Ω) := by
    rw [← map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · calc w (d i gK) ≤ w g := h1
        _ = w h * w (f : Ω) := by rw [hgw, mul_comm]
    · rw [map_mul, mul_comm (w h)]
      exact mul_le_mul_of_nonneg_left h2 bot_le
  exact le_of_mul_le_mul_left hb hwh

theorem valuation_coords_le_logNormalizer (C : ValuationChart w K) (l : C.CoordinateIndex) : w (C.coords l) ≤ w (C.logNormalizer l) := by
  rcases l with m | l
  · exact le_rfl
  · change w (C.coords (Sum.inr l)) ≤ w 1
    rw [map_one]
    exact C.valuation_le_one (C.coords_mem _)

theorem valuation_logJacobian_eq_one (hD : ExistsUniqueDualDerivations k Ω w) (C C' : ValuationChart w K)
    (hR : ∀ d : C.CoordinateIndex → Derivation k K Ω, C.IsDualDerivations d → ∀ i (f : K), (f : Ω) ∈ C.R → w (d i f) ≤ w (f : Ω))
    (hle : C.IsDominatedBy C') (J : Ω) (hJ : C.IsLogJacobian C' J) : w J = 1 := by
  obtain ⟨e, d', τ, hd', hτ, rfl⟩ := hJ
  obtain ⟨d, hd⟩ := (hD K C).1
  have hτ' : τ = LogJacobian.coordInField C := funext fun i => Subtype.ext (hτ i)
  subst hτ'
  set A₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i j => d' (e j) (LogJacobian.coordInField C i) / C.logNormalizer i
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (LogJacobian.coordInField C' (e l)) / C'.logNormalizer (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A₀, B₀, Matrix.of_apply]
    have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((LogJacobian.coordInField C i : K) : Ω) = C.coords i) (d' (e j))
      (LogJacobian.coordInField C' (e l)) (C'.logNormalizer (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.logNormalizer_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hA : w A₀.det ≤ 1 := C'.valuation_le_one (det_mem_subalgebra _ _ fun i j => derivMatrix_entry_mem_centerRing hD C C' hle.centerRing_le hle.2 hd' i (e j))
  have hB : w B₀.det ≤ 1 := by
    have := valuation_det_le_pow_card (w := w) B₀ 1 fun i l => by
      show w (d i (LogJacobian.coordInField C' (e l)) / C'.logNormalizer (e l)) ≤ 1
      rw [map_div₀]
      have hn : 0 < w (C'.logNormalizer (e l)) := (Valuation.pos_iff w).2 (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.logNormalizer_ne_zero C' _)
      rw [div_le_one₀ hn]
      exact (valuation_derivation_le_of_le_on_centerRing C i (hR d hd i) _).trans (valuation_coords_le_logNormalizer C' (e l))
    simpa using this
  have h1 : w A₀.det * w B₀.det = 1 := by rw [← map_mul, hdet, map_one]
  apply le_antisymm hA
  by_contra hlt
  push Not at hlt
  have : w A₀.det * w B₀.det < 1 := by
    calc w A₀.det * w B₀.det ≤ w A₀.det := mul_le_of_le_one_right bot_le hB
      _ < 1 := hlt
  rw [h1] at this
  exact lt_irrefl _ this

def derivationBoundedSubring (D : Derivation k K Ω) : Subring Ω where
  carrier := {z | ∃ h : z ∈ K, w z ≤ 1 ∧ w (D ⟨z, h⟩) ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, a1, a2⟩ ⟨hb, b1, b2⟩
    refine ⟨K.mul_mem ha hb, by rw [map_mul]; exact mul_le_one' a1 b1, ?_⟩
    rw [show (⟨a * b, K.mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_one' a1 b2
    · exact mul_le_one' b1 a2
  one_mem' := ⟨K.one_mem, by rw [map_one], by
    rw [show (⟨1, K.one_mem⟩ : K) = 1 from rfl, Derivation.map_one_eq_zero, map_zero]; exact zero_le_one⟩
  add_mem' := by
    rintro a b ⟨ha, a1, a2⟩ ⟨hb, b1, b2⟩
    refine ⟨K.add_mem ha hb, (w.map_add _ _).trans (max_le a1 b1), ?_⟩
    rw [show (⟨a + b, K.add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
    exact (w.map_add _ _).trans (max_le a2 b2)
  zero_mem' := ⟨K.zero_mem, by rw [map_zero]; exact zero_le_one, by
    rw [show (⟨0, K.zero_mem⟩ : K) = 0 from rfl, map_zero, map_zero]; exact zero_le_one⟩
  neg_mem' := by
    rintro a ⟨ha, a1, a2⟩
    refine ⟨K.neg_mem ha, by rwa [Valuation.map_neg], ?_⟩
    rw [show (⟨-a, K.neg_mem ha⟩ : K) = -⟨a, ha⟩ from rfl, map_neg, Valuation.map_neg]; exact a2
end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω}

theorem valuation_dualDerivation_le_of_mem_centerRing [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ho : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsNormSurjective Ω) (hD : ExistsUniqueDualDerivations k Ω (normValuation Ω))
    (C : ValuationChart (normValuation Ω) K) (hc : C.c = 0) (d : C.CoordinateIndex → Derivation k K Ω) (hd : C.IsDualDerivations d) (i : C.CoordinateIndex) (f : K)
    (hf : (f : Ω) ∈ C.R) : normValuation Ω (d i f) ≤ normValuation Ω (f : Ω) := by
  classical
  by_cases hg : (f : Ω) = 0
  · have : f = 0 := Subtype.ext hg
    simp [this]
  obtain ⟨E, hne, hb, hdv⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_monomial_hull_of_numParamCoords_eq_zero hk p ho (existsToricRefinement_of_charP p hk) C hc ⟨f, hf⟩ hg
  obtain ⟨α, hα, hα'⟩ := Finset.exists_max_image _ (fun α : Fin C.r → ℕ => ‖∏ i, C.x i ^ α i‖) hne
  set m := ∏ i, C.x i ^ α i with hm
  have mM : C.IsMonomial m := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isMonomial_prod_pow C α
  have m0 : m ≠ 0 := mM.ne_zero
  have hq : (f : Ω) / m ∈ derivationBoundedSubring (w := normValuation Ω) (d i) := by
    refine hdv m _ (fun z hz => ⟨C.mem_of_mem_centerRing hz, C.valuation_le_one hz, C.valuation_le_one (((hD K C).2 d hd).1 i ⟨z, C.mem_of_mem_centerRing hz⟩ hz)⟩) ?_
    intro β hβ
    have bM : C.IsMonomial ((∏ i, C.x i ^ β i) / m) := (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isMonomial_prod_pow C β).div mM
    have b1 : normValuation Ω ((∏ i, C.x i ^ β i) / m) ≤ 1 := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.normValuation_le_one_iff.2 (by
      rw [norm_div]; exact div_le_one_of_le₀ (hα' β hβ) (norm_nonneg _))
    refine ⟨bM.mem, b1, ?_⟩
    have h1 := C.valuation_le_one (logDeriv_mem_centerRing_of_isMonomial hD C hd i ⟨_, bM.mem⟩ bM)
    have e : d i ⟨_, bM.mem⟩ = ((∏ i, C.x i ^ β i) / m) * (d i ⟨_, bM.mem⟩ / ((∏ i, C.x i ^ β i) / m)) :=
      (mul_div_cancel₀ _ bM.ne_zero).symm
    rw [e, map_mul]; exact mul_le_one' b1 h1
  obtain ⟨hqK, q1, q2⟩ := hq
  set qK : K := ⟨_, hqK⟩
  set mK : K := ⟨m, mM.mem⟩
  have hfe : f = qK * mK := Subtype.ext (div_mul_cancel₀ (f : Ω) m0).symm
  have hld := C.valuation_le_one (logDeriv_mem_centerRing_of_isMonomial hD C hd i mK mM)
  have e : d i f = m * ((qK : Ω) * (d i mK / mK) + d i qK) := by
    conv_lhs => rw [hfe]
    rw [Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    have : ((mK : K) : Ω) = m := rfl
    rw [this]; field_simp
  rw [e, map_mul]
  have hmf : normValuation Ω m ≤ normValuation Ω (f : Ω) := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.normValuation_le_iff.2 (hb α hα)
  refine le_trans (mul_le_of_le_one_right bot_le ?_) hmf
  refine ((normValuation Ω).map_add _ _).trans (max_le ?_ q2)
  rw [map_mul]; exact mul_le_one' q1 hld

theorem nnnorm_le_div_of_gap {K : IntermediateField k Ω} {a b : ℝ≥0} (hab : a < b) (hb : b ≤ 1)
    (h : ∀ r ∈ K, a < ‖r‖₊ → b ≤ ‖r‖₊) : ∀ r ∈ K, ‖r‖₊ < 1 → ‖r‖₊ ≤ a / b := by
  intro r hr hr1
  by_contra hlt
  rw [not_le] at hlt
  have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
  have hex : ∃ n : ℕ, ‖r‖₊ ^ n < b := exists_pow_lt_of_lt_one hb0 hr1
  classical
  have hnb : ‖r‖₊ ^ Nat.find hex < b := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hnb
    exact absurd hb (not_le.2 hnb)
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hm : b ≤ ‖r‖₊ ^ m := by
    have := Nat.find_min hex (show m < Nat.find hex by rw [hm']; exact Nat.lt_succ_self m)
    exact not_lt.1 this
  rw [hm'] at hnb
  have ha : a < ‖r ^ (m + 1)‖₊ := by
    rw [nnnorm_pow, pow_succ]
    calc a = b * (a / b) := (mul_div_cancel₀ a hb0.ne').symm
      _ < b * ‖r‖₊ := mul_lt_mul_of_pos_left hlt hb0
      _ ≤ ‖r‖₊ ^ m * ‖r‖₊ := mul_le_mul_of_nonneg_right hm zero_le
  have := h _ (pow_mem hr _) ha
  rw [nnnorm_pow] at this
  exact absurd hnb (not_lt.2 this)

end DerivationValuationBounds

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.LogResolution.FormalFlows.DerivationValuationBounds in
theorem infLogJacobianNormEqOneOfNoParams_of_perfectBaseField [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (ho : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsNormSurjective Ω) : InfLogJacobianNormEqOneOfNoParams k Ω := by
  intro _ _ K C hc
  have hD : ExistsUniqueDualDerivations k Ω (normValuation Ω) := existsUniqueDualDerivations_of_charP p hk
  have hR := valuation_dualDerivation_le_of_mem_centerRing p hk ho hD C hc
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
  apply le_antisymm
  · calc C.infLogJacobianNorm ≤ normValuation Ω J := infLogJacobianNorm_le_of_isLogJacobian (ValuationChart.IsDominatedBy.refl C) hJ
      _ = 1 := valuation_logJacobian_eq_one hD C C hR (ValuationChart.IsDominatedBy.refl C) J hJ
  · refine le_infLogJacobianNorm ⟨C, J, ValuationChart.IsDominatedBy.refl C, hJ⟩ fun C' J' hle hJ' => ?_
    rw [valuation_logJacobian_eq_one hD C C' hR hle J' hJ']

open Desingularization.LogResolution.FormalFlows.DerivationValuationBounds in
theorem denseValueGroupOfParamCoords_of_perfectBaseField [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) :
    DenseValueGroupOfParamCoords k Ω := by
  intro _ κ K C₀ hG₀ hP hE hF a b hab hb
  obtain ⟨-, -, hEps, -, hPt, -, -, -, hCor⟩ := logJacobian_and_point_properties_of_perfectField (w := normValuation Ω) p (chartCoordsSpanPBasis_of_charP p hk) (monomialProperties_of_charP p hk)
    (existsUniqueDualDerivations_of_charP p hk) (localUniformizationIffMonomialCharts_of_charP p hk) (chartGroundedOfDenOverOrLE_of_charP p hk)
  have hcv : Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation (normValuation Ω) := Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport.isCompleteValuation_nnnormValuation Ω
  classical
  by_contra hcon
  have hgap : ∀ r ∈ K, a < ‖r‖₊ → b ≤ ‖r‖₊ := fun r hr ha => by
    by_contra hlt
    exact hcon ⟨r, hr, ha, not_le.1 hlt⟩
  have hγ := nnnorm_le_div_of_gap hab hb hgap
  set γ := a / b with hγdef
  have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
  have hγ1 : γ < 1 := by rw [hγdef, div_lt_one hb0]; exact hab
  have hsq : NNReal.sqrt γ < 1 := by have h := NNReal.sqrt_lt_sqrt.2 hγ1; rwa [NNReal.sqrt_one] at h
  obtain ⟨C, hLE, hCe⟩ := (hEps κ K hE C₀ hG₀).2.2.2 hF _ hsq
  have hG : C.IsCenterOfFiniteType κ := (chartGroundedOfDenOverOrLE_of_charP p hk κ K C).2 C₀ hG₀ hLE
  have he1 : C.infLogJacobianNorm ≤ 1 := (hEps κ K hE C hG).1
  have hc : 0 < C.c := by rw [← numParamCoords_eq_of_isCenterOfFiniteType p hk C₀ C hG₀ hG]; exact Nat.pos_of_ne_zero hP
  set j : Fin C.c := ⟨0, hc⟩
  set i₀ : C.CoordinateIndex := Sum.inr (Sum.inl j) with hi₀
  have hty : C.coords i₀ = C.y j := rfl
  have hy0 : C.y j ≠ 0 := by
    rw [← hty]; intro h0
    have h1 := (coordIdealIsPrime_of_charP (w := normValuation Ω) p hk K C ∅).2 (Sum.inr j) (by simp)
    exact h1 (by rw [show C.params (Sum.inr j) = 0 from h0]; exact MemIdealSpan.zero)
  obtain ⟨hyR, hy1⟩ := C.y_mem j
  have hyK : C.y j ∈ K := C.mem_of_mem_centerRing hyR
  have hyγ : ‖C.y j‖₊ ≤ γ := hγ _ hyK hy1
  have hK : C.R ≤ K.toSubalgebra := fun f hf => C.mem_of_mem_centerRing hf
  set P₀ : C.R →ₐ[k] Ω := (K.val).comp (Subalgebra.inclusion hK) with hP₀
  have hP₀f : ∀ f : C.R, P₀ f = (f : Ω) := fun f => rfl
  have hcent : IsCentred (normValuation Ω) C P₀ := fun f => by
    rw [hP₀f]; exact ⟨C.valuation_le_one f.2, id⟩
  set T : C.CoordinateIndex → Ω := fun i => if i = i₀ then 0 else C.coords i with hT
  have hTn : ∀ i (f : C.R), (f : Ω) = C.coords i → normValuation Ω (T i - P₀ f) < 1 := by
    intro i f hf
    rw [hP₀f, hf, hT]
    by_cases hi : i = i₀
    · subst hi; simp only [if_true, zero_sub, Valuation.map_neg]; rw [hty]; exact hy1
    · simp only [hi, if_false, sub_self, map_zero]; exact zero_lt_one
  obtain ⟨Q, ⟨hQt, hQ1⟩, -⟩ := hPt K C Ω (normValuation Ω) hcv P₀ hcent T hTn
  have hnear : IsNear (normValuation Ω) C P₀ Q ‖C.y j‖₊ := by
    refine ⟨hQ1, fun i f n hf hn => ?_⟩
    rw [hQt i f hf, hP₀f, hP₀f, hf, hT]
    by_cases hi : i = i₀
    · subst hi
      have hn1 : (n : Ω) = 1 := hn
      simp only [if_true, zero_sub, Valuation.map_neg, hn1, map_one, mul_one]
      rw [hty]; exact le_rfl
    · simp only [hi, if_false, sub_self, map_zero]; exact zero_le
  have hlt : ‖C.y j‖₊ < C.infLogJacobianNorm ^ 2 := by
    calc ‖C.y j‖₊ ≤ γ := hyγ
      _ = NNReal.sqrt γ ^ 2 := (NNReal.sq_sqrt γ).symm
      _ < C.infLogJacobianNorm ^ 2 := pow_lt_pow_left₀ hCe zero_le two_ne_zero
  obtain ⟨Q', hQ'e, hQ'⟩ := hCor κ K hE C hG hK Ω (normValuation Ω) hcv K.val Q ‖C.y j‖₊ (fun f => rfl) hnear hlt
  have hQy : Q' ⟨C.y j, hyK⟩ = 0 := by
    have h1 := hQ'e ⟨C.y j, hyR⟩
    have h2 := hQt i₀ ⟨C.y j, hyR⟩ hty.symm
    rw [h1, h2, hT]; simp
  have h3 := hQ' ⟨C.y j, hyK⟩
  rw [hQy] at h3
  have h4 : ‖C.y j‖₊ * C.infLogJacobianNorm ≤ ‖C.y j‖₊ * ‖C.y j‖₊ := by
    have h3' : ‖(0 : Ω) - C.y j‖₊ * C.infLogJacobianNorm ≤ ‖C.y j‖₊ * ‖C.y j‖₊ := h3
    simpa using h3'
  have hpos : 0 < ‖C.y j‖₊ := nnnorm_pos.2 hy0
  have h5 : C.infLogJacobianNorm ≤ ‖C.y j‖₊ := le_of_mul_le_mul_left h4 hpos
  have h6 : C.infLogJacobianNorm ^ 2 ≤ C.infLogJacobianNorm := pow_le_of_le_one zero_le he1 two_ne_zero
  exact absurd (hlt.trans_le (h6.trans h5)) (lt_irrefl _)

end Desingularization.LogResolution.FormalFlows

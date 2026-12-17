import Desingularization.SemistableReduction.StableCharts.GroupFamilyTowers
import Desingularization.SemistableReduction.StableCharts.BoundaryMonomialValuation
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobianDeterminant
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobian
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.LogJacobian Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

namespace DerivationValuationBounds
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem isMonomial_evalMonomial (C : MonomialChart w K) (α : Fin C.r → ℕ) : C.IsMonomial ((evalMonomial (boundaryParam C) α : C.R) : Ω) := by
  rw [coe_evalMonomial]; unfold evalMonomial
  exact MonomialChart.IsMonomial.prod _ fun i _ => (C.isMonomial_monomialCoordinates i).pow _

variable (hD : DualDerivationsExistUnique k Ω w)
include hD

theorem valuation_derivation_le_evalMonomial (C : MonomialChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex)
    (q : C.R) (α : Fin C.r → ℕ) (f : K) (hf : (f : Ω) = (q : Ω) * ((evalMonomial (boundaryParam C) α : C.R) : Ω)) :
    w (d i f) ≤ w ((evalMonomial (boundaryParam C) α : C.R) : Ω) := by
  set qK : K := ⟨q, C.mem_field_of_mem_localRing q.2⟩
  set mK : K := ⟨_, C.mem_field_of_mem_localRing (evalMonomial (boundaryParam C) α).2⟩
  have hfe : f = qK * mK := Subtype.ext (by rw [hf]; rfl)
  have hm0 : ((mK : K) : Ω) ≠ 0 := (isMonomial_evalMonomial C α).ne_zero
  have hld : d i mK / mK ∈ C.R := logDeriv_mem_localRing_of_isMonomial hD C hd i mK (isMonomial_evalMonomial C α)
  have hdq : d i qK ∈ C.R := ((hD K C).2 d hd).1 i qK q.2
  have e : d i f = (mK : Ω) * ((q : Ω) * (d i mK / mK) + d i qK) := by
    rw [hfe, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_of_le_one_right bot_le ?_
  refine (w.map_add _ _).trans (max_le ?_ (C.valuation_le_one hdq))
  rw [map_mul]
  exact mul_le_one' (C.valuation_le_one q.2) (C.valuation_le_one hld)

theorem valuation_derivation_le_listMaxNorm (C : MonomialChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) :
    ∀ (L : List ((Fin C.r → ℕ) × C.R)) (f : K), (f : Ω) = ((listEval L (boundaryParam C) : C.R) : Ω) →
      w (d i f) ≤ listMaxNorm w L (boundaryParam C)
  | [], f, hf => by
    have : f = 0 := Subtype.ext (by simpa [listEval] using hf)
    simp [this]
  | q :: L, f, hf => by
    set f1 : K := ⟨(q.2 : Ω) * ((evalMonomial (boundaryParam C) q.1 : C.R) : Ω),
      C.mem_field_of_mem_localRing (C.R.mul_mem q.2.2 (evalMonomial (boundaryParam C) q.1).2)⟩
    set f2 : K := ⟨((listEval L (boundaryParam C) : C.R) : Ω), C.mem_field_of_mem_localRing (listEval L (boundaryParam C)).2⟩
    have hl : listEval (q :: L) (boundaryParam C) = q.2 * evalMonomial (boundaryParam C) q.1 + listEval L (boundaryParam C) := by
      simp only [listEval, List.map_cons, List.sum_cons]
    have hfe : f = f1 + f2 := Subtype.ext (by rw [hf, hl]; rfl)
    rw [hfe, map_add]
    simp only [listMaxNorm, List.map_cons, List.foldr_cons]
    exact (w.map_add _ _).trans (max_le_max (valuation_derivation_le_evalMonomial hD C hd i q.2 q.1 f1 rfl)
      (valuation_derivation_le_listMaxNorm C hd i L f2 rfl))

theorem valuation_derivation_le_of_mem_localRing (C : MonomialChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d)
    (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) ∈ C.R) : w (d i f) ≤ w (f : Ω) := by
  set g : C.R := ⟨f, hf⟩
  by_cases hg : (g : Ω) = 0
  · have : f = 0 := Subtype.ext hg
    simp [this]
  obtain ⟨α₀, h, L, H⟩ := exists_eq_mul_evalMonomial_add_listEval_boundaryParam C g
  obtain ⟨hh, hL, he⟩ := H hg
  have hh1 : w (h : Ω) = 1 := by
    by_contra hne
    have hlt : w (h : Ω) < 1 := lt_of_le_of_ne (C.valuation_le_one h.2) hne
    obtain ⟨a, b, ha, -, e⟩ := C.max_eq h h.2 hlt
    have : IsEmpty (Fin C.c) := by rw [hc]; infer_instance
    apply hh
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => ⟨a i, ha i⟩, Subtype.ext ?_⟩
    rw [e]
    simp [boundaryParam]
  have hx0 : 0 < w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω) :=
    (Valuation.pos_iff w).2 (isMonomial_evalMonomial C α₀).ne_zero
  have hLt : listMaxNorm w L (boundaryParam C) < w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω) := listMaxNorm_lt w (boundaryParam C) hx0 L hL
  have hLw : w ((listEval L (boundaryParam C) : C.R) : Ω) < w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω) :=
    (valuation_listEval_le w (boundaryParam C) (valuation_le_one C) L).trans_lt hLt
  have hgv : w (f : Ω) = w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω) := by
    change w (g : Ω) = _
    rw [he]
    push_cast
    rw [Valuation.map_add_eq_of_lt_left, map_mul, hh1, one_mul]
    rw [map_mul, hh1, one_mul]
    exact hLw
  have hl : listEval ((α₀, h) :: L) (boundaryParam C) = h * evalMonomial (boundaryParam C) α₀ + listEval L (boundaryParam C) := by
    simp only [listEval, List.map_cons, List.sum_cons]
  have key := valuation_derivation_le_listMaxNorm hD C hd i ((α₀, h) :: L) f (by rw [hl, ← he])
  rw [hgv]
  refine key.trans ?_
  simp only [listMaxNorm, List.map_cons, List.foldr_cons]
  exact max_le le_rfl hLt.le

theorem valuation_derivation_le (C : MonomialChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d)
    (i : C.CoordinateIndex) (f : K) : w (d i f) ≤ w (f : Ω) := by
  obtain ⟨g, hg, h, hh, h0, e⟩ := C.exists_eq_div f.2
  set gK : K := ⟨g, C.mem_field_of_mem_localRing hg⟩
  set hK : K := ⟨h, C.mem_field_of_mem_localRing hh⟩
  have hfe : f * hK = gK := Subtype.ext (by
    change (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have key : (h : Ω) * d i f = d i gK - (f : Ω) * d i hK := by
    rw [← hfe, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    ring
  have h1 := valuation_derivation_le_of_mem_localRing hD C hc hd i gK hg
  have h2 := valuation_derivation_le_of_mem_localRing hD C hc hd i hK hh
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

omit hD in
theorem numParameters_eq_zero_of_not_hasPosCorank (C : MonomialChart w K) (hP : ¬ HasPosCorank w K) : C.c = 0 := by
  unfold HasPosCorank at hP
  rw [← C.dim_eq, ← C.r_eq, ← C.s_eq] at hP
  have : ¬ (C.r + C.s < C.r + C.c + C.s) := fun h => hP (by exact_mod_cast h)
  omega

omit hD in
theorem valuation_coordinates_le_logNormalizer (C : MonomialChart w K) (l : C.CoordinateIndex) : w (C.coordinates l) ≤ w (C.logNormalizer l) := by
  rcases l with m | l
  · exact le_rfl
  · change w (C.coordinates (Sum.inr l)) ≤ w 1
    rw [map_one]
    exact C.valuation_le_one (C.coordinates_mem _)

theorem valuation_logJacobian_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (C C' : MonomialChart w K) (hc : C.c = 0)
    (hle : C.IsDominatedBy C') (J : Ω) (hJ : C.IsLogJacobian C' J) : w J = 1 := by
  obtain ⟨e, d', τ, hd', hτ, rfl⟩ := hJ
  obtain ⟨d, hd⟩ := (hD K C).1
  have hτ' : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
  subst hτ'
  set A₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i j => d' (e j) (coordInField C i) / C.logNormalizer i
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logNormalizer (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, Matrix.of_apply]
    have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coordinates i) (d' (e j))
      (coordInField C' (e l)) (C'.logNormalizer (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [logNormalizer_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hA : w A₀.det ≤ 1 := C'.valuation_le_one (det_mem_of_forall_mem _ _ fun i j => dualDerivation_coord_div_mem_localRing hD C C' hle.localRing_le hle.2 hd' i (e j))
  have hB : w B₀.det ≤ 1 := by
    have : B₀.det ∈ IntegerSubalgebra.integerSubalgebra hw := det_mem_of_forall_mem _ _ fun i l => by
      show w (d i (coordInField C' (e l)) / C'.logNormalizer (e l)) ≤ 1
      rw [map_div₀]
      have hn : 0 < w (C'.logNormalizer (e l)) := (Valuation.pos_iff w).2 (logNormalizer_ne_zero C' _)
      rw [div_le_one₀ hn]
      exact (valuation_derivation_le hD C hc hd i _).trans (valuation_coordinates_le_logNormalizer C' (e l))
    exact this
  have h1 : w A₀.det * w B₀.det = 1 := by rw [← map_mul, hdet, map_one]
  apply le_antisymm hA
  by_contra hlt
  push Not at hlt
  have : w A₀.det * w B₀.det < 1 := by
    calc w A₀.det * w B₀.det ≤ w A₀.det := mul_le_of_le_one_right bot_le hB
      _ < 1 := hlt
  rw [h1] at this
  exact lt_irrefl _ this

end DerivationValuationBounds

open Desingularization.SemistableReduction.FormalFlows.DerivationValuationBounds in
theorem existsChartExpNegEpsOneOfNotPosCorank (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsChartExpNegEpsOneOfNotPosCorank k Ω := by
  intro _ _ hn K hE hP A hA
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    change ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using hn c hc)
  have hD := Desingularization.SemistableReduction.Charts.TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase hw
  obtain ⟨C, hCA, -⟩ := hE A hA ∅ (by simp)
  refine ⟨C, hCA, ?_⟩
  have hc : C.c = 0 := numParameters_eq_zero_of_not_hasPosCorank C hP
  obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
  apply le_antisymm
  · calc C.infLogJacobianValuation ≤ normValuation Ω J := infLogJacobianValuation_le (MonomialChart.IsDominatedBy.refl C) hJ
      _ = 1 := valuation_logJacobian_eq_one hD hw C C hc (MonomialChart.IsDominatedBy.refl C) J hJ
  · refine le_infLogJacobianValuation ⟨C, J, MonomialChart.IsDominatedBy.refl C, hJ⟩ fun C' J' hle hJ' => ?_
    rw [valuation_logJacobian_eq_one hD hw C C' hc hle J' hJ']

end Desingularization.SemistableReduction.FormalFlows

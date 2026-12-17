import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
import Desingularization.LogResolution.StableChartRefinement.DominantMonomialDecomposition
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.PushedBall.MonomialNorm

namespace LogJacobianValuation
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def varsInRing (C : ValuationChart w K) : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩

theorem valuation_coe_le_one (C : ValuationChart w K) (f : C.R) : w (f : Ω) ≤ 1 := C.valuation_le_one f.2

theorem eq_of_valuation_monomial_eq (C : ValuationChart w K) (a b : Fin C.r → ℕ)
    (h : w ((monomial (varsInRing C) a : C.R) : Ω) = w ((monomial (varsInRing C) b : C.R) : Ω)) : a = b := by
  have hn : ∀ α : Fin C.r → ℕ, w ((monomial (varsInRing C) α : C.R) : Ω) = ∏ i, w (C.x i) ^ α i := fun α => by
    rw [coe_monomial, monomial, map_prod]; simp [varsInRing]
  rw [hn, hn] at h
  have hne : ∀ i, w (C.x i) ≠ 0 := fun i => (w.ne_zero_iff).2 (C.monomialCoords_ne_zero i)
  have h1 : ∏ i, w (C.x i) ^ ((a i : ℤ) - (b i : ℤ)) = 1 := by
    simp_rw [zpow_sub₀ (hne _), zpow_natCast, Finset.prod_div_distrib, h]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i))
  have := C.valIndep.2 _ h1
  funext i
  have := congrFun this i
  simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
  exact this

theorem exists_eq_mul_monomial_add_monomialListSum (C : ValuationChart w K) (g : C.R) : ∃ (α₀ : Fin C.r → ℕ) (h : C.R) (L : List ((Fin C.r → ℕ) × C.R)),
    ((g : Ω) ≠ 0 → h ∉ Ideal.span (Set.range (varsInRing C)) ∧
      (∀ p ∈ L, w ((monomial (varsInRing C) p.1 : C.R) : Ω) < w ((monomial (varsInRing C) α₀ : C.R) : Ω)) ∧
      g = h * monomial (varsInRing C) α₀ + monomialListSum L (varsInRing C)) := by
  by_cases hg : (g : Ω) = 0
  · exact ⟨0, 0, [], fun h => absurd hg h⟩
  · obtain ⟨α₀, h, L, h1, h2, h3⟩ := exists_dominant_monomial_decomposition w (valuation_coe_le_one C) (varsInRing C) C.monomialCoords_ne_zero (fun i => (C.x_mem i).2)
      (eq_of_valuation_monomial_eq C) g hg
    exact ⟨α₀, h, L, fun _ => ⟨h1, h2, h3⟩⟩

theorem isMonomial_monomial (C : ValuationChart w K) (α : Fin C.r → ℕ) : C.IsMonomial ((monomial (varsInRing C) α : C.R) : Ω) := by
  rw [coe_monomial]; unfold monomial
  exact ValuationChart.IsMonomial.prod _ fun i _ => (C.isMonomial_monomialCoords i).pow _

variable (hD : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ExistsUniqueDualDerivations k Ω w)
include hD

theorem valuation_apply_mul_monomial_le (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (i : C.CoordinateIndex)
    (q : C.R) (α : Fin C.r → ℕ) (f : K) (hf : (f : Ω) = (q : Ω) * ((monomial (varsInRing C) α : C.R) : Ω)) :
    w (d i f) ≤ w ((monomial (varsInRing C) α : C.R) : Ω) := by
  set qK : K := ⟨q, C.mem_of_mem_centerRing q.2⟩
  set mK : K := ⟨_, C.mem_of_mem_centerRing (monomial (varsInRing C) α).2⟩
  have hfe : f = qK * mK := Subtype.ext (by rw [hf]; rfl)
  have hm0 : ((mK : K) : Ω) ≠ 0 := (isMonomial_monomial C α).ne_zero
  have hld : d i mK / mK ∈ C.R := logDeriv_mem_centerRing_of_isMonomial hD C hd i mK (isMonomial_monomial C α)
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

theorem valuation_apply_le_maxMonomialNorm (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (i : C.CoordinateIndex) :
    ∀ (L : List ((Fin C.r → ℕ) × C.R)) (f : K), (f : Ω) = ((monomialListSum L (varsInRing C) : C.R) : Ω) →
      w (d i f) ≤ maxMonomialNorm w L (varsInRing C)
  | [], f, hf => by
    have : f = 0 := Subtype.ext (by simpa [monomialListSum] using hf)
    simp [this]
  | q :: L, f, hf => by
    set f1 : K := ⟨(q.2 : Ω) * ((monomial (varsInRing C) q.1 : C.R) : Ω),
      C.mem_of_mem_centerRing (C.R.mul_mem q.2.2 (monomial (varsInRing C) q.1).2)⟩
    set f2 : K := ⟨((monomialListSum L (varsInRing C) : C.R) : Ω), C.mem_of_mem_centerRing (monomialListSum L (varsInRing C)).2⟩
    have hl : monomialListSum (q :: L) (varsInRing C) = q.2 * monomial (varsInRing C) q.1 + monomialListSum L (varsInRing C) := by
      simp only [monomialListSum, List.map_cons, List.sum_cons]
    have hfe : f = f1 + f2 := Subtype.ext (by rw [hf, hl]; rfl)
    rw [hfe, map_add]
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons]
    exact (w.map_add _ _).trans (max_le_max (valuation_apply_mul_monomial_le hD C hd i q.2 q.1 f1 rfl)
      (valuation_apply_le_maxMonomialNorm C hd i L f2 rfl))

theorem valuation_apply_le_of_mem_centerRing (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d)
    (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) ∈ C.R) : w (d i f) ≤ w (f : Ω) := by
  set g : C.R := ⟨f, hf⟩
  by_cases hg : (g : Ω) = 0
  · have : f = 0 := Subtype.ext hg
    simp [this]
  obtain ⟨α₀, h, L, H⟩ := exists_eq_mul_monomial_add_monomialListSum C g
  obtain ⟨hh, hL, he⟩ := H hg
  have hh1 : w (h : Ω) = 1 := by
    by_contra hne
    have hlt : w (h : Ω) < 1 := lt_of_le_of_ne (C.valuation_le_one h.2) hne
    obtain ⟨a, b, ha, -, e⟩ := C.max_eq h h.2 hlt
    have : IsEmpty (Fin C.c) := by rw [hc]; infer_instance
    apply hh
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => ⟨a i, ha i⟩, Subtype.ext ?_⟩
    rw [e]
    simp [varsInRing]
  have hx0 : 0 < w ((monomial (varsInRing C) α₀ : C.R) : Ω) :=
    (Valuation.pos_iff w).2 (isMonomial_monomial C α₀).ne_zero
  have hLt : maxMonomialNorm w L (varsInRing C) < w ((monomial (varsInRing C) α₀ : C.R) : Ω) := maxMonomialNorm_lt w (varsInRing C) hx0 L hL
  have hLw : w ((monomialListSum L (varsInRing C) : C.R) : Ω) < w ((monomial (varsInRing C) α₀ : C.R) : Ω) :=
    (valuation_monomialListSum_le_maxMonomialNorm w (varsInRing C) (valuation_coe_le_one C) L).trans_lt hLt
  have hgv : w (f : Ω) = w ((monomial (varsInRing C) α₀ : C.R) : Ω) := by
    change w (g : Ω) = _
    rw [he]
    push_cast
    rw [Valuation.map_add_eq_of_lt_left, map_mul, hh1, one_mul]
    rw [map_mul, hh1, one_mul]
    exact hLw
  have hl : monomialListSum ((α₀, h) :: L) (varsInRing C) = h * monomial (varsInRing C) α₀ + monomialListSum L (varsInRing C) := by
    simp only [monomialListSum, List.map_cons, List.sum_cons]
  have key := valuation_apply_le_maxMonomialNorm hD C hd i ((α₀, h) :: L) f (by rw [hl, ← he])
  rw [hgv]
  refine key.trans ?_
  simp only [maxMonomialNorm, List.map_cons, List.foldr_cons]
  exact max_le le_rfl hLt.le

theorem valuation_apply_le_of_isDualDerivations (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d)
    (i : C.CoordinateIndex) (f : K) : w (d i f) ≤ w (f : Ω) := by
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
  have h1 := valuation_apply_le_of_mem_centerRing hD C hc hd i gK hg
  have h2 := valuation_apply_le_of_mem_centerRing hD C hc hd i hK hh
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
theorem coords_le_logNormalizer (C : ValuationChart w K) (l : C.CoordinateIndex) : w (C.coords l) ≤ w (C.logNormalizer l) := by
  rcases l with m | l
  · exact le_rfl
  · change w (C.coords (Sum.inr l)) ≤ w 1
    rw [map_one]
    exact C.valuation_le_one (C.coords_mem _)

theorem valuation_eq_one_of_isLogJacobian (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (C C' : ValuationChart w K) (hc : C.c = 0)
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
    have : B₀.det ∈ AdjoinFractions.integerSubalgebra hw := det_mem_subalgebra _ _ fun i l => by
      show w (d i (LogJacobian.coordInField C' (e l)) / C'.logNormalizer (e l)) ≤ 1
      rw [map_div₀]
      have hn : 0 < w (C'.logNormalizer (e l)) := (Valuation.pos_iff w).2 (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.logNormalizer_ne_zero C' _)
      rw [div_le_one₀ hn]
      exact (valuation_apply_le_of_isDualDerivations hD C hc hd i _).trans (coords_le_logNormalizer C' (e l))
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

end LogJacobianValuation

open Desingularization.LogResolution.PushedBall.LogJacobianValuation in
theorem existsChartExpNegEpsEqOne (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsChartExpNegEpsEqOne k Ω := by
  intro κ _ _ hn K hE hP A hA
  obtain ⟨p, hp, hch, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    change ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using hn c hc)
  have hD := existsUniqueDualDerivations_of_charP (w := normValuation Ω) p hk
  obtain ⟨C, hG, hCA, -⟩ := hE A hA ∅ (by simp)
  refine ⟨C, hCA, ?_⟩
  have hc : C.c = 0 := by
    have := LargeHahnField.corank_eq_numParamCoords p hk C hG
    unfold CorankPos at hP
    omega
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
  apply le_antisymm
  · calc C.infLogJacobianNorm ≤ normValuation Ω J := infLogJacobianNorm_le_of_isLogJacobian (ValuationChart.IsDominatedBy.refl C) hJ
      _ = 1 := valuation_eq_one_of_isLogJacobian hD hw C C hc (ValuationChart.IsDominatedBy.refl C) J hJ
  · refine le_infLogJacobianNorm ⟨C, J, ValuationChart.IsDominatedBy.refl C, hJ⟩ fun C' J' hle hJ' => ?_
    rw [valuation_eq_one_of_isLogJacobian hD hw C C' hc hle J' hJ']

end Desingularization.LogResolution.PushedBall

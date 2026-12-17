import Desingularization.LogResolution.StableChartRefinement.RestrictedPowerSeriesGaussNorm
import Desingularization.HenselianFunctions.OverconvergentEvaluation
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundSubfield
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

def closedUnitBallOfSubfield (L : Subfield F) : Subring F where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' := fun ha => ⟨L.neg_mem ha.1, by simpa using ha.2⟩

theorem apply_mem_closure_of_isPresentedFunctionWithResidue {A : Type u} [CommRing A] {g : Subring A} {I : Ideal A} (hg : IsGround g) {f : (A →+* F) → F} {a : A}
    (hf : IsPresentedFunctionWithResidue g I f a) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (L : Subfield F) (hL : ∀ x, π x ∈ L) :
    f π ∈ closure (L : Set F) := by
  let _ : Field g := hg.1.toField
  let ψ : g →+* F := π.comp g.subtype
  let κ : Subfield F := ψ.fieldRange
  have hκ : IsFFiniteSubfield κ := RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective ψ.rangeRestrictField ψ.rangeRestrictField_bijective) hg
  have hκR : κ.toSubring ≤ closedUnitBallOfSubfield L := by rintro _ ⟨c, rfl⟩; exact ⟨hL _, hπ.1 _⟩
  let φ : A →+* closedUnitBallOfSubfield L := π.codRestrict (closedUnitBallOfSubfield L) fun x => ⟨hL x, hπ.1 x⟩
  have h2 := comp_ringHom (g' := groundIn κ (closedUnitBallOfSubfield L)) (J := Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal (closedUnitBallOfSubfield L)) φ
    (fun x hx => Ideal.subset_span (hπ.2 x hx))
    (fun _ => ⟨(isGround_groundIn_iff hκR).2 hκ, fun c hc => ⟨⟨c, hc⟩, rfl⟩⟩) hf
  exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_closure (R := closedUnitBallOfSubfield L) (fun x hx => hx.2) L (fun x hx => hx.1) ((mem_henselValues_iff hκ hκR).2 ⟨_, _, h2, rfl⟩)

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem maximalIdealMvPolynomial_eq_map (R : Subring K) (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e = (Ideal.span {r : R | v (r : K) < 1}).map (C : R →+* MvPolynomial (Fin e) R) := by
  rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.map_span]; congr 1; ext q; simp [eq_comm]

theorem isAdmissible_span_lt_one (R : Subring K) (P : R →+* F) (h1 : ∀ r, ‖P r‖ ≤ 1) (h2 : ∀ r : R, v (r : K) < 1 → ‖P r‖ < 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {r : R | v (r : K) < 1}) P := by
  refine ⟨h1, fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx => exact h2 x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx => rw [smul_eq_mul, map_mul, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 a)) hx

theorem exists_hasSum_expansion_on_fiber {R : Subring K} {g : Subring R} (hg : IsGround g) {e : ℕ} {f : (MvPolynomial (Fin e) R →+* F) → F} {b₀}
    (hf : IsPresentedFunctionWithResidue (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f b₀) (P : R →+* F) (h1 : ∀ r, ‖P r‖ ≤ 1)
    (h2 : ∀ r : R, v (r : K) < 1 → ‖P r‖ < 1) (L : Subfield F) (hL : ∀ x, P x ∈ L) :
    ∃ c : (Fin e →₀ ℕ) → F, (∀ d, c d ∈ closure (L : Set F)) ∧ (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c d * ∏ i, σ i ^ d i) (f (Desingularization.HenselianFunctions.evalPoint P σ)) := by
  rw [maximalIdealMvPolynomial_eq_map] at hf
  obtain ⟨c, hc, hc2⟩ := IsPresentedFunction.exists_tateExpansion R _ F e f b₀ hf
  have hP := isAdmissible_span_lt_one R P h1 h2
  exact ⟨c P, fun d => apply_mem_closure_of_isPresentedFunctionWithResidue hg (hc d) P hP L hL, (hc2 P hP).1, (hc2 P hP).2.1, (hc2 P hP).2.2⟩

theorem eq_zero_on_fiber_of_eq_zero_at_gaussPoint {R : Subring K} {g : Subring R} (hg : IsGround g) {e : ℕ} {f : (MvPolynomial (Fin e) R →+* F) → F}
    (hf : IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f) (P : R →+* F) (h1 : ∀ r, ‖P r‖ ≤ 1)
    (h2 : ∀ r : R, v (r : K) < 1 → ‖P r‖ < 1) (L : Subfield F) (hL : ∀ x, P x ∈ L)
    (s₀ : Fin e → F) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hG : IsGaussTupleOver (L : Set F) s₀ r) (hs : ∀ i, ‖s₀ i‖ ≤ r)
    (h0 : f (Desingularization.HenselianFunctions.evalPoint P s₀) = 0) : ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → f (Desingularization.HenselianFunctions.evalPoint P σ) = 0 := by
  obtain ⟨b₀, hf⟩ := hf
  obtain ⟨c, hc, -, ht, hsum⟩ := exists_hasSum_expansion_on_fiber hg hf P h1 h2 L hL
  obtain ⟨d₀, e1, e2⟩ := restrictedPowerSeriesGaussNorm F L e s₀ r hr0 hr1 hG hs c ht hc
  rw [(hsum s₀ fun i => (hs i).trans hr1).tsum_eq, h0, norm_zero] at e1
  have hz : ∀ d, c d = 0 := fun d => by
    have := e2 d; rw [← e1] at this
    have h3 : ‖c d‖ ≤ 0 := by
      by_contra hn; push Not at hn
      exact absurd this (not_le.2 (mul_pos hn (pow_pos hr0 _)))
    exact norm_le_zero_iff.1 h3
  intro σ hσ
  have := hsum σ hσ
  simp only [hz, zero_mul] at this
  exact this.unique hasSum_zero

theorem exists_mvPolynomial_approx_on_fiber {g : Subring v.integer} (hg : IsGround g) {e : ℕ} {f : (MvPolynomial (Fin e) v.integer →+* F) → F}
    (hf : IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f) (P : K →+* F) (hP : ∀ r, ‖P r‖₊ = v r) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin e) v.integer, ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) →
      ‖f (Desingularization.HenselianFunctions.evalPoint (P.comp v.integer.subtype) s) - Desingularization.HenselianFunctions.evalPoint (P.comp v.integer.subtype) s q‖ ≤ ε := by
  classical
  obtain ⟨b₀, hf⟩ := hf
  have hn : ∀ r, ‖P r‖ = (v r : ℝ) := fun r => by rw [← coe_nnnorm, hP]
  obtain ⟨c, hc, hc1, ht, hsum⟩ := exists_hasSum_expansion_on_fiber hg hf (P.comp v.integer.subtype)
    (fun r => by show ‖P r‖ ≤ 1; rw [hn]; exact_mod_cast r.2)
    (fun r hr => by show ‖P r‖ < 1; rw [hn]; exact_mod_cast hr) P.fieldRange (fun x => ⟨x, rfl⟩)
  have hap : ∀ d, ∃ r : v.integer, ‖c d - P r‖ ≤ ε := fun d => by
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hc d) (min ε 1) (lt_min hε one_pos)
    rw [dist_eq_norm] at hy
    have hx : ‖P x‖ ≤ 1 := by
      have : P x = c d + -(c d - P x) := by ring
      rw [this]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc1 d) ?_)
      rw [norm_neg]; exact (hy.le.trans (min_le_right _ _))
    refine ⟨⟨x, ?_⟩, hy.le.trans (min_le_left _ _)⟩
    show v x ≤ 1
    rw [hn] at hx; exact_mod_cast hx
  choose r hr using hap
  have hfin : {d | ¬ ‖c d‖ < ε}.Finite := by
    have := (Metric.tendsto_nhds.1 ht) ε hε
    simpa [Filter.eventually_cofinite, dist_eq_norm] using this
  refine ⟨∑ d ∈ hfin.toFinset, monomial d (r d), fun s hs => ?_⟩
  have hm : ∀ d : Fin e →₀ ℕ, ‖∏ i, s i ^ d i‖ ≤ 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i)
  let c' : (Fin e →₀ ℕ) → F := fun d => if d ∈ hfin.toFinset then P (r d) else 0
  have h2 : HasSum (fun d => c' d * ∏ i, s i ^ d i) (Desingularization.HenselianFunctions.evalPoint (P.comp v.integer.subtype) s (∑ d ∈ hfin.toFinset, monomial d (r d))) := by
    have : Desingularization.HenselianFunctions.evalPoint (P.comp v.integer.subtype) s (∑ d ∈ hfin.toFinset, monomial d (r d)) =
        ∑ d ∈ hfin.toFinset, c' d * ∏ i, s i ^ d i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun d hd => ?_
      simp only [c', if_pos hd, Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (s i))]
      rfl
    rw [this]; exact hasSum_sum_of_ne_finset_zero fun d hd => by simp only [c', if_neg hd, zero_mul]
  have h3 := (hsum s hs).sub h2
  rw [← h3.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun d => ?_
  rw [← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hm d)).trans ?_
  by_cases hd : d ∈ hfin.toFinset
  · simp only [c', if_pos hd]; exact hr d
  · simp only [c', if_neg hd, sub_zero]
    have : ‖c d‖ < ε := by by_contra hn; exact hd (hfin.mem_toFinset.2 hn)
    exact this.le

end Desingularization.LogResolution.PushedBall.GroundSubfield

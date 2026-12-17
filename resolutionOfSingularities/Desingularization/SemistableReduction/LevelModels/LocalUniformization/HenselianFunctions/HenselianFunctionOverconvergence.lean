import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AffineSubstitution
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSolutions

theorem henselianFunctionOverconvergent_of_henselianFunction (hB : HenselianFunctionsForCompleteAlgClosed.{u}) : HenselianFunctionOverconvergent.{u} := by
  intro K _ v F _ _ _ _ e f ⟨a₀, p, z, _, hf⟩ P₀ s₀ θ ϖ hP₀ hs₀ hθ hϖ ⟨t, ht0, ht1⟩
  classical
  have hm : ∀ {q : MvPolynomial (Fin e) v.integer}, HasSmallCoeffs v q → q ∈ extendedMaximalIdeal v v.integer e :=
    fun h => mem_extendedMaximalIdeal_of_valuation_coeff_lt_one v _ _ h
  obtain ⟨u, hu⟩ := p.hJ
  obtain ⟨c, hc, hcd⟩ := exists_isUnit_hasSmallCoeffs_sub_C v _ _ (hasSmallCoeffs_of_mem_extendedMaximalIdeal v _ hu)
  obtain ⟨c', hc'⟩ := hc.exists_left_inv
  let τ : v.integer := ⟨t, ht1.le⟩
  have hϖ0 : 0 < v (ϖ : K) := lt_of_le_of_lt bot_le hϖ
  have hlt : v ((ϖ * τ : v.integer) : K) < v (ϖ : K) := by
    rw [Subring.coe_mul, map_mul]; exact mul_lt_of_lt_one_right hϖ0 ht1
  have hlt1 : v ((ϖ * τ : v.integer) : K) < 1 := hlt.trans_le ϖ.2
  have hne : ϖ * τ ≠ 0 := mul_ne_zero (fun h => by simp [h] at hϖ0) fun h => ht0 (congrArg Subtype.val h)
  obtain ⟨y₁, θ₁, hθ₁, hy₁, hd₁, hov⟩ := henselSolutionOverconvergent K v e p.m p.G p.y₀ c hc
    (fun i => hasSmallCoeffs_of_mem_extendedMaximalIdeal v _ (p.hG i)) hcd (ϖ * τ) hne hlt1
  obtain ⟨r, hr⟩ := exists_aeval_affineSubst_eq_C_add_C_mul y₁ (C (ϖ * τ)) z
  have hCm : (C (ϖ * τ) : MvPolynomial (Fin e) v.integer) ∈ extendedMaximalIdeal v v.integer e :=
    Ideal.subset_span ⟨_, hlt1, rfl⟩
  have key : ∀ (ν : v.integer) (H : Fin p.m → MvPolynomial (Fin p.m) (MvPolynomial (Fin e) v.integer)),
      (∀ i, ∑ j, C ((jacobian p.G y₁).adjugate i j) *
        aeval (fun l => C (y₁ l) + C (C (ϖ * τ)) * X l :
          Fin p.m → MvPolynomial (Fin p.m) (MvPolynomial (Fin e) v.integer)) (p.G j)
        = C (C (ϖ * τ)) * MvPolynomial.map
          (scaleVars ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (H i)) →
      ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) →
      ∀ w : Fin p.m → F, (∀ i, ‖w i‖ ≤ 1) → (∀ i, eval₂ (evalPoint P fun i => P ν * s i) w (H i) = 0) →
      f (evalPoint P s) = evalPoint P s (aeval y₁ z) + evalPoint P s (C (ϖ * τ)) * eval₂ (evalPoint P s) w r := by
    intro ν H hH P s hP hs w hw h0
    have hadm := isAdmissiblePoint_evalPoint v _ le_rfl P hP s hs
    have hsol := isHenselSolution_of_adjugate_mul_eq_C_mul p _ hadm y₁ (C c) (C (ϖ * τ)) (hc.map C) hCm (fun i => hm (hy₁ i)) (hm hd₁)
      _ hH w hw fun i => by rw [eval₂_map, evalPoint_comp_scaleVars, h0]
    rw [hf _ hadm _ hsol, ← eval₂_aeval_affineSubst, hr, eval₂_add, eval₂_mul, eval₂_C, eval₂_C]
  have hg : ∀ d, v (((aeval y₁ z : MvPolynomial (Fin e) v.integer).coeff d : v.integer) : K)
      ≤ max θ (v ((ϖ * τ : v.integer) : K)) := by
    obtain ⟨H, hH1, hH2⟩ := hov 1 (by simpa using hθ₁)
    have hadm := isAdmissiblePoint_evalPoint v _ le_rfl P₀ hP₀ s₀ hs₀.1
    obtain ⟨w, hw, -⟩ := hB.1 _ F _ (presAtZeroOfNearScalar (extendedMaximalIdeal v v.integer e) H (C c) (C c')
      (by rw [← map_mul, hc', map_one]) fun i d => hm (hH1 i d)) _ hadm
    have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => by
      have : ‖w i - evalPoint P₀ s₀ 0‖ < 1 := hw.2 i
      rw [map_zero, sub_zero] at this
      exact this.le
    have h := key 1 H hH2 P₀ s₀ hP₀ hs₀.1 w hw1 (by
      simp only [map_one, one_mul]; exact hw.1)
    have hr1 := norm_eval₂_le_one _ hadm.1 w hw1 r
    intro d
    rw [← hP₀, ← hP₀, ← NNReal.coe_le_coe, NNReal.coe_max, coe_nnnorm, coe_nnnorm]
    refine (hs₀.2 _ d).trans ?_
    rw [← sub_eq_iff_eq_add.2 h, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hθ ?_)
    rw [norm_neg, norm_mul, evalPoint, eval₂Hom_C]
    exact mul_le_of_le_one_right (norm_nonneg _) hr1
  obtain ⟨θ₂, hθ₂, hpr⟩ := exists_eq_C_mul_scaleVars_hasSmallCoeffs v _ _ ϖ hg (max_lt hϖ hlt)
  obtain ⟨θ₃, hθ₃, hre⟩ := exists_eq_map_scaleVars_hasSmallCoeffs v (C (C τ) * r) fun d d' => by
    rw [coeff_C_mul, coeff_C_mul, Subring.coe_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) ht1 ((r.coeff d).coeff d').2
  refine ⟨max θ₁ (max θ₂ θ₃), max_lt hθ₁ (max_lt hθ₂ hθ₃), fun ν hν => ?_⟩
  simp only [max_lt_iff] at hν
  obtain ⟨H, hH1, hH2⟩ := hov ν hν.1
  obtain ⟨g, hg1, hg2⟩ := hpr ν hν.2.1
  obtain ⟨Q, hQ1, hQ2⟩ := hre ν hν.2.2
  obtain ⟨S, hS1, hS2⟩ := exists_finset_forall_subring_exists_map_eq v
    (fun i : Option (Fin p.m) => i.elim (C g + Q) H)
  refine ⟨insert (c : K) (insert (c' : K) S), ?_, fun R hR hS => ?_⟩
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    exacts [c.2, c'.2, hS1 x hx]
  have hl := hS2 R hR fun x hx => hS (by simp [Finset.mem_coe.1 hx])
  obtain ⟨Z, hZ⟩ := hl none
  choose H' hH' using fun i => hl (some i)
  simp only [Option.elim] at hZ hH'
  let cR : R := ⟨c, hS (by simp)⟩
  let cR' : R := ⟨c', hS (by simp)⟩
  have hsm : ∀ (q : MvPolynomial (Fin p.m) (MvPolynomial (Fin e) R)) d,
      HasSmallCoeffs v ((MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) q).coeff d) →
      q.coeff d ∈ extendedMaximalIdeal v R e := fun q d h => mem_extendedMaximalIdeal_of_valuation_coeff_lt_one v R _ fun d' => by
    have := h d'
    rw [coeff_map, coeff_map] at this
    exact this
  let p' : HenselSystem _ (extendedMaximalIdeal v R e) := presAtZeroOfNearScalar _ H' (C cR) (C cR')
    (by
      have : cR' * cR = 1 := Subtype.ext (congrArg Subtype.val hc' :)
      rw [← map_mul, this, map_one])
    fun i d => hsm _ d (by
      rw [map_sub, map_mul, hH', map_C, map_C, map_X]; exact hH1 i d)
  have hex : ExistsUniqueHenselSolution _ F (extendedMaximalIdeal v R e) := hB.1 _ F _
  let f' : (MvPolynomial (Fin e) R →+* F) → F := fun π =>
    if h : IsAdmissiblePoint (extendedMaximalIdeal v R e) π then eval₂ π (hex p' π h).exists.choose Z else 0
  refine ⟨f', ⟨p', Z, ?_, fun π hπ y hy => ?_⟩, fun P s hP hs => ?_⟩
  · have := hsm Z 0 (by
      rw [hZ, MvPolynomial.coeff_add_apply, coeff_zero_C]
      exact hasSmallCoeffs_of_mem_extendedMaximalIdeal v _ (add_mem (hm hg1) (hm (hQ1 0))))
    rw [sub_zero]
    show aeval (0 : Fin p.m → _) Z ∈ _
    rw [aeval_zero, constantCoeff_eq]
    exact this
  · simp only [f', dif_pos hπ]
    rw [(hex p' π hπ).unique (hex p' π hπ).exists.choose_spec hy]
  · have hs' : ∀ i, ‖P ν * s i‖ ≤ 1 := fun i => by
      have : ‖P ν‖₊ ≤ 1 := hP ν ▸ ν.2
      rw [norm_mul]; exact mul_le_one₀ this (norm_nonneg _) (hs i)
    have hadm := isAdmissiblePoint_evalPoint v R hR (P.comp (Subring.inclusion hR)) (fun r => hP _) _ hs'
    simp only [f', dif_pos hadm]
    obtain ⟨w, hwe, hw⟩ : ∃ w : Fin p.m → F, (hex p' _ hadm).exists.choose = w ∧
        p'.IsHenselSolution (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i) w :=
      ⟨_, rfl, (hex p' _ hadm).exists.choose_spec⟩
    rw [hwe]
    have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => by
      have : ‖w i - (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i) 0‖ < 1 := hw.2 i
      rw [map_zero, sub_zero] at this
      exact this.le
    have hev : ∀ q : MvPolynomial (Fin p.m) (MvPolynomial (Fin e) R),
        eval₂ (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i) w q
        = eval₂ (evalPoint P fun i => P ν * s i) w
          (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) q) := fun q => by
      rw [eval₂_map, evalPoint_comp_map]
    have h := key ν H hH2 P s hP hs w hw1 fun i => by rw [← hH', ← hev]; exact hw.1 i
    have e1 : evalPoint P s (aeval y₁ z) = P ϖ * evalPoint P (fun i => P ν * s i) g := by
      rw [hg2, map_mul, ← evalPoint_comp_scaleVars, evalPoint, eval₂Hom_C]; rfl
    have e2 : eval₂ (evalPoint P fun i => P ν * s i) w Q = P τ * eval₂ (evalPoint P s) w r := by
      rw [← evalPoint_comp_scaleVars, ← eval₂_map, ← hQ2, eval₂_mul, eval₂_C, evalPoint, eval₂Hom_C]
    have e3 : evalPoint P s (C (ϖ * τ)) = P ϖ * P τ := by rw [evalPoint, eval₂Hom_C, map_mul]
    refine h.trans (Eq.trans ?_ (congrArg (P ϖ * ·) (hev Z)).symm)
    rw [hZ, eval₂_add, eval₂_C, e1, e2, e3]; ring

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

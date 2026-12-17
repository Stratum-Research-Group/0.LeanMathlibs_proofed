import Desingularization.LogResolution.PurelyInseparableApproximation.IsometricFixingEquiv
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}

noncomputable def mapCoeffsLinear {K' : Subfield H} (π : H →ₗ[K'] K') (d : MvPowerSeries (Fin m) H) :
    MvPowerSeries (Fin m) H := fun I => ((π (coeff I d) : K') : H)

variable {K' : Subfield H} (π : H →ₗ[K'] K')

lemma coeff_mapCoeffsLinear (d : MvPowerSeries (Fin m) H) (I : Fin m →₀ ℕ) :
    coeff I (mapCoeffsLinear π d) = ((π (coeff I d) : K') : H) := rfl

lemma isRestricted_mapCoeffsLinear (hπ : ∀ x, ‖π x‖ ≤ ‖x‖) {d : MvPowerSeries (Fin m) H} (hd : Desingularization.NonarchimedeanAnalysis.IsRestricted d) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (mapCoeffsLinear π d) := by
  intro ε hε
  refine (hd ε hε).subset fun I hI => ?_
  have h1 : ε ≤ ‖((π (coeff I d) : K') : H)‖ := hI
  exact le_trans h1 (hπ _)

lemma norm_evalTsum_le {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) {e : MvPowerSeries (Fin m) H}
    (he : Desingularization.NonarchimedeanAnalysis.IsRestricted e) {M : ℝ} (hM : 0 ≤ M) (h : ∀ I, ‖coeff I e‖ ≤ M) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w e‖ ≤ M := by
  have := norm_tsum_sub_sum_le (summable_coeff_mul_monomialValue hw he) ∅ hM (fun I _ => by
    rw [norm_mul]
    calc ‖coeff I e‖ * ‖monomialValue w I‖ ≤ M * 1 := mul_le_mul (h I) (norm_monomialValue_le_one hw I) (norm_nonneg _) hM
      _ = M := mul_one M)
  rw [Finset.sum_empty, sub_zero] at this
  rw [evalTsum_eq_tsum]; exact this

lemma norm_evalTsum_mapCoeffsLinear_le {P : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    {d : MvPowerSeries (Fin m) H} (hd : Desingularization.NonarchimedeanAnalysis.IsRestricted d) (hP : ∀ I, coeff I d ∈ P) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (mapCoeffsLinear π d)‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum w d‖ :=
  norm_evalTsum_le hG.1 (isRestricted_mapCoeffsLinear π hπ hd) (norm_nonneg _) fun I =>
    (hπ _).trans (norm_coeff_le_norm_evalTsum P w hG hd hP I)

lemma mapCoeffsLinear_mul (V d : MvPowerSeries (Fin m) H) (hV : ∀ I, coeff I V ∈ K') :
    mapCoeffsLinear π (d * V) = mapCoeffsLinear π d * V := by
  ext I
  rw [coeff_mapCoeffsLinear, coeff_mul, coeff_mul, map_sum]
  have hs := map_sum K'.subtype (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => π (coeff p.1 d * coeff p.2 V))
    (Finset.HasAntidiagonal.antidiagonal I)
  simp only [Subfield.coe_subtype] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : coeff p.1 d * coeff p.2 V = (⟨coeff p.2 V, hV p.2⟩ : K') • coeff p.1 d := by
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]
  rw [e, map_smul, coeff_mapCoeffsLinear, smul_eq_mul]
  exact mul_comm _ _

lemma mapCoeffsLinear_sub (d e : MvPowerSeries (Fin m) H) : mapCoeffsLinear π (d - e) = mapCoeffsLinear π d - mapCoeffsLinear π e := by
  ext I
  rw [coeff_mapCoeffsLinear, map_sub, map_sub, map_sub, coeff_mapCoeffsLinear, coeff_mapCoeffsLinear]
  rfl

lemma mapCoeffsLinear_eq_self (hπ1 : ∀ c : K', π c = c) (U : MvPowerSeries (Fin m) H) (hU : ∀ I, coeff I U ∈ K') :
    mapCoeffsLinear π U = U := by
  ext I
  rw [coeff_mapCoeffsLinear]
  have := hπ1 ⟨_, hU I⟩
  exact congrArg Subtype.val this

lemma isRestricted_coe_mvPolynomial (V : MvPolynomial (Fin m) H) : Desingularization.NonarchimedeanAnalysis.IsRestricted (V : MvPowerSeries (Fin m) H) := by
  intro ε hε
  refine V.support.finite_toSet.subset fun I hI => ?_
  have h1 : ε ≤ ‖coeff I (V : MvPowerSeries (Fin m) H)‖ := hI
  rw [MvPolynomial.coeff_coe] at h1
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at h1; linarith

lemma evalTsum_coe_mvPolynomial (w : Fin m → H) (V : MvPolynomial (Fin m) H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (V : MvPowerSeries (Fin m) H) = MvPolynomial.eval w V := by
  rw [evalTsum_eq_tsum, tsum_eq_sum (s := V.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe]; rfl

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}

lemma exists_eq_eval_div_eval_of_mem_adjoinVariables {K' : Subfield H} {w : Fin m → H} {x : H} (hx : x ∈ DeckTransformations.adjoinVariables K' w) :
    ∃ U V : MvPolynomial (Fin m) H, (∀ I, U.coeff I ∈ K') ∧ (∀ I, V.coeff I ∈ K') ∧
      MvPolynomial.eval w V ≠ 0 ∧ x = MvPolynomial.eval w U / MvPolynomial.eval w V := by
  rw [adjoinVariables_eq_adjoinRange] at hx
  have hx' : x ∈ adjoinRange K' w := hx
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨U, rfl⟩ := (AlgHom.mem_range _).1 hr
  obtain ⟨V, rfl⟩ := (AlgHom.mem_range _).1 hs
  have key : ∀ G : MvPolynomial (Fin m) K',
      MvPolynomial.aeval w G = MvPolynomial.eval w (G.map K'.subtype) := fun G => by
    rw [MvPolynomial.eval_map]; rfl
  have hc : ∀ (G : MvPolynomial (Fin m) K') I, (G.map K'.subtype).coeff I ∈ K' := fun G I => by
    rw [MvPolynomial.coeff_map]; exact (G.coeff I).2
  by_cases h0 : MvPolynomial.aeval w V = 0
  · refine ⟨0, 1, fun I => by simp [K'.zero_mem], fun I => ?_, by simp, ?_⟩
    · rw [MvPolynomial.coeff_one]; split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    · simp [h0]
  · refine ⟨U.map K'.subtype, V.map K'.subtype, hc U, hc V, by rwa [← key], ?_⟩
    rw [← key, ← key]

end

theorem memTateAlgebra_of_mem_closure_adjoinVariables {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (hR : DeckTransformations.ExistsNormOneRetraction.{u}) (P K' Kc : Subfield H) (m : ℕ) (w : Fin m → H) (hK'P : K' ≤ P)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') (hG : DeckTransformations.IsGaussVariables P w)
    (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) (a : H) (haK : a ∈ Kc)
    (haT : DeckTransformations.MemTateAlgebra P w 1 a) : DeckTransformations.MemTateAlgebra K' w 1 a := by
  obtain ⟨π, hπ1, hπ⟩ := hR H K' hsph
  obtain ⟨c, hc, hcP, rfl⟩ := haT
  refine ⟨mapCoeffsLinear π c, isRestricted_mapCoeffsLinear π hπ hc, fun I => ⟨(π _).2, (hπ _).trans (hcP I).2⟩, ?_⟩
  have hw := hG.1
  set a := Desingularization.NonarchimedeanAnalysis.evalTsum w c with ha
  set b := Desingularization.NonarchimedeanAnalysis.evalTsum w (mapCoeffsLinear π c) with hb
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_eq_norm]
  have haK' : a ∈ closure (DeckTransformations.adjoinVariables K' w : Set H) := by rw [← hKc]; exact haK
  obtain ⟨x, hx, hax⟩ := Metric.mem_closure_iff.1 haK' ε hε
  obtain ⟨U, V, hU, hV, hv0, rfl⟩ := exists_eq_eval_div_eval_of_mem_adjoinVariables hx
  set u := MvPolynomial.eval w U
  set v := MvPolynomial.eval w V
  have hUr := isRestricted_coe_mvPolynomial U
  have hVr := isRestricted_coe_mvPolynomial V
  have hUc : ∀ I, coeff I (U : MvPowerSeries (Fin m) H) ∈ K' := fun I => by
    rw [MvPolynomial.coeff_coe]; exact hU I
  have hVc : ∀ I, coeff I (V : MvPowerSeries (Fin m) H) ∈ K' := fun I => by
    rw [MvPolynomial.coeff_coe]; exact hV I
  set d := c * (V : MvPowerSeries (Fin m) H) - (U : MvPowerSeries (Fin m) H)
  have hd : Desingularization.NonarchimedeanAnalysis.IsRestricted d := isRestricted_sub (isRestricted_mul hc hVr) hUr
  have hdP : ∀ I, coeff I d ∈ P := fun I => by
    simp only [d, map_sub, coeff_mul]
    exact P.sub_mem (P.sum_mem fun p _ => P.mul_mem (hcP _).1 (hK'P (hVc _))) (hK'P (hUc I))
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum w d = a * v - u := by
    simp only [d]
    rw [evalTsum_sub hw (isRestricted_mul hc hVr) hUr, evalTsum_mul hw hc hVr, evalTsum_coe_mvPolynomial, evalTsum_coe_mvPolynomial]
  have hprj : mapCoeffsLinear π d = mapCoeffsLinear π c * (V : MvPowerSeries (Fin m) H) - (U : MvPowerSeries (Fin m) H) := by
    simp only [d]
    rw [mapCoeffsLinear_sub, mapCoeffsLinear_mul π _ _ hVc, mapCoeffsLinear_eq_self π hπ1 _ hUc]
  have hevp : Desingularization.NonarchimedeanAnalysis.evalTsum w (mapCoeffsLinear π d) = b * v - u := by
    rw [hprj, evalTsum_sub hw (isRestricted_mul (isRestricted_mapCoeffsLinear π hπ hc) hVr) hUr,
      evalTsum_mul hw (isRestricted_mapCoeffsLinear π hπ hc) hVr, evalTsum_coe_mvPolynomial, evalTsum_coe_mvPolynomial]
  have hle := norm_evalTsum_mapCoeffsLinear_le π hG hπ hd hdP
  rw [hev, hevp] at hle
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖a * v - u‖ ≤ ε * ‖v‖ := by
    have e : a * v - u = (a - u / v) * v := by field_simp
    rw [e, norm_mul]
    have : ‖a - u / v‖ ≤ ε := by rw [← dist_eq_norm]; exact hax.le
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have h2 : ‖(a - b) * v‖ ≤ ε * ‖v‖ := by
    have e : (a - b) * v = (a * v - u) - (b * v - u) := by ring
    rw [e]
    exact (norm_sub_le_max _ _).trans (max_le h1 (hle.trans h1))
  rw [norm_mul, ← norm_neg, neg_sub] at h2
  exact le_of_mul_le_mul_right h2 hvpos

end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

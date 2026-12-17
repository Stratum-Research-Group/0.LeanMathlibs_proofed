import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameRelationSeries
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.PivotBasisDehomogenization

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

noncomputable def truncTotalDegree (d : ℕ) (G : MvPowerSeries (Fin m) E) : MvPolynomial (Fin m) E :=
  ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin m) d).toFinset, MvPolynomial.monomial α (MvPowerSeries.coeff α G)

lemma coeff_truncTotalDegree (d : ℕ) (G : MvPowerSeries (Fin m) E) (α : Fin m →₀ ℕ) :
    MvPolynomial.coeff α (truncTotalDegree d G) = if α.degree ≤ d then MvPowerSeries.coeff α G else 0 := by
  classical
  rw [truncTotalDegree, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

lemma totalDegree_truncTotalDegree_le (d : ℕ) (G : MvPowerSeries (Fin m) E) : (truncTotalDegree d G).totalDegree ≤ d := by
  rw [truncTotalDegree]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hα
  exact hα

lemma coeff_coe_truncTotalDegree (d : ℕ) (G : MvPowerSeries (Fin m) E) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α ((truncTotalDegree d G : MvPolynomial (Fin m) E) : MvPowerSeries (Fin m) E) =
      if α.degree ≤ d then MvPowerSeries.coeff α G else 0 := by
  rw [MvPolynomial.coeff_coe, coeff_truncTotalDegree]

lemma exists_norm_coeff_le_lt_one_of_isRestricted {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (P : (σ →₀ ℕ) → Prop)
    (h : ∀ I, P I → ‖MvPowerSeries.coeff I f‖ < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ I, P I → ‖MvPowerSeries.coeff I f‖ ≤ c := by
  classical
  set S := (hf (1/2) (by norm_num)).toFinset.filter P with hS
  by_cases hne : S.Nonempty
  · obtain ⟨I0, hI0, hmax⟩ := Finset.exists_max_image S (fun I => ‖MvPowerSeries.coeff I f‖) hne
    have hI0P : P I0 := (Finset.mem_filter.1 hI0).2
    refine ⟨max (1/2) ‖MvPowerSeries.coeff I0 f‖, by positivity, max_lt (by norm_num) (h I0 hI0P), fun I hI => ?_⟩
    by_cases hb : 1/2 ≤ ‖MvPowerSeries.coeff I f‖
    · have : I ∈ S := Finset.mem_filter.2 ⟨by simpa using hb, hI⟩
      exact le_max_of_le_right (hmax I this)
    · exact le_max_of_le_left (le_of_lt (not_le.1 hb))
  · refine ⟨1/2, by norm_num, by norm_num, fun I hI => ?_⟩
    by_contra hb
    push Not at hb
    exact hne ⟨I, Finset.mem_filter.2 ⟨by simpa using hb.le, hI⟩⟩

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

theorem exists_lift_totalDegree_le_of_mem_reducedIdeal (hI : F.ReducedIdealEqWithUnit) {Gb : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)} (hGb : Gb ∈ F.Ibar) :
    ∃ (G0 : MvPolynomial (Fin F.m) E) (q : Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : MvPowerSeries (Fin F.m) E)
      (c : ℝ), (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q0 ∧ 0 ≤ c ∧ c < 1 ∧
      (∀ α, ‖MvPolynomial.coeff α G0‖ ≤ 1) ∧ G0.totalDegree ≤ F.dg ∧
      Desingularization.NonarchimedeanAnalysis.IsReduction (G0 : MvPowerSeries (Fin F.m) E) Gb ∧
      ∀ J, ‖MvPowerSeries.coeff J ((G0 : MvPowerSeries (Fin F.m) E) -
        (∑ i, q i * F.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)))‖ ≤ c := by
  classical
  obtain ⟨hdeg, G, hGi, hGr, ⟨q, q0, hq, hq0, hGe⟩, hRed⟩ := (hI Gb).1 hGb
  have htail : ∀ J, F.dg < J.degree → ‖MvPowerSeries.coeff J G‖ < 1 := by
    intro J hJ
    obtain ⟨a, ha, hb⟩ := hRed J
    have hz : Gb.coeff J = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hdeg hJ)
    rw [hz] at hb
    rw [← ha]; exact (residue_eq_zero_iff_norm_lt_one a).1 hb
  obtain ⟨c, hc0, hc1, hc⟩ := exists_norm_coeff_le_lt_one_of_isRestricted hGr (fun J => F.dg < J.degree) htail
  refine ⟨truncTotalDegree F.dg G, q, q0, c, hq, hq0, hc0, hc1, fun α => ?_, totalDegree_truncTotalDegree_le _ _, ?_, fun J => ?_⟩
  · rw [coeff_truncTotalDegree]; split_ifs
    · exact hGi α
    · simp
  · intro J
    by_cases hJ : J.degree ≤ F.dg
    · obtain ⟨a, ha, hb⟩ := hRed J
      exact ⟨a, by rw [ha, coeff_coe_truncTotalDegree, if_pos hJ], hb⟩
    · refine ⟨0, by rw [coeff_coe_truncTotalDegree, if_neg hJ]; rfl, ?_⟩
      rw [map_zero, MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hdeg (not_le.1 hJ))]
  · rw [← hGe, map_sub, coeff_coe_truncTotalDegree]
    split_ifs with hJ
    · rw [sub_self, norm_zero]; exact hc0
    · rw [zero_sub, norm_neg]; exact hc J (not_le.1 hJ)

end

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E] [NormedField H] [IsUltrametricDist H]

lemma isReduction_map (τ : E →+* H) (hτ : ∀ y, ‖τ y‖ = ‖y‖) {σ : Type} {x : MvPowerSeries σ E}
    {G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)} (h : Desingularization.NonarchimedeanAnalysis.IsReduction x G) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (MvPowerSeries.map τ x) (MvPolynomial.map (Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.residueFieldMap τ hτ) G) := fun I => by
  obtain ⟨a, ha, hb⟩ := h I
  refine ⟨Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.valuationSubringMap τ hτ a, ?_, ?_⟩
  · rw [Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.coe_valuationSubringMap, MvPowerSeries.coeff_map, ha]
  · rw [MvPolynomial.coeff_map, ← hb, Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.residueFieldMap_residue]

lemma coeff_eq_residue_of_isReduction {σ : Type} {x : MvPowerSeries σ H} {G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField H)} (h : Desingularization.NonarchimedeanAnalysis.IsReduction x G) (I : σ →₀ ℕ)
    (hI : ‖MvPowerSeries.coeff I x‖ ≤ 1) :
    G.coeff I = IsLocalRing.residue (normValuationSubring H) ⟨MvPowerSeries.coeff I x, mem_normValuationSubring_iff.2 hI⟩ := by
  obtain ⟨a, ha, hb⟩ := h I
  rw [← hb]; congr 1; exact Subtype.ext ha

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma isRestricted_coe_mvPolynomial {σ : Type} (g : MvPolynomial σ H) : Desingularization.NonarchimedeanAnalysis.IsRestricted (g : MvPowerSeries σ H) :=
  fun δ hδ => g.support.finite_toSet.subset fun I hI => by
    have hI' : δ ≤ ‖MvPowerSeries.coeff I (g : MvPowerSeries σ H)‖ := hI
    by_contra hn
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hn, norm_zero] at hI'
    linarith

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ) {H : Type u} [NormedField H] [IsUltrametricDist H]

theorem exists_lift_of_mem_reducedIdeal (hI : F.ReducedIdealEqWithUnit) (τ : E →+* H) (hτ : ∀ y, ‖τ y‖ = ‖y‖)
    (Gb : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (hGb : Gb ∈ F.Ibar) :
    ∃ g : MvPolynomial (Fin F.m) H, (∀ α, ‖g.coeff α‖ ≤ 1) ∧ g.totalDegree ≤ F.dg ∧
      F.residueNormModXZeroSubOne τ (g : MvPowerSeries (Fin F.m) H) < 1 ∧
      Desingularization.NonarchimedeanAnalysis.IsReduction (g : MvPowerSeries (Fin F.m) H) (MvPolynomial.map (Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.residueFieldMap τ hτ) Gb) := by
  obtain ⟨G0, q, q0, c, hq, hq0, hc0, hc1, hGi, hGd, hGr, hGc⟩ := exists_lift_totalDegree_le_of_mem_reducedIdeal F hI hGb
  refine ⟨MvPolynomial.map τ G0, fun α => ?_, (totalDegree_map_le τ G0).trans hGd, ?_, ?_⟩
  · rw [MvPolynomial.coeff_map, hτ]; exact hGi α
  · refine lt_of_le_of_lt (residueNormModXZeroSubOne_le F τ _ (fun i => -MvPowerSeries.map τ (q i)) (-MvPowerSeries.map τ q0)
      (fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg (isRestricted_map τ hτ (hq i)))
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg (isRestricted_map τ hτ hq0)) hc0 fun J => ?_) hc1
    have e : ((MvPolynomial.map τ G0 : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) +
        ∑ i, -MvPowerSeries.map τ (q i) * MvPowerSeries.map τ (F.relationsAtZero i) +
        -MvPowerSeries.map τ q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) =
        MvPowerSeries.map τ ((G0 : MvPowerSeries (Fin F.m) E) -
          (∑ i, q i * F.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1))) := by
      rw [coe_mvPolynomial_map]
      simp only [map_sub, map_add, map_sum, map_mul, map_one, MvPowerSeries.map_X, neg_mul,
        Finset.sum_neg_distrib]
      ring
    rw [e, MvPowerSeries.coeff_map, hτ]; exact hGc J
  · rw [coe_mvPolynomial_map]; exact isReduction_map τ hτ hGr

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ) {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma exists_bound_lt_one {d : ℕ} (c : Fin d → ℝ) (h : ∀ s, c s < 1) :
    ∃ cm : ℝ, 0 ≤ cm ∧ cm < 1 ∧ ∀ s, c s ≤ cm := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; exact ⟨0, le_rfl, one_pos, fun s => s.elim0⟩
  · obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ c ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact ⟨max 0 (c s0), le_max_left _ _, max_lt one_pos (h s0), fun s => le_max_of_le_right (hs0 s (Finset.mem_univ _))⟩

theorem mem_spanMap_reducedIdeal_of_residueNorm_lt_one [CompleteSpace H] (hI : F.ReducedIdealEqWithUnit) (τ : E →+* H) (hτ : ∀ y, ‖τ y‖ = ‖y‖) (hON : F.PreservesOrthonormalWithUnit τ)
    (g : MvPolynomial (Fin F.m) H) (hg1 : ∀ α, ‖g.coeff α‖ ≤ 1) (hgd : g.totalDegree ≤ F.dg)
    (hres : F.residueNormModXZeroSubOne τ (g : MvPowerSeries (Fin F.m) H) < 1) (Gb : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField H))
    (hR : Desingularization.NonarchimedeanAnalysis.IsReduction (g : MvPowerSeries (Fin F.m) H) Gb) :
    Gb ∈ WoundFrames.spanMap (Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.residueFieldMap τ hτ) F.Ibar := by
  classical
  set φ := Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.residueFieldMap τ hτ with hφ
  obtain ⟨d, Gbs, β, hGbI, hpiv, hsp⟩ := exists_pivotBasis_reducedIdeal F hI
  have hGbdeg : ∀ s, (Gbs s).totalDegree ≤ F.dg := fun s => ((hI _).1 (hGbI s)).1
  choose G0 q q0 c hq hq0 hc0 hc1 hG0i hG0d hG0r hG0c using fun s => exists_lift_totalDegree_le_of_mem_reducedIdeal F hI (hGbI s)
  obtain ⟨G0', c', hc'0, hc'1, hG0'd, hG0'i, hG0'r, hpiv', hdiff, -⟩ :=
    exists_pivot_normalized_lift Gbs β hpiv hGbdeg G0 hG0d hG0i hG0r
  obtain ⟨cm, hcm0, hcm1, hcm⟩ := exists_bound_lt_one c hc1
  set cs : Fin d → H := fun s => g.coeff (β s) with hcs
  have hcs1 : ∀ s, ‖cs s‖ ≤ 1 := fun s => hg1 _
  set rem : MvPolynomial (Fin F.m) H :=
    g - ∑ s, MvPolynomial.C (cs s) * MvPolynomial.map τ (G0' s) with hrem
  have hremcoeff : ∀ α, rem.coeff α = g.coeff α - ∑ s, cs s * τ ((G0' s).coeff α) := fun α => by
    rw [hrem, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  have := instNonemptySubtypeProdMvPowerSeries F (H := H)
  have hres' := hres
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne at hres'
  obtain ⟨qq, hqq⟩ := exists_lt_of_ciInf_lt hres'
  set A := Desingularization.NonarchimedeanAnalysis.supNorm ((g : MvPowerSeries (Fin F.m) H) + ∑ i, qq.1.1 i * MvPowerSeries.map τ (F.relationsAtZero i) +
    qq.1.2 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) with hA
  have hgrep_r : Desingularization.NonarchimedeanAnalysis.IsRestricted ((g : MvPowerSeries (Fin F.m) H) + ∑ i, qq.1.1 i * MvPowerSeries.map τ (F.relationsAtZero i) +
      qq.1.2 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add
      (isRestricted_coe_mvPolynomial g)
      (isRestricted_sum _ _ fun i _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (qq.2.1 i) (isRestricted_map τ hτ (isRestricted_relationsAtZero F i))))
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul qq.2.2 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub (isRestricted_monomial _ _)
        (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C 1)))
  have hAJ : ∀ J, ‖MvPowerSeries.coeff J ((g : MvPowerSeries (Fin F.m) H) +
      ∑ i, qq.1.1 i * MvPowerSeries.map τ (F.relationsAtZero i) + qq.1.2 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1))‖ ≤ A :=
    fun J => le_ciSup (bddAbove_norm_coeff_of_isRestricted hgrep_r) J
  set Bd := max A (max cm c') with hBd
  have hBd1 : Bd < 1 := max_lt hqq (max_lt hcm1 hc'1)
  have hBd0 : 0 ≤ Bd := le_max_of_le_right (le_max_of_le_left hcm0)
  have hremres : F.residueNormModXZeroSubOne τ (rem : MvPowerSeries (Fin F.m) H) ≤ Bd := by
    refine residueNormModXZeroSubOne_le F τ _
      (fun i => qq.1.1 i + ∑ s, MvPowerSeries.C (cs s) * MvPowerSeries.map τ (q s i))
      (qq.1.2 + ∑ s, MvPowerSeries.C (cs s) * MvPowerSeries.map τ (q0 s))
      (fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (qq.2.1 i) (isRestricted_sum _ _ fun s _ =>
        Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_map τ hτ (hq s i))))
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add qq.2.2 (isRestricted_sum _ _ fun s _ =>
        Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_map τ hτ (hq0 s))))
      hBd0 fun J => ?_
    have e : (rem : MvPowerSeries (Fin F.m) H) +
        ∑ i, (qq.1.1 i + ∑ s, MvPowerSeries.C (cs s) * MvPowerSeries.map τ (q s i)) *
          MvPowerSeries.map τ (F.relationsAtZero i) +
        (qq.1.2 + ∑ s, MvPowerSeries.C (cs s) * MvPowerSeries.map τ (q0 s)) *
          (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) =
        ((g : MvPowerSeries (Fin F.m) H) + ∑ i, qq.1.1 i * MvPowerSeries.map τ (F.relationsAtZero i) +
          qq.1.2 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) +
        ∑ s, MvPowerSeries.C (cs s) * MvPowerSeries.map τ
          ((∑ i, q s i * F.relationsAtZero i + q0 s * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) -
            (G0' s : MvPowerSeries (Fin F.m) E)) := by
      have hc : (rem : MvPowerSeries (Fin F.m) H) = (g : MvPowerSeries (Fin F.m) H) -
          ∑ s, MvPowerSeries.C (cs s) * MvPowerSeries.map τ (G0' s : MvPowerSeries (Fin F.m) E) := by
        have hr : ∀ P : MvPolynomial (Fin F.m) H, (P : MvPowerSeries (Fin F.m) H) =
            (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial (Fin F.m) H →+* MvPowerSeries (Fin F.m) H) P :=
          fun _ => rfl
        rw [hrem, hr, map_sub, map_sum]
        simp only [← hr, MvPolynomial.coe_mul, MvPolynomial.coe_C, coe_mvPolynomial_map]
      rw [hc]
      simp only [map_sub, map_add, map_sum, map_mul, map_one, MvPowerSeries.map_X, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul, mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i s => MvPowerSeries.C (cs s) * MvPowerSeries.map τ (q s i) *
        MvPowerSeries.map τ (F.relationsAtZero i))]
      simp only [mul_assoc]
      ring
    rw [e, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hAJ J).trans (le_max_left _ _)) ?_)
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hBd0 fun s _ => ?_
    rw [MvPowerSeries.coeff_C_mul, norm_mul, MvPowerSeries.coeff_map, hτ]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hcs1 s)).trans ?_
    have h1 : MvPowerSeries.coeff J ((∑ i, q s i * F.relationsAtZero i + q0 s * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) -
        (G0' s : MvPowerSeries (Fin F.m) E)) =
        -MvPowerSeries.coeff J ((G0 s : MvPowerSeries (Fin F.m) E) -
          (∑ i, q s i * F.relationsAtZero i + q0 s * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1))) +
        MvPolynomial.coeff J (G0 s - G0' s) := by
      rw [MvPolynomial.coeff_sub, map_sub, map_sub, ← MvPolynomial.coeff_coe, ← MvPolynomial.coeff_coe]
      ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]; exact ((hG0c s J).trans (hcm s)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hdiff s J).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpivrem : ∀ t, MvPolynomial.coeff (β t) rem = 0 := by
    intro t
    rw [hremcoeff]
    simp only [hpiv', apply_ite τ, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hcs, sub_self]
  have hremdeg : rem.totalDegree ≤ F.dg := by
    rw [hrem]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hgd ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_map_le τ _).trans (hG0'd s)
  have hremlt : ∀ α, ‖rem.coeff α‖ < 1 := by
    intro α
    by_cases hα : α ∈ rem.support
    swap
    · rw [MvPolynomial.notMem_support_iff.1 hα, norm_zero]; exact one_pos
    set S := rem.support with hSd
    let e := S.equivFin
    let a : Fin S.card → Fin F.m →₀ ℕ := fun r => (e.symm r).1
    have ha_inj : Function.Injective a := fun r1 r2 h12 => e.symm.injective (Subtype.ext h12)
    have hnp : ∀ r t, a r ≠ β t := fun r t h => by
      have hm : a r ∈ S := (e.symm r).2
      rw [h] at hm; exact (MvPolynomial.mem_support_iff.1 hm) (hpivrem t)
    have hdegA : ∀ r, ((a r).sum fun _ e => e) ≤ F.dg := fun r =>
      (MvPolynomial.le_totalDegree (e.symm r).2).trans hremdeg
    have hc : ∀ r, CoeffNormLeOne (MvPowerSeries.monomial (a r) (1 : E)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.monomial (a r) (1 : E)) :=
      fun r => ⟨fun I => by rw [MvPowerSeries.coeff_monomial]; split_ifs <;> simp, isRestricted_monomial _ _⟩
    have hON' := hON S.card (fun r => MvPowerSeries.monomial (a r) (1 : E)) hc
      (fun b r => norm_le_residueNormModXZeroSubOne_of_not_pivot F hI Gbs β hsp a ha_inj hnp hdegA b r) (fun r => MvPolynomial.coeff (a r) rem)
      (e ⟨α, hα⟩)
    have hae : a (e ⟨α, hα⟩) = α := by simp [a]
    rw [hae] at hON'
    have hmono : ∀ (β : Fin F.m →₀ ℕ) (c : H), MvPowerSeries.C c * MvPowerSeries.map τ
        (MvPowerSeries.monomial β (1 : E)) = MvPowerSeries.monomial β c := by
      intro β c; ext J
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_monomial,
        MvPowerSeries.coeff_monomial]
      split_ifs <;> simp
    have hsum : ∑ r, MvPowerSeries.C (MvPolynomial.coeff (a r) rem) * MvPowerSeries.map τ
        (MvPowerSeries.monomial (a r) (1 : E)) = (rem : MvPowerSeries (Fin F.m) H) := by
      simp only [hmono]
      rw [Equiv.sum_comp e.symm (fun x : S => MvPowerSeries.monomial x.1 (MvPolynomial.coeff x.1 rem)),
        Finset.sum_coe_sort S (fun x => MvPowerSeries.monomial x (MvPolynomial.coeff x rem))]
      conv_rhs => rw [rem.as_sum]
      rw [show ((∑ v ∈ rem.support, MvPolynomial.monomial v (MvPolynomial.coeff v rem) :
          MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) = MvPolynomial.coeToMvPowerSeries.ringHom
          (∑ v ∈ rem.support, MvPolynomial.monomial v (MvPolynomial.coeff v rem)) from rfl, map_sum]
      exact Finset.sum_congr rfl fun v _ => (MvPolynomial.coe_monomial _ _).symm
    rw [hsum] at hON'
    exact lt_of_le_of_lt hON' (lt_of_le_of_lt hremres hBd1)
  have hGbeq : Gb = ∑ s, IsLocalRing.residue (normValuationSubring H) ⟨cs s, mem_normValuationSubring_iff.2 (hcs1 s)⟩ • MvPolynomial.map φ (Gbs s) := by
    ext α
    have hgα : ‖MvPowerSeries.coeff α (g : MvPowerSeries (Fin F.m) H)‖ ≤ 1 := by
      rw [MvPolynomial.coeff_coe]; exact hg1 α
    rw [coeff_eq_residue_of_isReduction hR α hgα, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul]
    have hGα : ∀ s, (Gbs s).coeff α = IsLocalRing.residue (normValuationSubring E)
        ⟨(G0' s).coeff α, mem_normValuationSubring_iff.2 (hG0'i s α)⟩ := fun s => by
      have := coeff_eq_residue_of_isReduction (H := E) (hG0'r s) α (by rw [MvPolynomial.coeff_coe]; exact hG0'i s α)
      rw [this]
      congr 1
    simp only [hGα, hφ, Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.residueFieldMap_residue, ← map_mul, ← map_sum]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
    have hco : (((⟨MvPowerSeries.coeff α (g : MvPowerSeries (Fin F.m) H), mem_normValuationSubring_iff.2 hgα⟩ : normValuationSubring H) -
        ∑ s, (⟨cs s, mem_normValuationSubring_iff.2 (hcs1 s)⟩ : normValuationSubring H) * Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.valuationSubringMap τ hτ
          ⟨(G0' s).coeff α, mem_normValuationSubring_iff.2 (hG0'i s α)⟩ : normValuationSubring H) : H) = rem.coeff α := by
      rw [hremcoeff]
      rw [← subtype_normValuationSubring_apply]
      simp only [map_sub, map_sum, map_mul, subtype_normValuationSubring_apply, Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction.coe_valuationSubringMap, MvPolynomial.coeff_coe]
    rw [hco]; exact hremlt α
  rw [hGbeq]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Gbs s, hGbI s, rfl⟩)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame

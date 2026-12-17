import Foliation.Curves.Local.NormalModule.UnboundedCaseEvBound

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_le_one_of_nu_nonneg {a : Ω} (h : (0 : EReal) ≤ addVal a) : ‖a‖ ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, norm_zero]; exact zero_le_one
  rw [nu_eq_neg_log_norm ha] at h
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have := EReal.coe_nonneg.1 h
  exact (Real.log_nonpos_iff hp.le).1 (by linarith)

theorem norm_lt_one_of_nu_pos {a : Ω} (h : (0 : EReal) < addVal a) : ‖a‖ < 1 := by
  by_cases ha : a = 0
  · rw [ha, norm_zero]; exact zero_lt_one
  rw [nu_eq_neg_log_norm ha] at h
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have := EReal.coe_pos.1 h
  exact (Real.log_neg_iff hp).1 (by linarith)

theorem addValReal_mem_divisibleValueGroup (hD1 : ValueGroupAndRankBounds K F) (a : Ω) : addValReal a ∈ divisibleValueGroup K := by
  by_cases ha : a = 0
  · rw [ha]; unfold addValReal; simp
  · exact hD1.1 a ha

namespace DenseBlockData

theorem coeffDerivativeSet_finite' (S : DenseBlockData F) : S.coeffDerivativeSet.Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

theorem coeffDerivativeSet_mem_Ka (S : DenseBlockData F) (hF : F.IsMonomialFrame) (hRf : ∀ i, S.flatChart.exponent i ∈ divisibleValueGroup K)
    (hxKa : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K) {h : Ω} (hh : h ∈ S.coeffDerivativeSet) : h ∈ algClosureInCompletion K := by
  have hf : ∀ x, S.allCoeffs x ∈ algClosureInCompletion K := by
    rintro (e | l)
    · rcases e with i | j | p
      · exact div_mem (S.derivationFn_mem_ka _) (hxKa _ (hRf i))
      · exact S.derivationFn_mem_ka _
      · exact S.derivationFn_mem_ka _
    · exact S.derivationFn_mem_ka _
  rcases hh with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
  · exact hf x
  · exact S.partialDenseFn_mem_ka _ _
  · exact S.partialDenseFn_mem_ka _ _

end DenseBlockData

theorem ereal_nonneg_add_of_neg_le {C : ℝ} {x : EReal} (h : ((-C : ℝ) : EReal) ≤ x) : (0 : EReal) ≤ (C : EReal) + x := by
  have := add_le_add_left h (C : EReal)
  rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_comm] at this
  exact this

namespace DenseBlockData

open Classical in
theorem exists_admissible_chart_rescaled_good (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hL4p : BlockRingHenselisationAndEvaluation K F) (hLF1 : FiniteSetInBlockRingOfFine K F) (hLF2 : BlockRingHenselisationOverHenselianBase K F)
    (hOC : ExistsChartWithRequirements K F) (hD1 : ValueGroupAndRankBounds K F) (hL1c : MonomialExpansionFacts K F)
    (C e : ℝ) (hC3L3 : ∀ zd c, S.AdmissibleChartFrames C 0 zd c) (hC3L4 : ∀ zd, S.DerivationDecomposition C zd)
    (hC3L6 : ∀ zd, S.DhatGrowthBounds C zd) (hC3L13 : ∀ zd c, S.ApproxConnectionMatrixBounds C 0 zd c)
    (hCB : S.IsCoeffBound C) (he : e ∈ divisibleValueGroup K) (heE : ∀ l, (e : EReal) ≤ addVal (S.derivationDefect l)) (l0 : Fin S.trdeg)
    (hl0 : addVal (S.derivationDefect l0) = e)
    (hzint : ∀ l, ‖S.denseBlock l‖ ≤ 1) (Top : Finset Ω) (hTop : (↑Top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K)) :
    ∃ rho0 : ℝ, 0 ≤ rho0 ∧
      ∀ M : ℝ, M ∈ divisibleValueGroup K → rho0 < M → ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal) →
      ∀ zd : BlockData Ω S.trdeg, S.IsValidDenseData zd → (∀ l, zd.radius l = M) →
      ∀ Q : S.LowerLevelRequirements, Q.IsValid →
        ∃ c : TowerChart F S.towerSnocDense, S.IsAdmissibleChart C 0 zd c ∧ Q.IsMetBy c.restrict ∧ (↑Top : Set Ω) ⊆ c.stageRing S.towerSnocDense.numBlocks ∧
          (∀ Cev : ℝ, Cev ∈ divisibleValueGroup K → 0 ≤ Cev → (∀ l, F.valuePow Cev * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd) →
            S.UnboundedChartRequirement C M e Cev zd c) ∧
          S.RescaledDerivationGoodWithUnit M e zd c := by
  haveI : CharZero k := hS.standard.1.1
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT : S.tower.IsBlockTower F := hS.tower_maxThick.1
  have hTh : S.tower.IsThick F := hS.tower_maxThick.2.1
  have hRfc := hS.flatChart_isChart
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hC0 : 0 ≤ C := hCB.2.1
  have hc2 : 0 < S.trdeg := hL1.1.1
  have hbase : IsBaseField F S.towerTopField := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hL0LJ : frameFieldAlgClosure F ≤ S.towerTopField := hbase.2.1
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hL0LJ (hB.1 γ hγ)
  have hxKa : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K := fun γ hγ => hLJKa (hxLJ γ hγ)
  have hKaeq : relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) = algClosureInCompletion K := (S.tower.L_snoc_J S.denseBlock F).symm.trans hL1.2.2

  obtain ⟨S1, hS1def⟩ : ∃ S1 : Finset Ω,
      S1 = (S.coeffDerivativeSet_finite'.toFinset.image fun h => F.valuePow C * h) ∪ Top := ⟨_, rfl⟩
  have hFFS1 : ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ S1 := fun h hh => by
    rw [hS1def]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨h, S.coeffDerivativeSet_finite'.mem_toFinset.2 hh, rfl⟩)
  have hTopS1 : ∀ h ∈ Top, h ∈ S1 := fun h hh => by rw [hS1def]; exact Finset.mem_union_right _ hh
  have hS1 : (↑S1 : Set Ω) ⊆ normLeOneIn (relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock)) := by
    rw [hKaeq]
    intro x hx
    rw [hS1def] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
      have hhFF : h ∈ S.coeffDerivativeSet := S.coeffDerivativeSet_finite'.mem_toFinset.1 hh
      refine ⟨mul_mem (hxKa C hCg) (S.coeffDerivativeSet_mem_Ka hF hRfc.isBaseChart.exponent_mem hxKa hhFF),
        norm_le_one_of_nu_nonneg ?_⟩
      rw [nu_mul, nu_xpow_eq_real_coe hF hCg]
      exact ereal_nonneg_add_of_neg_le (hCB.2.2 h hhFF)
    · exact hTop hx
  obtain ⟨g0, -, rho0', hLF1'⟩ := hLF1 S.towerTopField hbase S.denseBlock hL1.1 S1 hS1
  refine ⟨max rho0' 0, le_max_right _ _, ?_⟩
  intro M hM hMr hMbig zd hzd hρ Q hQ
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hfine : IsFineForThresholds S.towerTopField S.denseBlock zd g0 rho0' := fun t =>
    ⟨fun hb => absurd (hL1.2.1 t) hb,
      fun _ => by rw [hρ t]; exact lt_of_le_of_lt (le_max_left _ _) hMr⟩
  have hS1Az : (↑S1 : Set Ω) ⊆ S.denseHenselAlgebra zd := hLF1' zd hzd hfine
  have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hMr
  have haOL : ∀ l, zd.center l ∈ normLeOneIn S.towerTopField := by
    intro l
    refine ⟨(hzd' l).1, ?_⟩
    have h1 : ‖S.denseBlock l - zd.center l‖ < 1 :=
      norm_lt_one_of_nu_pos (lt_trans (EReal.coe_lt_coe_iff.2 hM0) (hρ l ▸ (hzd' l).2.2))
    have : zd.center l = S.denseBlock l + -(S.denseBlock l - zd.center l) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hzint l) (by rw [norm_neg]; exact h1.le))

  have hLF2' := (hLF2 S.towerTopField hbase S.denseBlock hL1.1 zd hzd).2
  have hex2 : ∀ h ∈ S1, ∃ T0 : Finset Ω, (↑T0 : Set Ω) ⊆ normLeOneIn S.towerTopField ∧
      ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn S.towerTopField → IsDominatedHenselianSubring B → IsIntegrallyClosed B →
        (↑T0 : Set Ω) ⊆ B → h ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (zd.normalizedCoord F S.denseBlock)) :=
    fun h hh => hLF2' h (hS1Az hh)
  choose! Tf hTfOL hTf using hex2

  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ∑ x : S.FlatCoordIndex × Fin S.trdeg, |addValReal (derivationToFun (S.basisDerivation x.1) (zd.center x.2))| :=
    ⟨_, rfl⟩
  have hβg : β ∈ divisibleValueGroup K := hβdef ▸ sum_mem fun x _ => abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hD1 _)
  have hβ0 : 0 ≤ β := hβdef ▸ Finset.sum_nonneg fun x _ => abs_nonneg _
  have hθaOL : ∀ e' l, F.valuePow β * derivationToFun (S.basisDerivation e') (zd.center l) ∈ normLeOneIn S.towerTopField := by
    intro e' l
    refine ⟨S.towerTopField.mul_mem (hxLJ β hβg) (derivationToFun_mem _ _), norm_le_one_of_nu_nonneg ?_⟩
    rw [nu_mul, nu_xpow_eq_real_coe hF hβg]
    by_cases h0 : derivationToFun (S.basisDerivation e') (zd.center l) = 0
    · rw [h0, nu_zero, EReal.coe_add_top]; exact le_top
    rw [nu_eq_neg_log_norm h0, ← EReal.coe_add]
    refine EReal.coe_nonneg.2 ?_
    have h1 : |addValReal (derivationToFun (S.basisDerivation e') (zd.center l))| ≤ β := by
      rw [hβdef]
      exact Finset.single_le_sum (f := fun x : S.FlatCoordIndex × Fin S.trdeg => |addValReal (derivationToFun (S.basisDerivation x.1) (zd.center x.2))|)
        (fun x _ => abs_nonneg _) (Finset.mem_univ (e', l))
    have h2 := neg_abs_le (addValReal (derivationToFun (S.basisDerivation e') (zd.center l)))
    unfold addValReal at h1 h2
    linarith
  have hOLAz : normLeOneIn S.towerTopField ⊆ S.denseHenselAlgebra zd := fun x hx => subset_henselizationIn _ (Or.inl hx)
  have hxβAz : F.valuePow β ∈ S.denseHenselAlgebra zd := hOLAz ⟨hxLJ β hβg, norm_xpow_le_one hF hβg hβ0⟩
  have hFFAz : ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ S.denseHenselAlgebra zd := fun h hh => hS1Az (hFFS1 h hh)
  have hCsg : C + β ∈ divisibleValueGroup K := add_mem hCg hβg
  have hCs0 : 0 ≤ C + β := add_nonneg hC0 hβ0
  have hgAz : ∀ l, F.valuePow (C + β) * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd := by
    intro l
    unfold derivationOfDenseDifference
    rw [mul_sub, Finset.mul_sum]
    refine sub_mem ?_ (sum_mem fun e' _ => ?_)
    · have : F.valuePow (C + β) * S.denseCoeff l = F.valuePow β * (F.valuePow C * S.denseCoeff l) := by
        rw [xpow_add_of_mem_divisibleValueGroup hF hCg hβg]; ring
      rw [this]
      exact mul_mem hxβAz (hFFAz _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inr l, rfl⟩)))
    · have : F.valuePow (C + β) * (S.coeff e' * derivationToFun (S.basisDerivation e') (zd.center l)) =
          (F.valuePow C * S.coeff e') * (F.valuePow β * derivationToFun (S.basisDerivation e') (zd.center l)) := by
        rw [xpow_add_of_mem_divisibleValueGroup hF hCg hβg]; ring
      rw [this]
      exact mul_mem (hFFAz _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e', rfl⟩)))
        (hOLAz (hθaOL e' l))

  have hevA := (hL4p S.towerTopField hbase S.denseBlock hL1.1 zd hzd).2.2.2.2.1
  obtain ⟨v, hv⟩ : ∃ v : Fin S.trdeg → Ω, ∀ l, v l = S.denseEval zd (C + β) (S.derivationOfDenseDifference zd l) := ⟨_, fun _ => rfl⟩
  have hvLJ : ∀ l, v l ∈ S.towerTopField := fun l => by
    rw [hv]; exact S.towerTopField.mul_mem (hxLJ _ (neg_mem hCsg)) (hevA.1 _ (hgAz l)).1
  obtain ⟨-, -, -, -, hdec, -⟩ := hL1c
  have hdec' : ∀ l, v l ≠ 0 → ∃ pr : Ω × Ω, pr.1 ∈ residueCoordAlgClosure F ∧ pr.1 ≠ 0 ∧
      0 < addVal pr.2 ∧ v l = pr.1 * F.valuePow (addValReal (v l)) * (1 + pr.2) :=
    fun l hl => (hdec _ hl).exists
  choose! pr hpr using hdec'
  have hγg : ∀ l, addValReal (v l) ∈ divisibleValueGroup K := fun l => addValReal_mem_divisibleValueGroup hD1 _
  have hclLJ : ∀ l, v l ≠ 0 → (pr l).1 ∈ S.towerTopField := fun l hl => hL0LJ (hB.2.1 (hpr l hl).1)
  have hhpLJ : ∀ l, v l ≠ 0 → (pr l).2 ∈ S.towerTopField := by
    intro l hl
    obtain ⟨-, hc0, -, heq⟩ := hpr l hl
    have hx0 := hF.valuePow_ne_zero _ (hγg l)
    have hγl := hγg l
    have hvl := hvLJ l
    generalize addValReal (v l) = γ at heq hx0 hγl
    generalize v l = w at heq hvl
    subst heq
    have : (pr l).2 = (pr l).1 * F.valuePow γ * (1 + (pr l).2) * ((pr l).1 * F.valuePow γ)⁻¹ - 1 := by
      field_simp; ring
    rw [this]
    exact sub_mem (S.towerTopField.mul_mem hvl (inv_mem (S.towerTopField.mul_mem (hclLJ l hl) (hxLJ _ hγl))))
      (one_mem _)
  have hhpN : ∀ l, v l ≠ 0 → ‖(pr l).2‖ < 1 := fun l hl => norm_lt_one_of_nu_pos (hpr l hl).2.2.1

  obtain ⟨Sflat, hSflat⟩ := hRfc.isBaseChart.residueField_fg
  obtain ⟨hQdep, hQReq, hQE, hQEp, hQcs, hQAdmdep, hQAdm, hQfine⟩ := hQ
  let XJ : Finset Ω := S1.biUnion Tf ∪ Finset.univ.image S.flatChart.normalizedCoord ∪ Finset.univ.image zd.center ∪
    (Finset.univ.filter fun l => v l ≠ 0).image fun l => (pr l).2
  let XE : Finset ℝ := Finset.univ.image S.flatChart.exponent ∪ {M, e - M} ∪
    (Finset.univ.filter fun l => v l ≠ 0).image fun l => addValReal (v l)
  let XEp : Finset ℝ := ({C} : Finset ℝ).filter (fun x => 0 < x) ∪
    (Finset.univ.filter fun l => v l ≠ 0 ∧ addValReal (v l) ≠ 0).image (fun l => |addValReal (v l)|) ∪
    (Finset.univ.filter fun l => v l ≠ 0 ∧ e < addValReal (v l)).image (fun l => addValReal (v l) - e)
  let σd : (S.tower.Index → Ω × ℝ) → ℝ := fun d => ∑ p, ((d p).2 - S.flatChart.radius p)
  let dyn : (S.tower.Index → Ω × ℝ) → Finset ℝ := fun d =>
    ({M - e - C - σd d} : Finset ℝ).filter (fun x => 0 < x ∧ x ∈ divisibleValueGroup K)
  let Xcs : Finset Ω := Sflat ∪ (Finset.univ.filter fun l => v l ≠ 0).image fun l => (pr l).1
  let Req' : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω := fun j d =>
    if j = S.tower.numBlocks then Q.requiredElements j d ∪ XJ else Q.requiredElements j d
  let E' : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ := fun j d => if j = 0 then Q.exponents j d ∪ XE else Q.exponents j d
  let Ep' : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ := fun j d =>
    if j = 0 then Q.positiveExponents j d ∪ XEp ∪ dyn d else Q.positiveExponents j d
  let cs' : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω := fun j d =>
    if j = 0 then Q.residueConstants j d ∪ Xcs else Q.residueConstants j d
  have hdep : ∀ j, DependsOnlyAbove j (Req' j) ∧ DependsOnlyAbove j (E' j) ∧ DependsOnlyAbove j (Ep' j) ∧ DependsOnlyAbove j (cs' j) := by
    intro j
    refine ⟨fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => ?_⟩
    · show (if j = S.tower.numBlocks then _ else _) = (if j = S.tower.numBlocks then _ else _)
      rw [(hQdep j).1 d d' hdd]
    · show (if j = 0 then _ else _) = (if j = 0 then _ else _)
      rw [(hQdep j).2.1 d d' hdd]
    · by_cases hj : j = 0
      · subst hj
        have : d = d' := funext fun p => hdd p (Nat.zero_le _)
        rw [this]
      · show (if j = 0 then _ else _) = (if j = 0 then _ else _)
        rw [if_neg hj, if_neg hj]; exact (hQdep j).2.2.1 d d' hdd
    · show (if j = 0 then _ else _) = (if j = 0 then _ else _)
      rw [(hQdep j).2.2.2 d d' hdd]

  have hRfuOL : ∀ p, S.flatChart.normalizedCoord p ∈ normLeOneIn S.towerTopField := fun p =>
    ((hL7 S.tower hT S.flatChart hRfc).2 S.tower.numBlocks le_rfl).1 (chart_R_mono S.flatChart (Nat.succ_le_of_lt p.1.isLt)
      (chart_u_mem_R_succ S.flatChart p))
  have hSflatk : (↑Sflat : Set Ω) ⊆ residueCoordAlgClosure F := fun x hx =>
    hRfc.isBaseChart.residueField_le (hSflat ▸ IntermediateField.subset_adjoin k _ (Or.inr hx))
  have hXJ : (↑XJ : Set Ω) ⊆ normLeOneIn S.towerTopField := by
    intro x hx
    simp only [XJ, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Finset.coe_filter,
      Set.mem_union, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.coe_univ,
      Set.mem_univ, true_and] at hx
    rcases hx with ((⟨h, hh, hx⟩ | ⟨p, rfl⟩) | ⟨l, rfl⟩) | ⟨l, hl, rfl⟩
    · exact hTfOL h hh hx
    · exact hRfuOL p
    · exact haOL l
    · exact ⟨hhpLJ l hl.2, (hhpN l hl.2).le⟩
  have hReq : ∀ j d, (↑(Req' j d) : Set Ω) ⊆ normLeOneIn (S.tower.stageField F j) := by
    intro j d
    show (↑(if j = S.tower.numBlocks then Q.requiredElements j d ∪ XJ else Q.requiredElements j d) : Set Ω) ⊆ _
    split_ifs with hj
    · subst hj; rw [Finset.coe_union]; exact Set.union_subset (hQReq _ d) hXJ
    · exact hQReq j d
  have hE : ∀ j d, ∀ x ∈ E' j d, x ∈ divisibleValueGroup K := by
    intro j d x hx
    simp only [E'] at hx
    split_ifs at hx with hj
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hQE j d x hx
      · simp only [XE, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hx
        rcases hx with ((⟨i, rfl⟩ | rfl | rfl) | ⟨l, -, rfl⟩)
        · exact hRfc.isBaseChart.exponent_mem i
        · exact hM
        · exact sub_mem he hM
        · exact hγg l
    · exact hQE j d x hx
  have hEp : ∀ j d, ∀ x ∈ Ep' j d, x ∈ divisibleValueGroup K ∧ 0 < x := by
    intro j d x hx
    simp only [Ep'] at hx
    split_ifs at hx with hj
    · rcases Finset.mem_union.1 hx with hx | hx
      · rcases Finset.mem_union.1 hx with hx | hx
        · exact hQEp j d x hx
        · simp only [XEp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_filter, Finset.mem_singleton] at hx
          rcases hx with ((⟨rfl, hpos⟩ | ⟨l, hl, rfl⟩) | ⟨l, hl, rfl⟩)
          · exact ⟨hCg, hpos⟩
          · exact ⟨abs_mem_divisibleValueGroup (hγg l), abs_pos.2 hl.2⟩
          · exact ⟨sub_mem (hγg l) he, sub_pos.2 hl.2⟩
      · simp only [dyn, Finset.mem_filter, Finset.mem_singleton] at hx
        obtain ⟨rfl, hpos, hg⟩ := hx
        exact ⟨hg, hpos⟩
    · exact hQEp j d x hx
  have hcs : ∀ j d, (↑(cs' j d) : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro j d x hx
    rw [Finset.mem_coe] at hx
    simp only [cs'] at hx
    split_ifs at hx with hj
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hQcs j d hx
      · simp only [Xcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx
        rcases hx with hx | ⟨l, hl, rfl⟩
        · exact hSflatk hx
        · exact (hpr l hl).1
    · exact hQcs j d hx
  obtain ⟨c0, hc0, hAdm0, hmet⟩ :=
    hOC S.tower hT Req' E' Ep' cs' Q.admissibleData hdep hReq hE hEp hcs hQAdmdep hQAdm hQfine

  have hmJ := hmet S.tower.numBlocks le_rfl
  have hm0 := hmet 0 (Nat.zero_le _)
  have hXJR : ∀ x ∈ XJ, x ∈ c0.stageRing S.tower.numBlocks := fun x hx => hmJ.1 (by
    rw [Finset.mem_coe]; show x ∈ (if S.tower.numBlocks = S.tower.numBlocks then _ else _)
    rw [if_pos rfl]; exact Finset.mem_union_right _ hx)
  have hXE : ∀ x ∈ XE, x ∈ c0.lattice := fun x hx => hm0.2.1 x (by
    show x ∈ (if (0 : ℕ) = 0 then _ else _); rw [if_pos rfl]; exact Finset.mem_union_right _ hx)
  have hXEp : ∀ x ∈ XEp, F.valuePow x ∈ normLtOneInSubalgebra (c0.stageRing 0) := fun x hx => hm0.2.2.1 x (by
    show x ∈ (if (0 : ℕ) = 0 then _ else _); rw [if_pos rfl]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hdynR : ∀ x ∈ dyn c0.dataPairs, F.valuePow x ∈ normLtOneInSubalgebra (c0.stageRing 0) := fun x hx => hm0.2.2.1 x (by
    show x ∈ (if (0 : ℕ) = 0 then _ else _); rw [if_pos rfl]; exact Finset.mem_union_right _ hx)
  have hXcs : ∀ x ∈ Xcs, x ∈ c0.residueField := fun x hx => hm0.2.2.2 (by
    rw [Finset.mem_coe]; show x ∈ (if (0 : ℕ) = 0 then _ else _); rw [if_pos rfl]
    exact Finset.mem_union_right _ hx)
  have hQmet : Q.IsMetBy c0 := by
    refine ⟨hAdm0, fun j hj => ⟨fun x hx => (hmet j hj).1 ?_, fun x hx => (hmet j hj).2.1 x ?_,
      fun x hx => (hmet j hj).2.2.1 x ?_, fun x hx => (hmet j hj).2.2.2 ?_⟩⟩
    · rw [Finset.mem_coe] at hx ⊢; show x ∈ (if j = S.tower.numBlocks then _ else _)
      split_ifs
      · exact Finset.mem_union_left _ hx
      · exact hx
    · show x ∈ (if j = 0 then _ else _)
      split_ifs
      · exact Finset.mem_union_left _ hx
      · exact hx
    · show x ∈ (if j = 0 then _ else _)
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact hx
    · rw [Finset.mem_coe] at hx ⊢; show x ∈ (if j = 0 then _ else _)
      split_ifs
      · exact Finset.mem_union_left _ hx
      · exact hx

  let c : TowerChart F S.towerSnocDense := snocChart (z := S.denseBlock) c0 zd
  have hres : c.restrict = c0 := snocChart_restrict c0 zd
  have hlast : c.lastBlockData = zd := snocChart_lastBlockData c0 zd
  have hR0 : c.stageRing 0 = c0.stageRing 0 := by rw [← TowerChart.restrict_R_of_le c 0 (Nat.zero_le _), hres]
  have hRJ : c.stageRing S.tower.numBlocks = c0.stageRing S.tower.numBlocks := by rw [← TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl, hres]
  obtain ⟨hOL0, hHens0, -, -, -, -, hIC0, -, -, hkap0, -⟩ := (hL7 S.tower hT c0 hc0).2 S.tower.numBlocks le_rfl
  have hRtop : c.stageRing S.towerSnocDense.numBlocks = henselizationIn k ((c0.stageRing S.tower.numBlocks : Set Ω) ∪ Set.range (zd.normalizedCoord F S.denseBlock)) := by
    rw [TowerChart.R_snoc_J, hres, hlast]
  have hS1R : ∀ h ∈ S1, h ∈ c.stageRing S.towerSnocDense.numBlocks := fun h hh => by
    rw [hRtop]
    exact hTf h hh (c0.stageRing S.tower.numBlocks) hOL0 hHens0 hIC0 (fun x hx => hXJR x
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨h, hh, hx⟩)))))
  have hρmin : S.minDenseExponent zd = M := by
    unfold minDenseExponent; rw [dif_pos hc2]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ⟨0, hc2⟩)).trans (hρ _).le)
      (Finset.le_inf' _ _ fun l _ => (hρ l).ge)
  have hMlat0 : M ∈ c0.lattice := hXE M (by simp [XE])
  have haXJ : ∀ l, zd.center l ∈ XJ := fun l =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hcc : c.IsTowerChart := by
    rw [TowerChart.isChart_snoc_iff, hres, hlast]
    refine ⟨hc0, hzd, fun t => by rw [hρ t]; exact hMlat0, fun t => ⟨0, ?_⟩⟩
    rw [pow_zero, one_mul]; exact hXJR _ (haXJ t)
  have hadm : S.IsAdmissibleChart C 0 zd c := {
    isChart := hcc
    lastBlockData_eq := hlast
    flatChart_u_mem := fun p => by
      rw [hres]
      exact hXJR _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
    flatChart_lat_le := by
      show AddSubgroup.closure (Set.range S.flatChart.exponent) ≤ c.lattice
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨i, rfl⟩
      exact hXE _ (by simp [XE])
    flatChart_kap_le := by
      rw [hSflat]
      refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨j, rfl⟩
        obtain ⟨S0, hS0⟩ := hc0.isBaseChart.residueField_fg
        show F.residueCoord j ∈ c0.residueField
        rw [hS0]; exact IntermediateField.subset_adjoin k _ (Or.inl ⟨j, rfl⟩)
      · intro x hx
        exact hXcs x (Finset.mem_union_left _ hx)
    xpow_mul_centre_mem := fun l => by
      rw [xpow_zero_eq_one hF, one_mul, hres]; exact hXJR _ (haXJ l)
    xpow_mul_coeffDerivative_mem := fun h hh => hS1R _ (hFFS1 h hh)
    xpow_exponent_sub_min_mem := fun q => by rw [hρ q, hρmin, sub_self, xpow_zero_eq_one hF]; exact one_mem _
    xpow_bound_mem := by
                  rcases hC0.lt_or_eq with hpos | h0
                  · rw [hR0]; exact (hXEp C (by simp [XEp, hpos])).1
                  · rw [← h0, xpow_zero_eq_one hF]; exact one_mem _
    minDenseExponent_mem_lat := by rw [hρmin]; exact hMlat0 }

  have hbound := le_nu_denseEval_g_of_le_nu_E S hS hL1 hTAY hEV hL7 hB hLAT hmon hL15 hL4p C e M zd c
    (hC3L3 zd c) (hC3L4 zd) (hC3L6 zd) (hC3L13 zd c) hCB heE hMbig hρ hadm hCsg hCs0 hgAz
  have hγe : ∀ l, v l ≠ 0 → e ≤ addValReal (v l) := by
    intro l hl
    have := hbound l
    rw [← hv l, nu_eq_neg_log_norm hl] at this
    exact EReal.coe_le_coe_iff.1 this

  have L3c := hC3L3 zd c hCB (Or.inl rfl) hadm
  have heta : S.flatChart.totalGap = ((∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) : ℝ) : EReal) :=
    chart_eta_eq_sum_of_thick hTh S.flatChart
  obtain ⟨η0, hη0⟩ : ∃ η0 : ℝ, η0 = ∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) := ⟨_, rfl⟩
  rw [← hη0] at heta
  have hMb : |e| + C + 1 + η0 < M := by
    rw [heta, ← EReal.coe_add] at hMbig; exact EReal.coe_lt_coe_iff.1 hMbig
  have hση : S.thickExponentDefect c ≤ η0 := by
    have := L3c.1.2.1; rw [heta] at this; exact EReal.coe_le_coe_iff.1 this
  have hσeq : S.thickExponentDefect c = σd c0.dataPairs := by
    show ∑ p, (c.restrict.radius p - S.flatChart.radius p) = _
    rw [hres]; rfl
  have hσg : S.thickExponentDefect c ∈ divisibleValueGroup K :=
    sum_mem fun p _ => sub_mem ((chart_mem_divisibleValueGroup_of_mem_lat c hcc.isBaseChart) (hcc.radius_mem_lattice _))
      (hRfc.isBaseChart.exponent_mem |> fun _ => (chart_mem_divisibleValueGroup_of_mem_lat S.flatChart hRfc.isBaseChart) (hRfc.radius_mem_lattice p))
  have hreq : ∀ Cev : ℝ, Cev ∈ divisibleValueGroup K → 0 ≤ Cev → (∀ l, F.valuePow Cev * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd) →
      S.UnboundedChartRequirement C M e Cev zd c := by
    intro Cev hCevg hCev0 hgAz'
    refine ⟨?_, ?_, fun l => ?_⟩
    · exact hXE _ (by simp [XE])
    · rw [hR0]
      refine hdynR _ ?_
      simp only [dyn, Finset.mem_filter, Finset.mem_singleton]
      rw [← hσeq]
      refine ⟨rfl, by have := le_abs_self e; linarith, ?_⟩
      exact sub_mem (sub_mem (sub_mem hM he) hCg) hσg
    · have hvl : S.denseEval zd Cev (S.derivationOfDenseDifference zd l) = v l := by
        rw [hv l]
        exact denseEval_indep_of_exponent S hF hL4p hbase hL1.1 hzd hxLJ hCevg hCsg hCev0 hCs0 (hgAz' l) (hgAz l)
      rw [hvl]
      by_cases hl : v l = 0
      · exact Or.inl hl
      right
      obtain ⟨hcκ, hc0', hhp, heq⟩ := hpr l hl
      have hγl := hγg l
      have hγlat : addValReal (v l) ∈ c0.lattice := hXE _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩, rfl⟩))
      have hclR : (pr l).1 ∈ c0.stageRing S.tower.numBlocks := hkap0 (hXcs _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩, rfl⟩)))
      have hclinvR : ((pr l).1)⁻¹ ∈ c0.stageRing S.tower.numBlocks := hkap0 (inv_mem (hXcs _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩, rfl⟩))))
      have hhpR : (pr l).2 ∈ c0.stageRing S.tower.numBlocks := hXJR _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩, rfl⟩))
      have h1R : 1 + (pr l).2 ∈ c0.stageRing S.tower.numBlocks := add_mem (one_mem _) hhpR
      have h1N : ‖1 + (pr l).2‖ = 1 := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (hhpN l hl).ne'),
          norm_one]
        exact max_eq_left (hhpN l hl).le
      have h1inv : (1 + (pr l).2)⁻¹ ∈ c0.stageRing S.tower.numBlocks := hHens0.1.2 _ h1R h1N
      have h1ne : 1 + (pr l).2 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1N; exact zero_ne_one h1N
      have hx0 := hF.valuePow_ne_zero _ hγl
      have hxpos : F.valuePow (addValReal (v l) - e) ∈ c.stageRing 0 := by
        rcases (hγe l hl).lt_or_eq with hlt | heq'
        · rw [hR0]
          exact (hXEp _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl, hlt⟩, rfl⟩))).1
        · rw [← heq', sub_self, xpow_zero_eq_one hF]; exact one_mem _
      refine ⟨?_, hxpos⟩
      rw [hres]
      refine ⟨hl, hγlat, ?_, ?_, ?_⟩
      · have : F.valuePow (-addValReal (v l)) * v l = (pr l).1 * (1 + (pr l).2) := by
          have hxx := xpow_neg_mul_xpow hF hγl
          generalize addValReal (v l) = γ at heq hxx ⊢
          rw [heq]
          linear_combination ((pr l).1 * (1 + (pr l).2)) * hxx
        rw [this]; exact mul_mem hclR h1R
      · have : F.valuePow (addValReal (v l)) * (v l)⁻¹ = ((pr l).1)⁻¹ * (1 + (pr l).2)⁻¹ := by
          have hx0' := hx0
          generalize addValReal (v l) = γ at heq hx0' ⊢
          rw [heq]
          field_simp
        rw [this]; exact mul_mem hclinvR h1inv
      · by_cases h0 : addValReal (v l) = 0
        · rw [h0, abs_zero, xpow_zero_eq_one hF]; exact one_mem _
        · exact (hXEp _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl, h0⟩, rfl⟩)))).1
  refine ⟨c, hadm, hres ▸ hQmet, fun h hh => hS1R h (hTopS1 h hh), hreq, ?_⟩
  exact rescaledDerivationGoodWithUnit_of_admissible S hS hL1 hTAY hEV hL7 hB hLAT hmon hL10 hL15 hL4p C e M zd c
    (hC3L3 zd c) (hC3L4 zd) (hC3L6 zd) (hC3L13 zd c) hCB l0 hl0 hMbig hρ hadm hCsg hCs0 hgAz
    (hreq _ hCsg hCs0 hgAz)

end DenseBlockData

end Foliation.Curves.Local.NormalModule

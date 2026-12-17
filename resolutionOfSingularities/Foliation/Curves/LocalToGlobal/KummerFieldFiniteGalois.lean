import Foliation.Curves.LocalToGlobal.GaloisActionOnChartCoordinates

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

noncomputable def kummerGenerators (c : TowerChart S.frame S.extendedTower) : Set E :=
  {ζ | ζ ^ S.kummerDegree c = 1} ∪ {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∪ Set.range (S.chartMonomialCoord c) ∪
    {v | ∃ p : S.extendedTower.Index, v ∈ (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))).rootSet E}

theorem ktil_eq_adjoin_kummerGenerators (c : TowerChart S.frame S.extendedTower) : S.kummerExtension c = IntermediateField.adjoin S.functionField (kummerGenerators c) := rfl

theorem kummerGenerators_finite (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : (kummerGenerators c).Finite := by
  classical
  have hm' := (m'_pos_and_dvd hS hc).1
  refine ((Set.Finite.union (Set.Finite.union ?_ ?_) (Set.finite_range _))).union ?_
  · refine (Finset.finite_toSet (Polynomial.nthRoots (S.kummerDegree c) (1 : E)).toFinset).subset ?_
    intro ζ hζ
    simp only [Multiset.mem_toFinset, Finset.mem_coe]
    exact (Polynomial.mem_nthRoots hm').2 hζ
  · exact (Set.finite_range S.regularParams).subset (by rintro v ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)
  · refine (Set.finite_iUnion fun p : S.extendedTower.Index =>
      (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))).rootSet_finite E).subset ?_
    rintro v ⟨p, hp⟩; exact Set.mem_iUnion.2 ⟨p, hp⟩

theorem isIntegral_of_pow_mem {x : E} {N : ℕ} (hN : 0 < N) (hx : x ^ N ∈ S.functionField) : IsIntegral S.functionField x := by
  refine ⟨Polynomial.X ^ N - Polynomial.C ⟨_, hx⟩, Polynomial.monic_X_pow_sub_C _ hN.ne', ?_⟩
  show Polynomial.aeval x (Polynomial.X ^ N - Polynomial.C (⟨_, hx⟩ : S.functionField)) = 0
  simp

theorem kummerGenerators_isIntegral (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    ∀ x ∈ kummerGenerators c, IsIntegral S.functionField x := by
  have hm' := (m'_pos_and_dvd hS hc).1
  rintro x (((hx | ⟨i, hi, rfl⟩) | ⟨i, rfl⟩) | ⟨p, hp⟩)
  · exact isIntegral_of_pow_mem hm' (by rw [show x ^ S.kummerDegree c = 1 from hx]; exact S.functionField.one_mem)
  · exact isIntegral_of_pow_mem hS.rootDegree_pos (n_pow_m_mem_K_of_lt hS i hi)
  · exact isIntegral_of_pow_mem (NL_pos_and_mul_mem_valueClosure hS hc).1 (X_pow_NL_mem_K hS h1 hc (AddSubgroup.subset_closure (Set.mem_range_self i)))
  · have hint := Foliation.Curves.LocalToGlobal.isIntegral_residueEvalInv_towerChart_center hS h1 hc p
    let Kp := S.lowerTowerFieldLift p.1.val
    letI : Algebra Kp E := Kp.toAlgebra
    letI : Module.IsTorsionFree Kp E := DivisionSemiring.to_moduleIsTorsionFree
    have hr := (Polynomial.mem_rootSet.1 hp).2
    refine ⟨(minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))).map
      (IntermediateField.inclusion (Foliation.Curves.LocalToGlobal.lowerTowerFieldLift_le_functionField hS h1 p.1.val)).toRingHom, (minpoly.monic hint).map _, ?_⟩
    have := Foliation.Curves.LocalToGlobal.aeval_map_inclusion_toRingHom (Foliation.Curves.LocalToGlobal.lowerTowerFieldLift_le_functionField hS h1 p.1.val) (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))) x
    rw [Polynomial.aeval_def] at this
    rw [this]; exact hr

theorem ktil_finiteDimensional (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    FiniteDimensional S.functionField (S.kummerExtension c) := by
  haveI : Finite (kummerGenerators c) := (kummerGenerators_finite hS hc).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := S.functionField) (S := kummerGenerators c) (kummerGenerators_isIntegral hS h1 hc)
  exact this

theorem ktil_normal (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    Normal S.functionField (S.kummerExtension c) := by
  haveI : IsAlgClosed E := hS.isAlgClosed
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  haveI : IsAlgClosure S.functionField E := ⟨hS.isAlgClosed, hS.isAlgebraic⟩
  haveI : Normal S.functionField E := IsAlgClosure.normal S.functionField E
  obtain ⟨hm', hmdvd, hNdvd⟩ := m'_pos_and_dvd hS hc
  refine IntermediateField.normal_iff_forall_map_le.2 (fun σ => ?_)
  rw [ktil_eq_adjoin_kummerGenerators, IntermediateField.adjoin_map]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro z ⟨x, hx, rfl⟩
  have hgen : ∀ y ∈ kummerGenerators c, y ∈ S.kummerExtension c := fun y hy => IntermediateField.subset_adjoin _ _ hy
  have hroot : ∀ ζ : E, ζ ^ S.kummerDegree c = 1 → ζ ∈ S.kummerExtension c := fun ζ h => hgen _ (Or.inl (Or.inl (Or.inl h)))
  rcases hx with ((hx | ⟨i, hi, rfl⟩) | ⟨i, rfl⟩) | ⟨p, hp⟩
  · refine hroot _ ?_
    rw [← map_pow, show x ^ S.kummerDegree c = 1 from hx, map_one]
  · obtain ⟨ζ, hζ, e⟩ := isRootOfUnityMultiple_of_pow_mem σ hS.rootDegree_pos (n_pow_m_mem_K_of_lt hS i hi)
    rw [e]
    refine mul_mem (hroot ζ ?_) (normalBasis_mem_kummerExtension hS c i)
    obtain ⟨d, hd⟩ := hmdvd; rw [hd, pow_mul, hζ, one_pow]
  · obtain ⟨ζ, hζ, e⟩ := isRootOfUnityMultiple_chartMonomialCoord hS h1 hc σ i
    rw [e]
    refine mul_mem (hroot ζ ?_) (chartMonomialCoord_mem_kummerExtension c i)
    obtain ⟨d, hd⟩ := hNdvd; rw [hd, pow_mul, hζ, one_pow]
  · let Kp := S.lowerTowerFieldLift p.1.val
    letI : Algebra Kp E := Kp.toAlgebra
    letI : Module.IsTorsionFree Kp E := DivisionSemiring.to_moduleIsTorsionFree
    have hr := (Polynomial.mem_rootSet.1 hp).2
    refine root_of_minpoly_mem_kummerExtension hS h1 hc p ?_
    rw [← Foliation.Curves.LocalToGlobal.algHom_aeval_of_lowerTowerFieldLift hS h1 _ σ, hr, map_zero]

theorem ktil_isGalois (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    IsGalois S.functionField (S.kummerExtension c) := by
  haveI : CharZero k := hS.charZero
  haveI : CharZero S.functionField := charZero_of_injective_algebraMap (algebraMap k S.functionField).injective
  haveI := ktil_finiteDimensional hS h1 hc
  haveI := ktil_normal hS h1 hc
  haveI : Algebra.IsIntegral S.functionField (S.kummerExtension c) := Algebra.IsIntegral.of_finite _ _
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

theorem rootOfUnity_mem_henselRing (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) (M : Fin S.dim → ℝ) {ζ : E} (hζ : ζ ^ S.kummerDegree c = 1) :
    ζ ∈ S.chartScaledHenselization c M := by
  have hm' := (m'_pos_and_dvd hS hc).1
  have hF : ζ ∈ S.liftFieldAlgClosure := by
    refine Foliation.Curves.LocalToGlobal.mem_liftFieldAlgClosure_of_aeval_eq_zero hS h1 (p := Polynomial.X ^ S.kummerDegree c - Polynomial.C 1)
      (Polynomial.X_pow_sub_C_ne_zero hm' 1) ?_
    simp [hζ]
  have hev : S.residueEval ζ ^ S.kummerDegree c = 1 := by rw [← LiftAlgebra.ev_pow hS hF.1, hζ, ev_one_of_isStandard hS]
  have hk : S.residueEval ζ ∈ c.stageRing S.extendedTower.numBlocks :=
    towerRing_mono c (Nat.zero_le _) (show S.residueEval ζ ∈ c.toBaseChart.baseRing from Local.Derivations.subset_henselizationIn' _ (Or.inl (hμ _ hev)))
  rw [← up_ev_of_mem_liftFieldAlgClosure' h1 hS hF]
  exact up_mem_henselRing h1 hS h7 hc M hk

theorem mem_fractionSet_of_mem_adjoin_henselRing (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (hL4 : ScaledHenselizationPassesDown S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT)
    (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) {z : E}
    (hz : z ∈ IntermediateField.adjoin S.functionField (S.chartScaledHenselization c (S.scaleExponent s0 M) : Set E)) :
    z ∈ StrictHenselianSetting.fractionSet (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨x, hx, 1, Subalgebra.one_mem _, one_ne_zero, (div_one x).symm⟩
  | algebraMap x =>
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hS.affineRing_fraction x x.2
    exact ⟨a, chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB ha, b, chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB hb, hb0, e⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    obtain ⟨c', hc', d, hd, hd0, rfl⟩ := hy
    refine ⟨a * d + c' * b, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hd) (Subalgebra.mul_mem _ hc' hb),
      b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0, ?_⟩
    field_simp
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    by_cases ha0 : a = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    obtain ⟨c', hc', d, hd, hd0, rfl⟩ := hy
    exact ⟨a * c', Subalgebra.mul_mem _ ha hc', b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0,
      by rw [div_mul_div_comm]⟩

theorem ktil_subset_fractionSet (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) :
    (S.kummerExtension c : Set E) ⊆ StrictHenselianSetting.fractionSet (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  set FR := IntermediateField.adjoin S.functionField (S.chartScaledHenselization c (S.scaleExponent s0 M) : Set E) with hFR
  have hRF : ∀ z ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), z ∈ FR := fun z hz => IntermediateField.subset_adjoin _ _ hz
  have hXF : ∀ γ ∈ c.lattice, S.liftedMonomial γ ∈ FR := by
    intro γ hγ
    obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hγ
    rw [hb]; exact prod_mem fun i _ => zpow_mem (hRF _ (chartMonomialCoord_mem_henselRing h1 hS h7 hc _ i)) _
  have hle : S.kummerExtension c ≤ FR := by
    rw [ktil_eq_adjoin_kummerGenerators]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (((hx | ⟨i, hi, rfl⟩) | ⟨i, rfl⟩) | ⟨p, hp⟩)
    · exact hRF _ (rootOfUnity_mem_henselRing hS h1 h7 hc hμ _ hx)
    · have e : S.regularParams i = S.scaledParam (S.scaleExponent s0 M) i * S.liftedMonomial (S.scaleExponent s0 M i) := by
        unfold scaledParam; rw [div_mul_cancel₀ _ (LiftAlgebra.X_ne_zero h1 hS (hM i).1)]
      rw [e]; exact mul_mem (hRF _ (omega_mem_henselRing c _ i)) (hXF _ (hM i).2)
    · exact hRF _ (chartMonomialCoord_mem_henselRing h1 hS h7 hc _ i)
    · let Kp := S.lowerTowerFieldLift p.1.val
      letI : Algebra Kp E := Kp.toAlgebra
      letI : Module.IsTorsionFree Kp E := DivisionSemiring.to_moduleIsTorsionFree
      have hr := (Polynomial.mem_rootSet.1 hp).2
      obtain ⟨hvF, hconj, hupv⟩ := Foliation.Curves.LocalToGlobal.mem_liftFieldAlgClosure_and_residueEval_mem_conjugates_of_minpoly_root hS h1 hc p hr
      have haK := Foliation.Curves.LocalToGlobal.towerChart_center_mem_algClosureInCompletion hS h1 hc p
      have hupa : S.residueEvalInv (c.center p) ∈ FR := by
        obtain ⟨n, hn⟩ := hc.center_mem p
        have hxK : c.monomialProd ∈ algClosureInCompletion S.residueField := prod_mem fun i _ => hS.frame_standard.2.valuePow_mem _ (hc.isBaseChart.exponent_mem i)
        have hupx : S.residueEvalInv c.monomialProd = ∏ i, S.chartMonomialCoord c i :=
          LiftAlgebra.up_prod h1 hS _ _ (fun i => hS.frame_standard.2.valuePow_mem _ (hc.isBaseChart.exponent_mem i))
        have hR : S.residueEvalInv (c.monomialProd ^ n * c.center p) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
          up_mem_henselRing h1 hS h7 hc _ (towerRing_mono c (le_of_lt p.1.isLt) hn)
        rw [LiftAlgebra.up_mul h1 hS (pow_mem hxK n) haK, LiftAlgebra.up_pow h1 hS hxK, hupx] at hR
        have hx0 : (∏ i, S.chartMonomialCoord c i) ^ n ≠ 0 :=
          pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => LiftAlgebra.X_ne_zero h1 hS (hc.isBaseChart.exponent_mem i))
        have e : S.residueEvalInv (c.center p) = ((∏ i, S.chartMonomialCoord c i) ^ n * S.residueEvalInv (c.center p)) / (∏ i, S.chartMonomialCoord c i) ^ n := by
          field_simp
        rw [e]
        exact div_mem (hRF _ hR) (pow_mem (prod_mem fun i _ => hRF _ (chartMonomialCoord_mem_henselRing h1 hS h7 hc _ i)) n)
      by_cases heq : S.residueEval x = c.center p
      · rw [← hupv, heq]; exact hupa
      · obtain ⟨⟨hne, hγL, he, -, -⟩, -, -⟩ := hMB.2.2.2.2.1 p _ hconj heq
        have hγQ := lat_subset_divisibleValueGroup hc _ hγL
        have ha''K : S.residueEval x ∈ algClosureInCompletion S.residueField := hS.residueEval_mem _ hvF.1
        have hdK : c.center p - S.residueEval x ∈ algClosureInCompletion S.residueField := sub_mem haK ha''K
        have heK : S.frame.valuePow (-addValReal (c.center p - S.residueEval x)) * (c.center p - S.residueEval x) ∈ algClosureInCompletion S.residueField :=
          mul_mem (hS.frame_standard.2.valuePow_mem _ (neg_mem hγQ)) hdK
        have hd : c.center p - S.residueEval x =
            S.frame.valuePow (addValReal (c.center p - S.residueEval x)) * (S.frame.valuePow (-addValReal (c.center p - S.residueEval x)) * (c.center p - S.residueEval x)) := by
          rw [← mul_assoc, ← hS.frame_standard.2.valuePow_add _ hγQ _ (neg_mem hγQ), add_neg_cancel, LiftAlgebra.xpow_zero hS, one_mul]
        have hdF : S.residueEvalInv (c.center p - S.residueEval x) ∈ FR := by
          rw [hd, LiftAlgebra.up_mul h1 hS (hS.frame_standard.2.valuePow_mem _ hγQ) heK]
          exact mul_mem (hXF _ hγL) (hRF _ (up_mem_henselRing h1 hS h7 hc _ (towerRing_mono c (le_of_lt p.1.isLt) he)))
        have e : x = S.residueEvalInv (c.center p) - S.residueEvalInv (c.center p - S.residueEval x) := by
          rw [LiftAlgebra.up_sub h1 hS haK ha''K, hupv]; ring
        rw [e]; exact sub_mem hupa hdF
  intro z hz
  exact mem_fractionSet_of_mem_adjoin_henselRing hS hOK hL4 h7 hCM hMB (hle hz)

theorem ktil_finite_galois_subset_fractionSet (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) :
    FiniteDimensional S.functionField (S.kummerExtension c) ∧ IsGalois S.functionField (S.kummerExtension c) ∧
      (S.kummerExtension c : Set E) ⊆ StrictHenselianSetting.fractionSet (S.chartScaledHenselization c (S.scaleExponent s0 M)) :=
  ⟨ktil_finiteDimensional hS h1 hMB.1, ktil_isGalois hS h1 hMB.1, ktil_subset_fractionSet hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ⟩

end

end Foliation.Curves.LocalToGlobal

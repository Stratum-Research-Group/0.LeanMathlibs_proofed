import Foliation.Curves.Local.ThickTowers.ChainRuleForChartCoords

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

open ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω}

def chartBlockData (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω)
    (b : Fin A.tower.numBlocks) : TowerBlockData k Ω A.tower.Index where
  length := A.tower.blockLen b
  φ' := A.φ'
  coeff := fun t => A.blockConst ⟨b, t⟩
  coord := fun t => chartRemainder R0 ⟨b, t⟩
  centre := fun t => R.center ⟨b, t⟩ - R0.center ⟨b, t⟩
  ρ := fun t => R.radius ⟨b, t⟩
  κ := fun t => κ ⟨b, t⟩
  remainderValue := fun t => R.evalFrom b (derivNextDefect A R0 E ⟨b, t⟩)
  lowerIdx := yIndicesBelow A b
  lowerCoord := chartRemainder R0
  lowerCoordNext := nextOfFamily F A.tower A.blockConst A.φ' (chartRemainder R0)
  lowerRemainderValue := fun s => R.evalFrom b (derivNextDefect A R0 E s)
  derivationKillingLowerCoords := derivationKillingYCoords A R0 E
  lowerCoordDeriv := dualCoordDerivation R0
  lowerField := A.tower.stageField F b

section Blk
variable (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω)
  (b : Fin A.tower.numBlocks)

theorem chartBlockData_r (t : Fin (A.tower.blockLen b)) : (chartBlockData A R0 R E κ b).remainder F.valuePow E t = derivNextDefect A R0 E ⟨b, t⟩ := rfl

theorem chartBlockData_rs (s : A.tower.Index) : (chartBlockData A R0 R E κ b).lowerRemainder E s = derivNextDefect A R0 E s := rfl

theorem chartBlockData_u (hF : F.IsMonomialFrame) (hR : R.IsTowerChart) (t : Fin (A.tower.blockLen b)) :
    (chartBlockData A R0 R E κ b).rescaledCoord F.valuePow t = R.normalizedCoord ⟨b, t⟩ := by
  have hγ : R.radius ⟨b, t⟩ ∈ divisibleValueGroup K := (hR.isBlockData b t).2.1
  have hne : F.valuePow (R.radius ⟨b, t⟩) ≠ 0 := hF.valuePow_ne_zero _ hγ
  have h1 := frame_xpow_neg_mul_xpow hF hγ
  simp only [TowerBlockData.rescaledCoord, chartBlockData, chartRemainder, TowerChart.normalizedCoord, BlockTower.elemAt]
  rw [eq_div_iff hne]
  linear_combination (A.tower.generator b t - R.center ⟨b, t⟩) * h1

end Blk

theorem rescaledDerivHyp_chartBlockData (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (A : AdaptedTowerData F D)
    (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω)
    (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val)
    (hc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p ≠ 0 →
      ((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ' ∈ R.lattice)
    (hκ : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p)) :
    RescaledDerivHyp (chartBlockData A R0 R E κ b) R.lattice F.valuePow E where
  monomial_zero := frame_xpow_zero hStd.2
  monomial_add := frame_xpow_add_of_mem_Lat hStd.2 R hR
  ρ_mem := fun t => hR.radius_mem_lattice _
  coeff_exponent_mem := fun s hs => hc ⟨b, s⟩ hib hs
  κ_eq := fun t => hκ ⟨b, t⟩ hib
  centre_mem_lowerField := fun t => sub_mem (hO.tower_basic_facts.2.2.2.2 A.tower A.isMaxThick.1 R hR ⟨b, t⟩).1
    (hO.tower_basic_facts.2.2.2.2 A.tower A.isMaxThick.1 R0 hR0 ⟨b, t⟩).1
  derivation_lowerField := derivation_eq_derivationKillingYCoords_add_sum hStd hC hO R0 hR0 E b.isLt.le

theorem nu_le_br_intermediateField (L : IntermediateField k Ω) (h : Ω) : addVal h ≤ breadth L h := by
  have := le_iSup (fun a : L => addVal (h - (a : Ω))) 0
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  exact this

theorem nu_sub_le_br_of_mem (L : IntermediateField k Ω) (h : Ω) {a : Ω} (ha : a ∈ L) : addVal (h - a) ≤ breadth L h :=
  le_iSup (fun a' : L => addVal (h - (a' : Ω))) ⟨a, ha⟩

theorem br_intermediateField_ne_bot (L : IntermediateField k Ω) (h : Ω) : breadth L h ≠ ⊥ := by
  intro hb
  have := nu_le_br_intermediateField L h
  rw [hb, le_bot_iff] at this
  exact nu_ne_bot' _ this

theorem adaptedTowerData_b_eq_coe_toReal (A : AdaptedTowerData F D) (p : A.tower.Index) :
    A.tower.breadthAt F p = (((A.tower.breadthAt F p).toReal : ℝ) : EReal) := by
  have h1 : A.tower.breadthAt F p ≠ ⊤ := A.isMaxThick.2.1 p
  have h2 : A.tower.breadthAt F p ≠ ⊥ := br_intermediateField_ne_bot _ _
  exact (EReal.coe_toReal h1 h2).symm

theorem rho_lt_b_toReal_of_isChart (hB : TowerFieldsBasicFacts K F) (A : AdaptedTowerData F D) (R : TowerChart F A.tower) (hR : R.IsTowerChart) (p : A.tower.Index) :
    R.radius p < (A.tower.breadthAt F p).toReal := by
  have h1 : ((R.radius p : ℝ) : EReal) < addVal (A.tower.generator p.1 p.2 - R.center p) := (hR.isBlockData p.1 p.2).2.2
  have h2 : addVal (A.tower.generator p.1 p.2 - R.center p) ≤ A.tower.breadthAt F p :=
    nu_sub_le_br_of_mem _ _ (hB.2.2.2.2 A.tower A.isMaxThick.1 R hR p).1
  have h3 := lt_of_lt_of_le h1 h2
  rw [adaptedTowerData_b_eq_coe_toReal A p] at h3
  exact EReal.coe_lt_coe_iff.mp h3

theorem derivationKillingYCoords_mem_L (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (A : AdaptedTowerData F D)
    (R0 : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) (hEL : ∀ a ∈ A.tieField, E a ∈ A.tieField) :
    ∀ n : ℕ, A.tieLength + n ≤ A.tower.numBlocks → ∀ z ∈ A.tower.stageField F (A.tieLength + n), derivationKillingYCoords A R0 E z ∈ A.tower.stageField F (A.tieLength + n) := by
  have := charZero_valuedField_of_std hStd
  intro n
  induction n with
  | zero =>
    intro _ z hz
    rw [derivationKillingYCoords_of_mem_tieField hStd hC hO R0 hR0 E z hz]
    exact hEL z hz
  | succ n ih =>
    intro hn
    have hm : A.tieLength + n < A.tower.numBlocks := by omega
    have ih' := ih hm.le
    have e : A.tower.stageField F (A.tieLength + n + 1) = relAlgClosureAdjoin (A.tower.stageField F (A.tieLength + n)) (Set.range (A.tower.generator ⟨A.tieLength + n, hm⟩)) := by
      rw [BlockTower.stageField, dif_pos hm]
    show ∀ z ∈ A.tower.stageField F (A.tieLength + n + 1), derivationKillingYCoords A R0 E z ∈ A.tower.stageField F (A.tieLength + n + 1)
    rw [e]
    set S : Set Ω := (A.tower.stageField F (A.tieLength + n) : Set Ω) ∪ Set.range (A.tower.generator ⟨A.tieLength + n, hm⟩) with hS
    have hSE : S ⊆ IntermediateField.adjoin k S := IntermediateField.subset_adjoin k S
    have hLE : (A.tower.stageField F (A.tieLength + n) : Set Ω) ⊆ relAlgClosure (IntermediateField.adjoin k S) := fun x hx =>
      Derivations.le_relAlgClosure _ (hSE (Or.inl hx))
    refine derivation_mapsTo_relAlgClosure (derivationKillingYCoords A R0 E) (IntermediateField.adjoin k S) ?_
    refine derivation_mem_of_mem_adjoin (derivationKillingYCoords A R0 E) S _ (fun x hx => Derivations.le_relAlgClosure _ (hSE hx)) ?_
    rintro x (hx | ⟨t, rfl⟩)
    · exact hLE (ih' x hx)
    · have hq : (⟨⟨A.tieLength + n, hm⟩, t⟩ : A.tower.Index) ∈ yIndices A := by simp [yIndices]
      have hy : A.tower.generator ⟨A.tieLength + n, hm⟩ t = chartRemainder R0 ⟨⟨A.tieLength + n, hm⟩, t⟩ + R0.center ⟨⟨A.tieLength + n, hm⟩, t⟩ := by
        simp [chartRemainder, BlockTower.elemAt]
      have ha : R0.center ⟨⟨A.tieLength + n, hm⟩, t⟩ ∈ A.tower.stageField F (A.tieLength + n) :=
        (hO.tower_basic_facts.2.2.2.2 A.tower A.isMaxThick.1 R0 hR0 ⟨⟨A.tieLength + n, hm⟩, t⟩).1
      rw [hy, map_add, derivationKillingYCoords_chartRemainder hStd hC hO R0 hR0 E hq, zero_add]
      exact hLE (ih' _ ha)

theorem mem_L_of_mem_chart_Rx (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) {T : BlockTower Ω}
    (hT : T.IsBlockTower F) (R : TowerChart F T) (hR : R.IsTowerChart) {j : ℕ} (hj : j ≤ T.numBlocks) {h : Ω}
    (hh : h ∈ R.ringLocalizedMonomial j) : h ∈ T.stageField F j := by
  obtain ⟨n, hn⟩ := hh
  have hF := hStd.2
  have hxp : ∀ i, R.monomial i ∈ T.stageField F j ∧ R.monomial i ≠ 0 := fun i =>
    ⟨frame_xpow_mem_L hO.tower_basic_facts hT (hR.isBaseChart.exponent_mem i) j, hF.valuePow_ne_zero _ (hR.isBaseChart.exponent_mem i)⟩
  have hP : R.monomialProd ∈ T.stageField F j := prod_mem fun i _ => (hxp i).1
  have hP0 : R.monomialProd ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hxp i).2
  have h1 := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT R hR hj hn).1
  have e : h = (R.monomialProd ^ n)⁻¹ * (R.monomialProd ^ n * h) := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hP0), one_mul]
  rw [e]
  exact mul_mem (inv_mem (pow_mem hP n)) h1

def maximalIdealAddSubgroup (S : Subalgebra k Ω) : AddSubgroup Ω where
  carrier := {m | m ∈ S ∧ ‖m‖ < 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1,
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem monomialMulSet_subset_xpow_mul_maximalIdealAddSubgroup (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
    (R : TowerChart F T) (hR : R.IsTowerChart) {N φ'' : ℝ} (hN : N ∈ R.lattice) (hφ : φ'' ∈ R.lattice)
    (hEp : F.valuePow (N - φ'') ∈ normLtOneInSubalgebra (R.stageRing 0)) {z : Ω}
    (hz : z ∈ monomialMulSet F.valuePow (R.stageRing T.numBlocks).toSubring N) :
    z ∈ AddSubgroup.map (AddMonoidHom.mulLeft (F.valuePow φ'')) (maximalIdealAddSubgroup (R.stageRing T.numBlocks)) := by
  obtain ⟨r, hr, rfl⟩ := hz
  have hr' : r ∈ R.stageRing T.numBlocks := hr
  have hr1 : ‖r‖ ≤ 1 := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT R hR le_rfl hr').2
  refine ⟨F.valuePow (N - φ'') * r, ⟨mul_mem (chart_R_le_R_top hC.eval_dynamic hT R hR (Nat.zero_le _) hEp.1) hr', ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hEp.2 hr1
  · show F.valuePow φ'' * (F.valuePow (N - φ'') * r) = F.valuePow N * r
    rw [← mul_assoc, ← frame_xpow_add_of_mem_Lat hStd.2 R hR _ hφ _ (sub_mem hN hφ)]
    congr 2; ring

theorem exists_xpow_mul_mem_maximalIdeal_of_sum_mem_monomialMulSet (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
    (R : TowerChart F T) (hR : R.IsTowerChart) {ι : Type*} (S : Finset ι) {φ'' N0 : ℝ} (Ns : ι → ℝ)
    (hφ : φ'' ∈ R.lattice) (hN0 : N0 ∈ R.lattice) (hNs : ∀ s ∈ S, Ns s ∈ R.lattice)
    (hE0 : F.valuePow (N0 - φ'') ∈ normLtOneInSubalgebra (R.stageRing 0)) (hEs : ∀ s ∈ S, F.valuePow (Ns s - φ'') ∈ normLtOneInSubalgebra (R.stageRing 0))
    {e0 : Ω} {es : ι → Ω} (h0 : e0 ∈ monomialMulSet F.valuePow (R.stageRing T.numBlocks).toSubring N0)
    (hs : ∀ s ∈ S, es s ∈ monomialMulSet F.valuePow (R.stageRing T.numBlocks).toSubring (Ns s)) :
    ∃ m : Ω, m ∈ R.stageRing T.numBlocks ∧ ‖m‖ < 1 ∧ e0 + ∑ s ∈ S, es s = F.valuePow φ'' * m := by
  have hmem : e0 + ∑ s ∈ S, es s ∈ AddSubgroup.map (AddMonoidHom.mulLeft (F.valuePow φ'')) (maximalIdealAddSubgroup (R.stageRing T.numBlocks)) :=
    add_mem (monomialMulSet_subset_xpow_mul_maximalIdealAddSubgroup hStd hC hT R hR hN0 hφ hE0 h0)
      (sum_mem fun s hsS => monomialMulSet_subset_xpow_mul_maximalIdealAddSubgroup hStd hC hT R hR (hNs s hsS) hφ (hEs s hsS) (hs s hsS))
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := hmem
  exact ⟨m, hm1, hm2, hm.symm⟩

theorem add_nu_u_le_nu_derivation_u (hStd : IsStandardFramedSetup K F) (A : AdaptedTowerData F D) (R : TowerChart F A.tower) (hR : R.IsTowerChart)
    (E : Derivation k Ω Ω) (hφ : ((A.φ' : ℝ) : EReal) ≤ derivationOrder E) (p : A.tower.Index) :
    ((A.φ' : ℝ) : EReal) + addVal (R.normalizedCoord p) ≤ addVal (E (R.normalizedCoord p)) ∧ 0 < addVal (R.normalizedCoord p) ∧
      ((A.φ' : ℝ) : EReal) < addVal (E (R.normalizedCoord p)) := by
  have hF := hStd.2
  have h1 := le_nu_apply_of_le_phi hφ (R.normalizedCoord p)
  have hγ : R.radius p ∈ divisibleValueGroup K := (hR.isBlockData p.1 p.2).2.1
  have hlt : ‖A.tower.generator p.1 p.2 - R.center p‖ < Real.exp (-R.radius p) := coe_lt_nu_iff_norm_lt.mp (hR.isBlockData p.1 p.2).2.2
  have hpos : ((0 : ℝ) : EReal) < addVal (R.normalizedCoord p) := by
    rw [coe_lt_nu_iff_norm_lt, neg_zero, Real.exp_zero, TowerChart.normalizedCoord, norm_div, norm_xpow hF hγ,
      div_lt_one (Real.exp_pos _)]
    exact hlt
  rw [EReal.coe_zero] at hpos
  refine ⟨h1, hpos, ?_⟩
  by_cases hu : R.normalizedCoord p = 0
  · rw [hu, _root_.map_zero, nu_zero_eq_top]; exact EReal.coe_lt_top _
  · rw [nu_eq_addValReal hu] at h1 hpos
    have hv : (0 : ℝ) < addValReal (R.normalizedCoord p) := EReal.coe_pos.mp hpos
    calc ((A.φ' : ℝ) : EReal) < ((A.φ' + addValReal (R.normalizedCoord p) : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = ((A.φ' : ℝ) : EReal) + ((addValReal (R.normalizedCoord p) : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ addVal (E (R.normalizedCoord p)) := h1

theorem derivation_xpow_eq_zero_mul_xpow (hB : TowerFieldsBasicFacts K F) (A : AdaptedTowerData F D) (E : Derivation k Ω Ω)
    (hE0 : ∀ a ∈ A.tower.stageField F (A.tieLength - 1), E a = 0) {ρ : ℝ} (hρ : ρ ∈ divisibleValueGroup K) :
    E (F.valuePow ρ) = 0 * F.valuePow ρ := by
  rw [zero_mul]
  exact hE0 _ (frame_xpow_mem_L hB A.isMaxThick.1 hρ _)

theorem derivation_u_expansion_in_chart (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    {η₀ μ : ℝ} (hη : R0.totalGap = (η₀ : EReal)) (hμ : 0 < μ) (hημ : η₀ < μ / 10)
    (E : Derivation k Ω Ω) (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (κ : A.tower.Index → Ω)
    (hκ : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p))
    (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField)
    (Np N' : A.tower.Index → ℝ) (hNp : ∀ p, Np p ∈ R.lattice) (hN' : ∀ p, N' p ∈ R.lattice)
    (hQ2 : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
      F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (derivNextDefect A R0 E p) ∈ R.stageRing A.tower.numBlocks)
    (hQ2b : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val →
      A.tower.breadthAt F p + ((A.φ' + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal))
    (hQ3 : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → derivNextDefect A R0 E p ∈ R.ringLocalizedMonomial A.tower.numBlocks)
    (hQ9a : ∀ p : A.tower.Index, R.center p - R0.center p ∈ monomialMulSet F.valuePow (R.stageRing p.1.val).toSubring (N' p))
    (hQ9r : ∀ p : A.tower.Index, F.valuePow (R.radius p - R0.radius p) ∈ R.stageRing 0)
    (hQ9n : ∀ p : A.tower.Index, F.valuePow (N' p - R0.radius p) ∈ R.stageRing 0)
    (hQ9b : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((N' p : ℝ) : EReal))
    (hc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p ≠ 0 →
      ((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ' ∈ R.lattice)
    (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val) (t : Fin (A.tower.blockLen b)) :
    ∃ (e0 : Ω) (es : A.tower.Index → Ω),
      E (R.normalizedCoord ⟨b, t⟩) = (chartBlockData A R0 R E κ b).constantPart F.valuePow t + (chartBlockData A R0 R E κ b).companionPart F.valuePow t
        - κ ⟨b, t⟩ * R.normalizedCoord ⟨b, t⟩ + (e0 + ∑ s ∈ yIndicesBelow A b, es s) ∧
      e0 ∈ monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring (Np ⟨b, t⟩ - R.radius ⟨b, t⟩) ∧
      Np ⟨b, t⟩ - R.radius ⟨b, t⟩ ∈ R.lattice ∧ A.φ' + μ / 2 < Np ⟨b, t⟩ - R.radius ⟨b, t⟩ ∧
      ∀ s ∈ yIndicesBelow A b,
        es s ∈ monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring
          (-R.radius ⟨b, t⟩ + (N' ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 R) + Np s) ∧
        -R.radius ⟨b, t⟩ + (N' ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 R) + Np s ∈ R.lattice ∧
        A.φ' + μ / 2 < -R.radius ⟨b, t⟩ + (N' ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 R) + Np s := by
  have hF := hStd.2
  have hT := A.isMaxThick
  have H := rescaledDerivHyp_chartBlockData hStd hC hO A R0 R hR0 hR E κ b hib hc hκ

  have hu0 : ∀ p, R0.normalizedCoord p ∈ R.stageRing A.tower.numBlocks := fun p =>
    chart_R_mono hO.tower_basic_facts hC.eval_dynamic hT.1 R hR (Nat.succ_le_of_lt p.1.isLt) le_rfl
      (u_mem_R_succ_of_sub_a_mem_monomialMulSet hStd hC hO hT.1 R0 R hR0 hR hlat p (N' p) (hN' p) (hQ9a p) (hQ9r p) (hQ9n p))
  obtain ⟨hσ0, hση, hσ⟩ := rhoShiftSum_nonneg_le_eta_mem_Lat hC hT R0 R hR0 hR hu0 hlat hkap
  have hσηR : rhoShiftSum R0 R ≤ η₀ := by rw [hη] at hση; exact EReal.coe_le_coe_iff.mp hση

  have hrtop : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → derivNextDefect A R0 E p ∈ A.topField := fun p hp => by
    have hy0 : ∀ q : A.tower.Index, chartRemainder R0 q ∈ A.topField := fun q =>
      sub_mem (A.tower.L_mono F (Nat.succ_le_of_lt q.1.isLt) (A.tower.y_mem_L_succ F q.1 q.2))
        (A.tower.L_mono F q.1.isLt.le (hO.tower_basic_facts.2.2.2.2 A.tower hT.1 R0 hR0 q).1)
    refine sub_mem (hEtop _ (hy0 p)) (nextOfFamily_mem hF A.tower A.blockConst A.φ' (chartRemainder R0) p A.topField
      (A.tower.L_mono F (Nat.zero_le _)) (fun s => hy0 _) (fun s => A.blockConst_spec ⟨p.1, s⟩ hp))
  have hb : b.val < A.tower.numBlocks := b.isLt

  have htay_p : ∀ t' : Fin (A.tower.blockLen b), (chartBlockData A R0 R E κ b).remainder F.valuePow E t' - (chartBlockData A R0 R E κ b).remainderValue t' ∈
      monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring (Np ⟨b, t'⟩) := fun t' =>
    (evalFrom_mem_Rx_and_sub_mem_monomialMulSet hStd hC hO hT R0 R hR0 hR hu0 hb (hNp _) (hrtop _ hib) (hQ3 _ hib)
      (fun p' hp' => hQ2 ⟨b, t'⟩ hib p' hp')).2
  have htay_s : ∀ s ∈ (chartBlockData A R0 R E κ b).lowerIdx, (chartBlockData A R0 R E κ b).lowerRemainder E s - (chartBlockData A R0 R E κ b).lowerRemainderValue s ∈
      monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring (Np s) := fun s hs => by
    have hs' := mem_filter.mp hs
    have hsi : A.tieLength ≤ s.1.val := (mem_filter.mp hs'.1).2
    have hsb : s.1.val < b.val := hs'.2
    exact (evalFrom_mem_Rx_and_sub_mem_monomialMulSet hStd hC hO hT R0 R hR0 hR hu0 hb (hNp s) (hrtop s hsi) (hQ3 s hsi)
      (fun p' hp' => hQ2 s hsi p' (by omega))).2

  have hlam : ∀ t' : Fin (A.tower.blockLen b), ∀ s ∈ (chartBlockData A R0 R E κ b).lowerIdx, (chartBlockData A R0 R E κ b).centreDeriv t' s ∈
      monomialMulSet F.valuePow (R.stageRing b).toSubring (N' ⟨b, t'⟩ - R0.radius s - rhoShiftSum R0 R) := fun t' s hs =>
    dualCoordDerivation_mem_monomialMulSet_of_mem_monomialMulSet hStd hC hO hD hT R0 R hR0 hR hu0 hlat hkap b.isLt.le (hN' _) (hQ9a ⟨b, t'⟩) s
      (mem_filter.mp hs).2
  have hRle : (R.stageRing b).toSubring ≤ (R.stageRing A.tower.numBlocks).toSubring := fun x hx =>
    chart_R_le_R_top hC.eval_dynamic hT.1 R hR b.isLt.le hx
  obtain ⟨e0, es, he, h0, hs⟩ := TowerBlockData.exists_errorPart_decomp H (R.stageRing A.tower.numBlocks).toSubring (R.stageRing b).toSubring hRle
    (fun t' => Np ⟨b, t'⟩) (fun t' => N' ⟨b, t'⟩) Np R0.radius (rhoShiftSum R0 R) (fun _ => hNp _) (fun _ => hN' _)
    (fun s _ => hNp s) (fun s _ => hlat (hR0.radius_mem_lattice s)) hσ htay_p htay_s hlam t
  have hstar := TowerBlockData.derivation_rescaledCoord_decomp H t
  rw [chartBlockData_u A R0 R E κ b hF hR t, he] at hstar
  have hgap := rho_lt_b_toReal_of_isChart hO.tower_basic_facts A R hR ⟨b, t⟩
  have h1 := hQ2b ⟨b, t⟩ hib
  rw [adaptedTowerData_b_eq_coe_toReal A, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h1
  refine ⟨e0, es, hstar, h0, sub_mem (hNp _) (hR.radius_mem_lattice _), by linarith, fun s hsS => ⟨hs s hsS,
    add_mem (add_mem (neg_mem (hR.radius_mem_lattice _)) (sub_mem (sub_mem (hN' _) (hlat (hR0.radius_mem_lattice s))) hσ))
      (hNp s), ?_⟩⟩
  have hsi : A.tieLength ≤ s.1.val := (mem_filter.mp (mem_filter.mp hsS).1).2
  have h2 := hQ2b s hsi
  rw [adaptedTowerData_b_eq_coe_toReal A, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
  have h3 := hQ9b ⟨b, t⟩ hib
  rw [adaptedTowerData_b_eq_coe_toReal A, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at h3
  have hgap0 := rho_lt_b_toReal_of_isChart hO.tower_basic_facts A R0 hR0 s
  linarith

end

end Foliation.Curves.Local.ThickTowers

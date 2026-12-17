import Foliation.AllRanks.Local.TerminalTower.Statements
import Foliation.AllRanks.Local.TerminalTower.StarFormula
import Foliation.Curves.Local.ThickTowers.CorrectionTermOnData

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.ThickTowers TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω}

structure RescaledTowerData (F : MonomialFrame K) : Type u where
  tower : BlockTower Ω
  maxThick : tower.IsMaximalThick F
  coeff : (p : tower.Index) → Fin (tower.blockLen p.1) → Ω
  coeff_mem_residueCoordAlgClosure : ∀ p s, coeff p s ∈ residueCoordAlgClosure F

namespace RescaledTowerData
variable (A : RescaledTowerData F)

def numTieBlocks (_A : RescaledTowerData F) : ℕ := 0

def phiBound (_A : RescaledTowerData F) : ℝ := 0
theorem numTieBlocks_eq_zero : A.numTieBlocks = 0 := rfl
theorem phiBound_eq_zero : A.phiBound = 0 := rfl
theorem numTieBlocks_le : A.numTieBlocks ≤ A.tower.numBlocks := Nat.zero_le _
abbrev tieField : IntermediateField k Ω := A.tower.stageField F A.numTieBlocks
abbrev topField : IntermediateField k Ω := A.tower.stageField F A.tower.numBlocks
end RescaledTowerData

def residualElem (A : RescaledTowerData F) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (p : A.tower.Index) : Ω :=
  E (chartRemainder R0 p) - blockMatrixComb A.tower A.coeff (chartRemainder R0) p

theorem blockMatrixComb_mem_of_isMonomialFrame (hF : F.IsMonomialFrame) (T : BlockTower Ω) (c : (p : T.Index) → Fin (T.blockLen p.1) → Ω) (z : T.Index → Ω)
    (p : T.Index) (L : IntermediateField k Ω) (hL : frameFieldAlgClosure F ≤ L) (hz : ∀ s, z ⟨p.1, s⟩ ∈ L)
    (hc : ∀ s, c p s ∈ residueCoordAlgClosure F) : blockMatrixComb T c z p ∈ L :=
  sum_mem fun s _ => mul_mem (hL (residueCoordAlgClosure_le_frameFieldAlgClosure (hc s))) (hz s)

section Step6
variable (A : RescaledTowerData F)

def blockIndices : Finset A.tower.Index := univ.filter (fun s : A.tower.Index => A.numTieBlocks ≤ s.1.val)

def indicesBelow (b : ℕ) : Finset A.tower.Index := (blockIndices A).filter (fun s : A.tower.Index => s.1.val < b)

def baseDerivation (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  E - ∑ s ∈ blockIndices A, E (chartRemainder R0 s) • dualCoordDerivation R0 s

theorem derivationKillingLowerCoords_apply (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (z : Ω) :
    baseDerivation A R0 E z = E z - ∑ s ∈ blockIndices A, E (chartRemainder R0 s) * dualCoordDerivation R0 s z := by
  have e := Curves.Local.ThickTowers.derivation_finsetSum_apply (blockIndices A) (fun s => E (chartRemainder R0 s) • dualCoordDerivation R0 s) z
  simp only [baseDerivation, Derivation.coe_sub, Pi.sub_apply, e, Derivation.smul_apply, smul_eq_mul]

variable {A}

theorem derivationKillingLowerCoords_eq_on_tieField (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) : ∀ a ∈ A.tieField, baseDerivation A R0 E a = E a := fun a ha => by
  rw [derivationKillingLowerCoords_apply, sum_eq_zero, sub_zero]
  intro s hs
  rw [dualCoordDerivation_eq_zero_of_mem_L hStd hC hO A.maxThick R0 hR0 s A.numTieBlocks_le (mem_filter.mp hs).2 a ha, mul_zero]

theorem derivationKillingLowerCoords_chartRemainder_eq_zero (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) {s' : A.tower.Index} (hs' : s' ∈ blockIndices A) :
    baseDerivation A R0 E (chartRemainder R0 s') = 0 := by
  rw [derivationKillingLowerCoords_apply, sum_eq_single s']
  · rw [dualCoordDerivation_chartRemainder hStd hC hO A.maxThick R0 hR0, if_pos rfl, mul_one, sub_self]
  · intro s _ hne; rw [dualCoordDerivation_chartRemainder hStd hC hO A.maxThick R0 hR0, if_neg hne, mul_zero]
  · intro h; exact absurd hs' h

theorem eq_derivationKillingLowerCoords_of_agree (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) (θ : Derivation k Ω Ω)
    (hθL : ∀ a ∈ A.tieField, θ a = E a) (hθy : ∀ s ∈ blockIndices A, θ (chartRemainder R0 s) = 0) :
    ∀ z ∈ A.topField, θ z = baseDerivation A R0 E z := by
  have := charZero_valuedField_of_std hStd
  have hF := hStd.2
  let δ : Derivation k Ω Ω := θ - baseDerivation A R0 E
  have hδ : ∀ z, δ z = θ z - baseDerivation A R0 E z := fun z => by simp [δ]
  have hδL : ∀ a ∈ A.tieField, δ a = 0 := fun a ha => by
    rw [hδ, hθL a ha, derivationKillingLowerCoords_eq_on_tieField hStd hC hO R0 hR0 E a ha, sub_self]
  have hk : ∀ z ∈ A.topField, δ z = 0 := derivation_eq_zero_on_L_of_coord hF hO.tower_basic_facts A.maxThick.1 R0 hR0 le_rfl δ (by
    intro e _
    by_cases he : BasisIndexAtLevel F A.tower A.numTieBlocks e
    · exact hδL _ (coord_mem_L hO.tower_basic_facts A.maxThick.1 R0 hR0 he)
    · rcases e with i | j | s
      · exact absurd trivial he
      · exact absurd trivial he
      · have hs : A.numTieBlocks ≤ s.1.val := by simp only [BasisIndexAtLevel] at he; omega
        have hsy : s ∈ blockIndices A := by simp [blockIndices, hs]
        have hγ : R0.radius s ∈ divisibleValueGroup K := (hR0.isBlockData s.1 s.2).2.1
        have e1 : R0.coord (.inr (.inr s)) = F.valuePow (-R0.radius s) * chartRemainder R0 s := by
          show R0.normalizedCoord s = _
          rw [chartRemainder_eq_xpow_rho_mul_u hF R0 hR0 s, ← mul_assoc, frame_xpow_neg_mul_xpow hF hγ, one_mul]
        rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ (chartRemainder R0 s), hθy s hsy,
          derivationKillingLowerCoords_chartRemainder_eq_zero hStd hC hO R0 hR0 E hsy,
          hδL _ (frame_xpow_mem_L hO.tower_basic_facts A.maxThick.1 (neg_mem hγ) A.numTieBlocks)]
        ring)
  intro z hz
  have := hk z hz
  rw [hδ] at this
  exact sub_eq_zero.mp this

theorem apply_eq_derivationKillingLowerCoords_add_sum (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) {b : ℕ} (hb : b ≤ A.tower.numBlocks) :
    ∀ a ∈ A.tower.stageField F b, E a = baseDerivation A R0 E a + ∑ s ∈ indicesBelow A b, dualCoordDerivation R0 s a * E (chartRemainder R0 s) := by
  intro a ha
  have hsplit : ∑ s ∈ (blockIndices A).filter (fun s : A.tower.Index => s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a +
      ∑ s ∈ (blockIndices A).filter (fun s : A.tower.Index => ¬ s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a =
      ∑ s ∈ blockIndices A, E (chartRemainder R0 s) * dualCoordDerivation R0 s a := sum_filter_add_sum_filter_not _ _ _
  have h2 : ∑ s ∈ (blockIndices A).filter (fun s : A.tower.Index => ¬ s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have := (mem_filter.mp hs).2
    rw [dualCoordDerivation_eq_zero_of_mem_L hStd hC hO A.maxThick R0 hR0 s hb (by omega) a ha, mul_zero]
  rw [h2, add_zero] at hsplit
  have h3 : ∑ s ∈ indicesBelow A b, dualCoordDerivation R0 s a * E (chartRemainder R0 s) =
      ∑ s ∈ (blockIndices A).filter (fun s : A.tower.Index => s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a :=
    sum_congr rfl fun s _ => mul_comm _ _
  rw [derivationKillingLowerCoords_apply, ← hsplit, h3]
  ring

end Step6

def blockDataOfChart (A : RescaledTowerData F) (R0 R : TowerChart F A.tower) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω)
    (b : Fin A.tower.numBlocks) : RescaledBlockData k Ω A.tower.Index where
  size := A.tower.blockLen b
  coeff := fun t s => A.coeff ⟨b, t⟩ s
  elem := fun t => chartRemainder R0 ⟨b, t⟩
  center := fun t => R.center ⟨b, t⟩ - R0.center ⟨b, t⟩
  ρ := fun t => R.radius ⟨b, t⟩
  κ := fun t => κ ⟨b, t⟩
  evalResidual := fun t => R.evalFrom b (residualElem A R0 E ⟨b, t⟩)
  lowerIndices := indicesBelow A b
  lowerElem := chartRemainder R0
  lowerComb := blockMatrixComb A.tower A.coeff (chartRemainder R0)
  lowerEvalResidual := fun s => R.evalFrom b (residualElem A R0 E s)
  baseDerivation := baseDerivation A R0 E
  partialDeriv := dualCoordDerivation R0
  levelField := A.tower.stageField F b

section Blk
variable (A : RescaledTowerData F) (R0 R : TowerChart F A.tower) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω)
  (b : Fin A.tower.numBlocks)

theorem blockDataOfChart_residual (t : Fin (A.tower.blockLen b)) : (blockDataOfChart A R0 R E κ b).residual E t = residualElem A R0 E ⟨b, t⟩ := rfl

theorem blockDataOfChart_lowerResidual (s : A.tower.Index) : (blockDataOfChart A R0 R E κ b).lowerResidual E s = residualElem A R0 E s := rfl

theorem blockDataOfChart_coord (hF : F.IsMonomialFrame) (hR : R.IsTowerChart) (t : Fin (A.tower.blockLen b)) :
    (blockDataOfChart A R0 R E κ b).rescaledCoord F.valuePow t = R.normalizedCoord ⟨b, t⟩ := by
  have hγ : R.radius ⟨b, t⟩ ∈ divisibleValueGroup K := (hR.isBlockData b t).2.1
  have hne : F.valuePow (R.radius ⟨b, t⟩) ≠ 0 := hF.valuePow_ne_zero _ hγ
  have h1 := frame_xpow_neg_mul_xpow hF hγ
  simp only [RescaledBlockData.rescaledCoord, blockDataOfChart, chartRemainder, TowerChart.normalizedCoord, BlockTower.elemAt]
  rw [eq_div_iff hne]
  linear_combination (A.tower.generator b t - R.center ⟨b, t⟩) * h1

end Blk

theorem rescaledDerivHyp_blockDataOfChart (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (A : RescaledTowerData F)
    (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω)
    (b : Fin A.tower.numBlocks) (hib : A.numTieBlocks ≤ b.val)
    (hκ : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p)) :
    RescaledDerivHyp (blockDataOfChart A R0 R E κ b) R.lattice F.valuePow E where
  xpow_zero := frame_xpow_zero hStd.2
  xpow_add := frame_xpow_add_of_mem_Lat hStd.2 R hR
  ρ_mem := fun t => hR.radius_mem_lattice _
  κ_eq := fun t => hκ ⟨b, t⟩ hib
  center_mem := fun t => sub_mem (hO.tower_basic_facts.2.2.2.2 A.tower A.maxThick.1 R hR ⟨b, t⟩).1
    (hO.tower_basic_facts.2.2.2.2 A.tower A.maxThick.1 R0 hR0 ⟨b, t⟩).1
  apply_eq_on_levelField := apply_eq_derivationKillingLowerCoords_add_sum hStd hC hO R0 hR0 E b.isLt.le

theorem b_eq_coe_toReal (A : RescaledTowerData F) (p : A.tower.Index) :
    A.tower.breadthAt F p = (((A.tower.breadthAt F p).toReal : ℝ) : EReal) := by
  have h1 : A.tower.breadthAt F p ≠ ⊤ := A.maxThick.2.1 p
  have h2 : A.tower.breadthAt F p ≠ ⊥ := br_intermediateField_ne_bot _ _
  exact (EReal.coe_toReal h1 h2).symm

theorem rho_lt_toReal_b (hB : TowerFieldsBasicFacts K F) (A : RescaledTowerData F) (R : TowerChart F A.tower) (hR : R.IsTowerChart) (p : A.tower.Index) :
    R.radius p < (A.tower.breadthAt F p).toReal := by
  have h1 : ((R.radius p : ℝ) : EReal) < addVal (A.tower.generator p.1 p.2 - R.center p) := (hR.isBlockData p.1 p.2).2.2
  have h2 : addVal (A.tower.generator p.1 p.2 - R.center p) ≤ A.tower.breadthAt F p :=
    nu_sub_le_br_of_mem _ _ (hB.2.2.2.2 A.tower A.maxThick.1 R hR p).1
  have h3 := lt_of_lt_of_le h1 h2
  rw [b_eq_coe_toReal A p] at h3
  exact EReal.coe_lt_coe_iff.mp h3

theorem derivationKillingLowerCoords_mapsTo_level (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (A : RescaledTowerData F)
    (R0 : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) (hEL : ∀ a ∈ A.tieField, E a ∈ A.tieField) :
    ∀ n : ℕ, A.numTieBlocks + n ≤ A.tower.numBlocks → ∀ z ∈ A.tower.stageField F (A.numTieBlocks + n), baseDerivation A R0 E z ∈ A.tower.stageField F (A.numTieBlocks + n) := by
  have := charZero_valuedField_of_std hStd
  intro n
  induction n with
  | zero =>
    intro _ z hz
    rw [derivationKillingLowerCoords_eq_on_tieField hStd hC hO R0 hR0 E z hz]
    exact hEL z hz
  | succ n ih =>
    intro hn
    have hm : A.numTieBlocks + n < A.tower.numBlocks := by omega
    have ih' := ih hm.le
    have e : A.tower.stageField F (A.numTieBlocks + n + 1) = relAlgClosureAdjoin (A.tower.stageField F (A.numTieBlocks + n)) (Set.range (A.tower.generator ⟨A.numTieBlocks + n, hm⟩)) := by
      rw [BlockTower.stageField, dif_pos hm]
    show ∀ z ∈ A.tower.stageField F (A.numTieBlocks + n + 1), baseDerivation A R0 E z ∈ A.tower.stageField F (A.numTieBlocks + n + 1)
    rw [e]
    set S : Set Ω := (A.tower.stageField F (A.numTieBlocks + n) : Set Ω) ∪ Set.range (A.tower.generator ⟨A.numTieBlocks + n, hm⟩) with hS
    have hSE : S ⊆ IntermediateField.adjoin k S := IntermediateField.subset_adjoin k S
    have hLE : (A.tower.stageField F (A.numTieBlocks + n) : Set Ω) ⊆ relAlgClosure (IntermediateField.adjoin k S) := fun x hx =>
      Curves.Local.Derivations.le_relAlgClosure _ (hSE (Or.inl hx))
    refine derivation_mapsTo_relAlgClosure (baseDerivation A R0 E) (IntermediateField.adjoin k S) ?_
    refine derivation_mem_of_mem_adjoin (baseDerivation A R0 E) S _ (fun x hx => Curves.Local.Derivations.le_relAlgClosure _ (hSE hx)) ?_
    rintro x (hx | ⟨t, rfl⟩)
    · exact hLE (ih' x hx)
    · have hq : (⟨⟨A.numTieBlocks + n, hm⟩, t⟩ : A.tower.Index) ∈ blockIndices A := by simp [blockIndices]
      have hy : A.tower.generator ⟨A.numTieBlocks + n, hm⟩ t = chartRemainder R0 ⟨⟨A.numTieBlocks + n, hm⟩, t⟩ + R0.center ⟨⟨A.numTieBlocks + n, hm⟩, t⟩ := by
        simp [chartRemainder, BlockTower.elemAt]
      have ha : R0.center ⟨⟨A.numTieBlocks + n, hm⟩, t⟩ ∈ A.tower.stageField F (A.numTieBlocks + n) :=
        (hO.tower_basic_facts.2.2.2.2 A.tower A.maxThick.1 R0 hR0 ⟨⟨A.numTieBlocks + n, hm⟩, t⟩).1
      rw [hy, map_add, derivationKillingLowerCoords_chartRemainder_eq_zero hStd hC hO R0 hR0 E hq, zero_add]
      exact hLE (ih' _ ha)

theorem nu_derivation_coord_gt (hStd : IsStandardFramedSetup K F) (A : RescaledTowerData F) (R : TowerChart F A.tower) (hR : R.IsTowerChart)
    (E : Derivation k Ω Ω) (hφ : ((A.phiBound : ℝ) : EReal) ≤ derivationOrder E) (p : A.tower.Index) :
    ((A.phiBound : ℝ) : EReal) + addVal (R.normalizedCoord p) ≤ addVal (E (R.normalizedCoord p)) ∧ 0 < addVal (R.normalizedCoord p) ∧
      ((A.phiBound : ℝ) : EReal) < addVal (E (R.normalizedCoord p)) := by
  have hF := hStd.2
  have h1 := le_nu_apply_of_le_phi hφ (R.normalizedCoord p)
  have hγ : R.radius p ∈ divisibleValueGroup K := (hR.isBlockData p.1 p.2).2.1
  have hlt : ‖A.tower.generator p.1 p.2 - R.center p‖ < Real.exp (-R.radius p) := coe_lt_nu_iff_norm_lt.mp (hR.isBlockData p.1 p.2).2.2
  have hpos : ((0 : ℝ) : EReal) < addVal (R.normalizedCoord p) := by
    rw [coe_lt_nu_iff_norm_lt, neg_zero, Real.exp_zero, TowerChart.normalizedCoord, norm_div, Curves.Local.ThickTowers.norm_xpow hF hγ,
      div_lt_one (Real.exp_pos _)]
    exact hlt
  rw [EReal.coe_zero] at hpos
  refine ⟨h1, hpos, ?_⟩
  by_cases hu : R.normalizedCoord p = 0
  · rw [hu, _root_.map_zero, nu_zero']; exact EReal.coe_lt_top _
  · rw [nu_eq_addValReal hu] at h1 hpos
    have hv : (0 : ℝ) < addValReal (R.normalizedCoord p) := EReal.coe_pos.mp hpos
    calc ((A.phiBound : ℝ) : EReal) < ((A.phiBound + addValReal (R.normalizedCoord p) : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = ((A.phiBound : ℝ) : EReal) + ((addValReal (R.normalizedCoord p) : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ addVal (E (R.normalizedCoord p)) := h1

theorem starFormula_chart (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : RescaledTowerData F) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    {η₀ μ : ℝ} (hη : R0.totalGap = (η₀ : EReal)) (hμ : 0 < μ) (hημ : η₀ < μ / 10)
    (E : Derivation k Ω Ω) (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (κ : A.tower.Index → Ω)
    (hκ : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p))
    (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField)
    (Np N' : A.tower.Index → ℝ) (hNp : ∀ p, Np p ∈ R.lattice) (hN' : ∀ p, N' p ∈ R.lattice)
    (hQ2 : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
      F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (residualElem A R0 E p) ∈ R.stageRing A.tower.numBlocks)
    (hQ2b : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val →
      A.tower.breadthAt F p + ((A.phiBound + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal))
    (hQ3 : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → residualElem A R0 E p ∈ R.ringLocalizedMonomial A.tower.numBlocks)
    (hQ9a : ∀ p : A.tower.Index, R.center p - R0.center p ∈ monomialMulSet F.valuePow (R.stageRing p.1.val).toSubring (N' p))
    (hQ9r : ∀ p : A.tower.Index, F.valuePow (R.radius p - R0.radius p) ∈ R.stageRing 0)
    (hQ9n : ∀ p : A.tower.Index, F.valuePow (N' p - R0.radius p) ∈ R.stageRing 0)
    (hQ9b : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((N' p : ℝ) : EReal))
    (b : Fin A.tower.numBlocks) (hib : A.numTieBlocks ≤ b.val) (t : Fin (A.tower.blockLen b)) :
    ∃ (e0 : Ω) (es : A.tower.Index → Ω),
      E (R.normalizedCoord ⟨b, t⟩) = (blockDataOfChart A R0 R E κ b).leadingTerm F.valuePow t + (blockDataOfChart A R0 R E κ b).coupling F.valuePow t
        - κ ⟨b, t⟩ * R.normalizedCoord ⟨b, t⟩ + (e0 + ∑ s ∈ indicesBelow A b, es s) ∧
      e0 ∈ monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring (Np ⟨b, t⟩ - R.radius ⟨b, t⟩) ∧
      Np ⟨b, t⟩ - R.radius ⟨b, t⟩ ∈ R.lattice ∧ A.phiBound + μ / 2 < Np ⟨b, t⟩ - R.radius ⟨b, t⟩ ∧
      ∀ s ∈ indicesBelow A b,
        es s ∈ monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring
          (-R.radius ⟨b, t⟩ + (N' ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 R) + Np s) ∧
        -R.radius ⟨b, t⟩ + (N' ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 R) + Np s ∈ R.lattice ∧
        A.phiBound + μ / 2 < -R.radius ⟨b, t⟩ + (N' ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 R) + Np s := by
  have hF := hStd.2
  have hT := A.maxThick
  have H := rescaledDerivHyp_blockDataOfChart hStd hC hO A R0 R hR0 hR E κ b hib hκ

  have hu0 : ∀ p, R0.normalizedCoord p ∈ R.stageRing A.tower.numBlocks := fun p =>
    chart_R_mono hO.tower_basic_facts hC.eval_dynamic hT.1 R hR (Nat.succ_le_of_lt p.1.isLt) le_rfl
      (u_mem_R_succ_of_sub_a_mem_monomialMulSet hStd hC hO hT.1 R0 R hR0 hR hlat p (N' p) (hN' p) (hQ9a p) (hQ9r p) (hQ9n p))
  obtain ⟨hσ0, hση, hσ⟩ := rhoShiftSum_nonneg_le_eta_mem_Lat hC hT R0 R hR0 hR hu0 hlat hkap
  have hσηR : rhoShiftSum R0 R ≤ η₀ := by rw [hη] at hση; exact EReal.coe_le_coe_iff.mp hση

  have hrtop : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → residualElem A R0 E p ∈ A.topField := fun p hp => by
    have hy0 : ∀ q : A.tower.Index, chartRemainder R0 q ∈ A.topField := fun q =>
      sub_mem (A.tower.L_mono F (Nat.succ_le_of_lt q.1.isLt) (A.tower.y_mem_L_succ F q.1 q.2))
        (A.tower.L_mono F q.1.isLt.le (hO.tower_basic_facts.2.2.2.2 A.tower hT.1 R0 hR0 q).1)
    refine sub_mem (hEtop _ (hy0 p)) (blockMatrixComb_mem_of_isMonomialFrame hF A.tower A.coeff (chartRemainder R0) p A.topField
      (A.tower.L_mono F (Nat.zero_le _)) (fun s => hy0 _) (fun s => A.coeff_mem_residueCoordAlgClosure p s))
  have hb : b.val < A.tower.numBlocks := b.isLt

  have htay_p : ∀ t' : Fin (A.tower.blockLen b), (blockDataOfChart A R0 R E κ b).residual E t' - (blockDataOfChart A R0 R E κ b).evalResidual t' ∈
      monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring (Np ⟨b, t'⟩) := fun t' =>
    (evalFrom_mem_Rx_and_sub_mem_monomialMulSet hStd hC hO hT R0 R hR0 hR hu0 hb (hNp _) (hrtop _ hib) (hQ3 _ hib)
      (fun p' hp' => hQ2 ⟨b, t'⟩ hib p' hp')).2
  have htay_s : ∀ s ∈ (blockDataOfChart A R0 R E κ b).lowerIndices, (blockDataOfChart A R0 R E κ b).lowerResidual E s - (blockDataOfChart A R0 R E κ b).lowerEvalResidual s ∈
      monomialMulSet F.valuePow (R.stageRing A.tower.numBlocks).toSubring (Np s) := fun s hs => by
    have hs' := mem_filter.mp hs
    have hsi : A.numTieBlocks ≤ s.1.val := (mem_filter.mp hs'.1).2
    have hsb : s.1.val < b.val := hs'.2
    exact (evalFrom_mem_Rx_and_sub_mem_monomialMulSet hStd hC hO hT R0 R hR0 hR hu0 hb (hNp s) (hrtop s hsi) (hQ3 s hsi)
      (fun p' hp' => hQ2 s hsi p' (by omega))).2

  have hlam : ∀ t' : Fin (A.tower.blockLen b), ∀ s ∈ (blockDataOfChart A R0 R E κ b).lowerIndices, (blockDataOfChart A R0 R E κ b).partialCenter t' s ∈
      monomialMulSet F.valuePow (R.stageRing b).toSubring (N' ⟨b, t'⟩ - R0.radius s - rhoShiftSum R0 R) := fun t' s hs =>
    dualCoordDerivation_mem_monomialMulSet_of_mem_monomialMulSet hStd hC hO hD hT R0 R hR0 hR hu0 hlat hkap b.isLt.le (hN' _) (hQ9a ⟨b, t'⟩) s
      (mem_filter.mp hs).2
  have hRle : (R.stageRing b).toSubring ≤ (R.stageRing A.tower.numBlocks).toSubring := fun x hx =>
    chart_R_le_R_top hC.eval_dynamic hT.1 R hR b.isLt.le hx
  obtain ⟨e0, es, he, h0, hs⟩ := RescaledBlockData.errorTerm_decomp H (R.stageRing A.tower.numBlocks).toSubring (R.stageRing b).toSubring hRle
    (fun t' => Np ⟨b, t'⟩) (fun t' => N' ⟨b, t'⟩) Np R0.radius (rhoShiftSum R0 R) (fun _ => hNp _) (fun _ => hN' _)
    (fun s _ => hNp s) (fun s _ => hlat (hR0.radius_mem_lattice s)) hσ htay_p htay_s hlam t
  have hstar := RescaledBlockData.starFormula H t
  rw [blockDataOfChart_coord A R0 R E κ b hF hR t, he] at hstar
  have hgap := rho_lt_toReal_b hO.tower_basic_facts A R hR ⟨b, t⟩
  have h1 := hQ2b ⟨b, t⟩ hib
  rw [b_eq_coe_toReal A, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h1
  refine ⟨e0, es, hstar, h0, sub_mem (hNp _) (hR.radius_mem_lattice _), by linarith, fun s hsS => ⟨hs s hsS,
    add_mem (add_mem (neg_mem (hR.radius_mem_lattice _)) (sub_mem (sub_mem (hN' _) (hlat (hR0.radius_mem_lattice s))) hσ))
      (hNp s), ?_⟩⟩
  have hsi : A.numTieBlocks ≤ s.1.val := (mem_filter.mp (mem_filter.mp hsS).1).2
  have h2 := hQ2b s hsi
  rw [b_eq_coe_toReal A, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
  have h3 := hQ9b ⟨b, t⟩ hib
  rw [b_eq_coe_toReal A, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at h3
  have hgap0 := rho_lt_toReal_b hO.tower_basic_facts A R0 hR0 s
  linarith

def evalOnData (A : RescaledTowerData F) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (d : A.tower.Index → Ω × ℝ) (b : ℕ) (q : A.tower.Index) : Ω :=
  evalAlong F A.tower d (Cr q) b A.tower.numBlocks (residualElem A R0 E q)

def rescaledLeadingTerm (A : RescaledTowerData F) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (p : A.tower.Index) (d : A.tower.Index → Ω × ℝ) : Ω :=
  F.valuePow (-(d p).2) * (blockMatrixComb A.tower A.coeff (centreDifference R0 d) p + evalOnData A R0 E Cr d p.1.val p
    - ∑ s ∈ indicesBelow A p.1.val, dualCoordDerivation R0 s (centreDifference R0 d p) * evalOnData A R0 E Cr d p.1.val s
    - baseDerivation A R0 E (centreDifference R0 d p)
    - ∑ s ∈ indicesBelow A p.1.val, dualCoordDerivation R0 s (centreDifference R0 d p) * blockMatrixComb A.tower A.coeff (chartRemainder R0) s)

theorem rescaledLeadingTerm_dependsOnlyAbove (A : RescaledTowerData F) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (p : A.tower.Index) : DependsOnlyAbove p.1.val (rescaledLeadingTerm A R0 E Cr p) := by
  intro d d' h
  have hp : d p = d' p := h p le_rfl
  have ha : centreDifference R0 d p = centreDifference R0 d' p := by simp only [centreDifference, hp]
  have hn : blockMatrixComb A.tower A.coeff (centreDifference R0 d) p = blockMatrixComb A.tower A.coeff (centreDifference R0 d') p := by
    have hs : ∀ s : Fin (A.tower.blockLen p.1), centreDifference R0 d ⟨p.1, s⟩ = centreDifference R0 d' ⟨p.1, s⟩ := fun s => by
      simp only [centreDifference, h ⟨p.1, s⟩ le_rfl]
    unfold blockMatrixComb
    exact sum_congr rfl fun s _ => by rw [hs s]
  have he : ∀ q, evalOnData A R0 E Cr d p.1.val q = evalOnData A R0 E Cr d' p.1.val q := fun q => by
    simp only [evalOnData]; rw [evalAlong_congr_of_eq_above' h]
  simp only [rescaledLeadingTerm, hp, ha, hn, he]

theorem evalOnData_eq (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (A : RescaledTowerData F) (R0 R : TowerChart F A.tower)
    (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.numTieBlocks ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElem A R0 E q) ∈ R.stageRing l)
    {b : ℕ} (hb : b ≤ A.tower.numBlocks) (q : A.tower.Index) (hq : A.numTieBlocks ≤ q.1.val) :
    evalOnData A R0 E Cr R.dataPairs b q = R.evalFrom b (residualElem A R0 E q) :=
  evalAlong_dat_eq_evalFrom_of_xpow_mul_mem_R hStd.2 hC.eval_dynamic A.maxThick.1 R hR le_rfl (hQ10 q hq).1 hb
    (fun j' _ hj' => (hQ10 q hq).2 j' hj')

theorem rescaledLeadingTerm_eq (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (A : RescaledTowerData F) (R0 R : TowerChart F A.tower)
    (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω) (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.numTieBlocks ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElem A R0 E q) ∈ R.stageRing l)
    (b : Fin A.tower.numBlocks) (hib : A.numTieBlocks ≤ b.val) (t : Fin (A.tower.blockLen b)) :
    rescaledLeadingTerm A R0 E Cr ⟨b, t⟩ R.dataPairs = (blockDataOfChart A R0 R E κ b).leadingTerm F.valuePow t := by
  have h1 := evalOnData_eq hStd hC A R0 R hR E Cr hQ10 b.isLt.le
  have hsum : ∑ s ∈ indicesBelow A b.val, dualCoordDerivation R0 s (centreDifference R0 R.dataPairs ⟨b, t⟩) * evalOnData A R0 E Cr R.dataPairs b.val s =
      ∑ s ∈ indicesBelow A b.val, dualCoordDerivation R0 s (centreDifference R0 R.dataPairs ⟨b, t⟩) * R.evalFrom b (residualElem A R0 E s) :=
    sum_congr rfl fun s hs => by
      rw [h1 s (mem_filter.mp (mem_filter.mp hs).1).2]
  simp only [rescaledLeadingTerm]
  rw [h1 ⟨b, t⟩ hib, hsum]
  rfl

theorem rescaledLeadingTerm_mem_level (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : RescaledTowerData F) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    (E : Derivation k Ω Ω) (hEL : ∀ a ∈ A.tieField, E a ∈ A.tieField) (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.numTieBlocks ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElem A R0 E q) ∈ R.stageRing l)
    (p : A.tower.Index) (hp : A.numTieBlocks ≤ p.1.val) : rescaledLeadingTerm A R0 E Cr p R.dataPairs ∈ A.tower.stageField F p.1 := by
  have hF := hStd.2
  have hB := hO.tower_basic_facts
  have hT := A.maxThick
  set b := p.1.val with hbdef
  have hbJ : b ≤ A.tower.numBlocks := p.1.isLt.le
  have hLb : ∀ q : A.tower.Index, q.1.val ≤ b → R.center q ∈ A.tower.stageField F b ∧ R0.center q ∈ A.tower.stageField F b := fun q hq =>
    ⟨A.tower.L_mono F hq (hB.2.2.2.2 A.tower hT.1 R hR q).1, A.tower.L_mono F hq (hB.2.2.2.2 A.tower hT.1 R0 hR0 q).1⟩
  have hap : centreDifference R0 R.dataPairs p ∈ A.tower.stageField F b := sub_mem (hLb p le_rfl).1 (hLb p le_rfl).2

  have hev : ∀ q : A.tower.Index, A.numTieBlocks ≤ q.1.val → evalOnData A R0 E Cr R.dataPairs b q ∈ A.tower.stageField F b := fun q hq => by
    have hCq := (hQ10 q hq).1
    have hCG : Cr q ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' R hR hCq
    have h1 := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT.1 R hR hbJ ((hQ10 q hq).2 b hbJ)).1
    have e : evalOnData A R0 E Cr R.dataPairs b q =
        F.valuePow (-Cr q) * (F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) b A.tower.numBlocks (residualElem A R0 E q)) := by
      rw [← mul_assoc, frame_xpow_neg_mul_xpow hF hCG, one_mul]; rfl
    rw [e]
    exact mul_mem (frame_xpow_mem_L hB hT.1 (neg_mem hCG) b) h1

  have hlam : ∀ s ∈ indicesBelow A b, dualCoordDerivation R0 s (centreDifference R0 R.dataPairs p) ∈ A.tower.stageField F b := fun s hs => by
    have hsb : s.1.val < b := (mem_filter.mp hs).2
    have hapJ : centreDifference R0 R.dataPairs p ∈ A.tower.stageField F A.tower.numBlocks := A.tower.L_mono F hbJ hap
    rw [dualCoordDerivation_apply, (basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts hT R0 (.inr (.inr s))).2 ⟨_, hapJ⟩]
    refine mul_mem (frame_xpow_mem_L hB hT.1 (neg_mem (hR0.isBlockData s.1 s.2).2.1) b) ?_
    exact ((hD.basisDerivation_preserves_level A.tower hT.1 R0 hR0 b hbJ (.inr (.inr s)) ⟨_, hapJ⟩).1
      (show BasisIndexAtLevel F A.tower b (.inr (.inr s)) from hsb)).1 hap

  have hpar : baseDerivation A R0 E (centreDifference R0 R.dataPairs p) ∈ A.tower.stageField F b := by
    have := derivationKillingLowerCoords_mapsTo_level hStd hC hO A R0 hR0 E hEL (b - A.numTieBlocks) (by omega)
    have e : A.numTieBlocks + (b - A.numTieBlocks) = b := by omega
    rw [e] at this
    exact this _ hap

  have hy0 : ∀ q : A.tower.Index, q.1.val < b → chartRemainder R0 q ∈ A.tower.stageField F b := fun q hq =>
    sub_mem (A.tower.L_mono F (Nat.succ_le_of_lt hq) (A.tower.y_mem_L_succ F q.1 q.2)) (hLb q hq.le).2
  have hnA : blockMatrixComb A.tower A.coeff (centreDifference R0 R.dataPairs) p ∈ A.tower.stageField F b :=
    blockMatrixComb_mem_of_isMonomialFrame hF A.tower A.coeff (centreDifference R0 R.dataPairs) p _ (A.tower.L_mono F (Nat.zero_le _))
      (fun s => sub_mem (hLb ⟨p.1, s⟩ le_rfl).1 (hLb ⟨p.1, s⟩ le_rfl).2) (fun s => A.coeff_mem_residueCoordAlgClosure p s)
  have hn0 : ∀ s ∈ indicesBelow A b, blockMatrixComb A.tower A.coeff (chartRemainder R0) s ∈ A.tower.stageField F b := fun s hs => by
    have hsb : s.1.val < b := (mem_filter.mp hs).2
    have hsi : A.numTieBlocks ≤ s.1.val := (mem_filter.mp (mem_filter.mp hs).1).2
    exact blockMatrixComb_mem_of_isMonomialFrame hF A.tower A.coeff (chartRemainder R0) s _ (A.tower.L_mono F (Nat.zero_le _))
      (fun s' => hy0 ⟨s.1, s'⟩ hsb) (fun s' => A.coeff_mem_residueCoordAlgClosure s s')
  have hρ : (R.dataPairs p).2 ∈ divisibleValueGroup K := (hR.isBlockData p.1 p.2).2.1
  refine mul_mem (frame_xpow_mem_L hB hT.1 (neg_mem hρ) b) ?_
  refine sub_mem (sub_mem (sub_mem (add_mem hnA (hev p hp)) ?_) hpar) ?_
  · exact sum_mem fun s hs => mul_mem (hlam s hs) (hev s (mem_filter.mp (mem_filter.mp hs).1).2)
  · exact sum_mem fun s hs => mul_mem (hlam s hs) (hn0 s hs)

theorem rescaledLeadingTerm_eq_zero_or_nu_gt (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : RescaledTowerData F) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    {η₀ μ : ℝ} (hη : R0.totalGap = (η₀ : EReal)) (hμ : 0 < μ) (hημ : η₀ < μ / 10)
    (E : Derivation k Ω Ω) (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (hφE : ((A.phiBound : ℝ) : EReal) ≤ derivationOrder E)
    (κ : A.tower.Index → Ω)
    (hκ : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p))
    (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField)
    (Np N' : A.tower.Index → ℝ) (hNp : ∀ p, Np p ∈ R.lattice) (hN' : ∀ p, N' p ∈ R.lattice)
    (hQ2 : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
      F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (residualElem A R0 E p) ∈ R.stageRing A.tower.numBlocks)
    (hQ2b : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val →
      A.tower.breadthAt F p + ((A.phiBound + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal))
    (hQ3 : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → residualElem A R0 E p ∈ R.ringLocalizedMonomial A.tower.numBlocks)
    (hQ9a : ∀ p : A.tower.Index, R.center p - R0.center p ∈ monomialMulSet F.valuePow (R.stageRing p.1.val).toSubring (N' p))
    (hQ9r : ∀ p : A.tower.Index, F.valuePow (R.radius p - R0.radius p) ∈ R.stageRing 0)
    (hQ9n : ∀ p : A.tower.Index, F.valuePow (N' p - R0.radius p) ∈ R.stageRing 0)
    (hQ9b : ∀ p : A.tower.Index, A.numTieBlocks ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((N' p : ℝ) : EReal))
    (b : Fin A.tower.numBlocks) (hib : A.numTieBlocks ≤ b.val) (t : Fin (A.tower.blockLen b))
    (hCv : ((A.phiBound : ℝ) : EReal) < addVal ((blockDataOfChart A R0 R E κ b).coupling F.valuePow t))
    (hκv : ((A.phiBound : ℝ) : EReal) < addVal (κ ⟨b, t⟩ * R.normalizedCoord ⟨b, t⟩)) :
    (blockDataOfChart A R0 R E κ b).leadingTerm F.valuePow t ≠ 0 → A.phiBound < addValReal ((blockDataOfChart A R0 R E κ b).leadingTerm F.valuePow t) := by
  have hF := hStd.2
  obtain ⟨e0, es, hstar, h0, h0L, h0b, hs⟩ := starFormula_chart hStd hC hO hD A R0 R hR0 hR hη hμ hημ E hEtop κ hκ
    hlat hkap Np N' hNp hN' hQ2 hQ2b hQ3 hQ9a hQ9r hQ9n hQ9b b hib t
  have hv := (nu_derivation_coord_gt hStd A R hR E hφE ⟨b, t⟩).2.2
  have hG : (blockDataOfChart A R0 R E κ b).leadingTerm F.valuePow t = E (R.normalizedCoord ⟨b, t⟩) - (blockDataOfChart A R0 R E κ b).coupling F.valuePow t
      + κ ⟨b, t⟩ * R.normalizedCoord ⟨b, t⟩ - (e0 + ∑ s ∈ indicesBelow A b, es s) := by
    rw [hstar]; ring
  have hmem : (blockDataOfChart A R0 R E κ b).leadingTerm F.valuePow t ∈ nuGtAddSubgroup Ω A.phiBound := by
    rw [hG]
    refine sub_mem (add_mem (sub_mem (mem_nuGtAddSubgroup.mpr hv) (mem_nuGtAddSubgroup.mpr hCv)) (mem_nuGtAddSubgroup.mpr hκv)) ?_
    refine add_mem (mem_nuGtAddSubgroup_of_mem_monomialMulSet hF hC A.maxThick.1 R hR (mem_divisibleValueGroup_of_mem_lat' R hR h0L) (by linarith) h0) ?_
    refine sum_mem fun s hsS => ?_
    obtain ⟨h1, h2, h3⟩ := hs s hsS
    exact mem_nuGtAddSubgroup_of_mem_monomialMulSet hF hC A.maxThick.1 R hR (mem_divisibleValueGroup_of_mem_lat' R hR h2) (by linarith) h1
  intro hG0
  have := mem_nuGtAddSubgroup.mp hmem
  rw [nu_eq_addValReal hG0] at this
  exact EReal.coe_lt_coe_iff.mp this

theorem phiBound_lt_nu_blockCoupling (hStd : IsStandardFramedSetup K F) (hO : DifferentialFormFacts K F) (A : RescaledTowerData F) (R0 R : TowerChart F A.tower)
    (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω) (b : Fin A.tower.numBlocks)
    (hpat : ∀ t t' : Fin (A.tower.blockLen b), R.radius ⟨b, t'⟩ = R.radius ⟨b, t⟩)
    (t : Fin (A.tower.blockLen b)) :
    ((A.phiBound : ℝ) : EReal) < addVal ((blockDataOfChart A R0 R E κ b).coupling F.valuePow t) := by
  have hF := hStd.2
  have hρ : ∀ t' : Fin (A.tower.blockLen b), R.radius ⟨b, t'⟩ ∈ divisibleValueGroup K := fun t' => (hR.isBlockData b t').2.1
  have hu : ∀ t' : Fin (A.tower.blockLen b), (blockDataOfChart A R0 R E κ b).rescaledCoord F.valuePow t' = R.normalizedCoord ⟨b, t'⟩ :=
    fun t' => blockDataOfChart_coord A R0 R E κ b hF hR t'
  apply mem_nuGtAddSubgroup.mp
  show blockCoupling F.valuePow (fun t s => A.coeff ⟨b, t⟩ s) (fun s => R.radius ⟨b, s⟩) ((blockDataOfChart A R0 R E κ b).rescaledCoord F.valuePow) t ∈ _
  simp only [blockCoupling]
  refine sum_mem fun s _ => ?_
  by_cases h0 : A.coeff ⟨b, t⟩ s = 0
  · rw [h0, zero_mul, zero_mul]; exact zero_mem _
  · have hκ0 := A.coeff_mem_residueCoordAlgClosure ⟨b, t⟩ s
    have hn1 : ‖A.coeff ⟨b, t⟩ s‖ = 1 := hO.residueField_monomial_facts.1 _ hκ0 h0
    have hle : A.phiBound ≤ R.radius ⟨b, s⟩ - R.radius ⟨b, t⟩ := by rw [hpat t s, sub_self, A.phiBound_eq_zero]
    have hm := xpow_mul_mem_nuGtAddSubgroup hF (sub_mem (hρ s) (hρ t)) hle (norm_chart_u_lt_one hF R hR ⟨b, s⟩)
    rw [mul_assoc, hu s]
    show ‖A.coeff ⟨b, t⟩ s * _‖ < _
    rw [norm_mul, hn1, one_mul]
    exact hm

end

end Foliation.AllRanks.Local.TerminalTower

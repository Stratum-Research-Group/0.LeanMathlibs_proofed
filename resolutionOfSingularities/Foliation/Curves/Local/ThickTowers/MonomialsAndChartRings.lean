import Foliation.Curves.Local.ThickTowers.RescaledDerivative
import Foliation.Curves.Local.ThickTowers.SmallChartAndDefect
import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

open ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem frame_xpow_zero (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h := hF.valuePow_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  have hne := hF.valuePow_ne_zero 0 (zero_mem _)
  have h2 : F.valuePow 0 * (F.valuePow 0 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h0 | h1
  · exact absurd h0 hne
  · exact sub_eq_zero.mp h1

theorem frame_xpow_add_of_mem_Lat (hF : F.IsMonomialFrame) {T : BlockTower Ω} (c : TowerChart F T) (hc : c.IsTowerChart) :
    ∀ a ∈ c.lattice, ∀ b ∈ c.lattice, F.valuePow (a + b) = F.valuePow a * F.valuePow b := fun a ha b hb =>
  hF.valuePow_add a (mem_divisibleValueGroup_of_mem_lat' c hc ha) b (mem_divisibleValueGroup_of_mem_lat' c hc hb)

theorem frame_xpow_neg_mul_xpow (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow (-γ) * F.valuePow γ = 1 := by
  rw [← hF.valuePow_add _ (neg_mem hγ) _ hγ, neg_add_cancel, frame_xpow_zero hF]

theorem frame_xpow_mem_L (hB : TowerFieldsBasicFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K)
    (l : ℕ) : F.valuePow γ ∈ T.stageField F l :=
  (hB.2.2.2.1 T hT 0 l (Nat.zero_le _)).1 (hB.1 γ hγ)

theorem chart_R_le_R_top (hL9 : ChartEvaluationProperties K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    {j : ℕ} (hj : j ≤ T.numBlocks) : c.stageRing j ≤ c.stageRing T.numBlocks := by
  intro x hx
  have e := (hL9.1 T hT c hc).2 j hj
  have : x ∈ (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j := by rw [e]; exact hx
  exact this.1

theorem chart_R_mono (hB : TowerFieldsBasicFacts K F) (hL9 : ChartEvaluationProperties K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (c : TowerChart F T)
    (hc : c.IsTowerChart) {j j' : ℕ} (h : j ≤ j') (hj' : j' ≤ T.numBlocks) : c.stageRing j ≤ c.stageRing j' := by
  intro x hx
  have e := (hL9.1 T hT c hc).2 j (h.trans hj')
  have e' := (hL9.1 T hT c hc).2 j' hj'
  have h1 : x ∈ (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j := by rw [e]; exact hx
  have h2 : x ∈ (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j' := ⟨h1.1, (hB.2.2.2.1 T hT j j' h).1 h1.2⟩
  rw [e'] at h2; exact h2

theorem mem_chart_R_of_mem_R_top_of_mem_L (hL9 : ChartEvaluationProperties K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    {j : ℕ} (hj : j ≤ T.numBlocks) {x : Ω} (h1 : x ∈ c.stageRing T.numBlocks) (h2 : x ∈ T.stageField F j) : x ∈ c.stageRing j := by
  have e := (hL9.1 T hT c hc).2 j hj
  have : x ∈ (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j := ⟨h1, h2⟩
  rw [e] at this; exact this

theorem chart_u_mem_R_of_lt (hL7 : ChartRingsRegularHenselisation K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    {j : ℕ} (hj : j ≤ T.numBlocks) (p : T.Index) (hp : p.1.val < j) : c.normalizedCoord p ∈ c.stageRing j := by
  have h := ((hL7 T hT c hc).2 j hj).2.2.1.1
  exact h (Algebra.subset_adjoin (Or.inr ⟨p, hp, rfl⟩))

theorem mem_L_and_norm_le_one_of_mem_chart_R (hL7 : ChartRingsRegularHenselisation K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    {j : ℕ} (hj : j ≤ T.numBlocks) {x : Ω} (hx : x ∈ c.stageRing j) : x ∈ T.stageField F j ∧ ‖x‖ ≤ 1 :=
  ((hL7 T hT c hc).2 j hj).1 hx

theorem chartRemainder_eq_xpow_rho_mul_u (hF : F.IsMonomialFrame) {T : BlockTower Ω} (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    chartRemainder c p = F.valuePow (c.radius p) * c.normalizedCoord p := by
  have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ ((hc.isBlockData p.1 p.2).2.1)
  simp only [chartRemainder, TowerChart.normalizedCoord]
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]

section Der
variable {T : BlockTower Ω}

theorem charZero_valuedField_of_std (hStd : IsStandardFramedSetup K F) : CharZero Ω := by
  have : CharZero k := hStd.1.1
  exact charZero_of_injective_algebraMap (algebraMap k Ω).injective

theorem basisDerivationExtension_coord_eq_zero_of_mem_L (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F)
    (c : TowerChart F T) (hc : c.IsTowerChart) (s : T.Index) {l : ℕ} (hl : l ≤ T.numBlocks) (hsl : l ≤ s.1.val) :
    ∀ a ∈ T.stageField F l, basisDerivationExtension c (.inr (.inr s)) a = 0 := by
  have := charZero_valuedField_of_std hStd
  refine derivation_eq_zero_on_L_of_coord hStd.2 hO.tower_basic_facts hT.1 c hc hl _ (fun e he => ?_)
  rw [basisDerivationExtension_coord hC.logDerivations_free hO.maxThickTower_facts hO.tower_basic_facts hT c hc, if_neg]
  rintro rfl
  simp only [BasisIndexAtLevel] at he
  omega

theorem basisDerivationExtension_coord_u (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F) (c : TowerChart F T)
    (hc : c.IsTowerChart) (s s' : T.Index) :
    basisDerivationExtension c (.inr (.inr s)) (c.normalizedCoord s') = if s = s' then 1 else 0 := by
  have e : c.normalizedCoord s' = c.coord (.inr (.inr s')) := rfl
  rw [e, basisDerivationExtension_coord hC.logDerivations_free hO.maxThickTower_facts hO.tower_basic_facts hT c hc]
  by_cases h : s = s'
  · subst h; simp [chartNormalizer]
  · rw [if_neg (fun h' => h (by simpa using h')), if_neg h]

def dualCoordDerivation (c : TowerChart F T) (s : T.Index) : Derivation k Ω Ω := F.valuePow (-c.radius s) • basisDerivationExtension c (.inr (.inr s))

theorem dualCoordDerivation_apply (c : TowerChart F T) (s : T.Index) (z : Ω) :
    dualCoordDerivation c s z = F.valuePow (-c.radius s) * basisDerivationExtension c (.inr (.inr s)) z := by
  simp [dualCoordDerivation, Derivation.smul_apply, smul_eq_mul]

theorem dualCoordDerivation_eq_zero_of_mem_L (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F)
    (c : TowerChart F T) (hc : c.IsTowerChart) (s : T.Index) {l : ℕ} (hl : l ≤ T.numBlocks) (hsl : l ≤ s.1.val) :
    ∀ a ∈ T.stageField F l, dualCoordDerivation c s a = 0 := fun a ha => by
  rw [dualCoordDerivation_apply, basisDerivationExtension_coord_eq_zero_of_mem_L hStd hC hO hT c hc s hl hsl a ha, mul_zero]

theorem dualCoordDerivation_chartRemainder (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsMaximalThick F)
    (c : TowerChart F T) (hc : c.IsTowerChart) (s s' : T.Index) :
    dualCoordDerivation c s (chartRemainder c s') = if s = s' then 1 else 0 := by
  have hF := hStd.2
  have hγ : c.radius s' ∈ divisibleValueGroup K := (hc.isBlockData s'.1 s'.2).2.1
  have hx0 : basisDerivationExtension c (.inr (.inr s)) (F.valuePow (c.radius s')) = 0 :=
    basisDerivationExtension_coord_eq_zero_of_mem_L hStd hC hO hT c hc s (Nat.zero_le _) (Nat.zero_le _) _
      (frame_xpow_mem_L hO.tower_basic_facts hT.1 hγ 0)
  rw [chartRemainder_eq_xpow_rho_mul_u hF c hc s', dualCoordDerivation_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hx0,
    basisDerivationExtension_coord_u hC hO hT c hc, mul_zero, add_zero]
  by_cases h : s = s'
  · subst h; simp only [if_true, mul_one]; exact frame_xpow_neg_mul_xpow hF hγ
  · simp only [h, if_false, mul_zero]

end Der

section Step6
variable {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)

def yIndices : Finset A.tower.Index := univ.filter (fun s : A.tower.Index => A.tieLength ≤ s.1.val)

def yIndicesBelow (b : ℕ) : Finset A.tower.Index := (yIndices A).filter (fun s : A.tower.Index => s.1.val < b)

def derivationKillingYCoords (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  E - ∑ s ∈ yIndices A, E (chartRemainder R0 s) • dualCoordDerivation R0 s

theorem derivationKillingYCoords_apply (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (z : Ω) :
    derivationKillingYCoords A R0 E z = E z - ∑ s ∈ yIndices A, E (chartRemainder R0 s) * dualCoordDerivation R0 s z := by
  have e := derivation_finsetSum_apply (yIndices A) (fun s => E (chartRemainder R0 s) • dualCoordDerivation R0 s) z
  simp only [derivationKillingYCoords, Derivation.coe_sub, Pi.sub_apply, e, Derivation.smul_apply, smul_eq_mul]

variable {A}

theorem derivationKillingYCoords_of_mem_tieField (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) : ∀ a ∈ A.tieField, derivationKillingYCoords A R0 E a = E a := fun a ha => by
  rw [derivationKillingYCoords_apply, sum_eq_zero, sub_zero]
  intro s hs
  rw [dualCoordDerivation_eq_zero_of_mem_L hStd hC hO A.isMaxThick R0 hR0 s A.tieLength_le (mem_filter.mp hs).2 a ha, mul_zero]

theorem derivationKillingYCoords_chartRemainder (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) {s' : A.tower.Index} (hs' : s' ∈ yIndices A) :
    derivationKillingYCoords A R0 E (chartRemainder R0 s') = 0 := by
  rw [derivationKillingYCoords_apply, sum_eq_single s']
  · rw [dualCoordDerivation_chartRemainder hStd hC hO A.isMaxThick R0 hR0, if_pos rfl, mul_one, sub_self]
  · intro s _ hne; rw [dualCoordDerivation_chartRemainder hStd hC hO A.isMaxThick R0 hR0, if_neg hne, mul_zero]
  · intro h; exact absurd hs' h

theorem derivationKillingYCoords_unique (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) (θ : Derivation k Ω Ω)
    (hθL : ∀ a ∈ A.tieField, θ a = E a) (hθy : ∀ s ∈ yIndices A, θ (chartRemainder R0 s) = 0) :
    ∀ z ∈ A.topField, θ z = derivationKillingYCoords A R0 E z := by
  have := charZero_valuedField_of_std hStd
  have hF := hStd.2
  let δ : Derivation k Ω Ω := θ - derivationKillingYCoords A R0 E
  have hδ : ∀ z, δ z = θ z - derivationKillingYCoords A R0 E z := fun z => by simp [δ]
  have hδL : ∀ a ∈ A.tieField, δ a = 0 := fun a ha => by
    rw [hδ, hθL a ha, derivationKillingYCoords_of_mem_tieField hStd hC hO R0 hR0 E a ha, sub_self]
  have hk : ∀ z ∈ A.topField, δ z = 0 := derivation_eq_zero_on_L_of_coord hF hO.tower_basic_facts A.isMaxThick.1 R0 hR0 le_rfl δ (by
    intro e _
    by_cases he : BasisIndexAtLevel F A.tower A.tieLength e
    · exact hδL _ (coord_mem_L hO.tower_basic_facts A.isMaxThick.1 R0 hR0 he)
    · rcases e with i | j | s
      · exact absurd trivial he
      · exact absurd trivial he
      · have hs : A.tieLength ≤ s.1.val := by simp only [BasisIndexAtLevel] at he; omega
        have hsy : s ∈ yIndices A := by simp [yIndices, hs]
        have hγ : R0.radius s ∈ divisibleValueGroup K := (hR0.isBlockData s.1 s.2).2.1
        have e1 : R0.coord (.inr (.inr s)) = F.valuePow (-R0.radius s) * chartRemainder R0 s := by
          show R0.normalizedCoord s = _
          rw [chartRemainder_eq_xpow_rho_mul_u hF R0 hR0 s, ← mul_assoc, frame_xpow_neg_mul_xpow hF hγ, one_mul]
        rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ (chartRemainder R0 s), hθy s hsy,
          derivationKillingYCoords_chartRemainder hStd hC hO R0 hR0 E hsy,
          hδL _ (frame_xpow_mem_L hO.tower_basic_facts A.isMaxThick.1 (neg_mem hγ) A.tieLength)]
        ring)
  intro z hz
  have := hk z hz
  rw [hδ] at this
  exact sub_eq_zero.mp this

theorem derivation_eq_derivationKillingYCoords_add_sum (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (R0 : TowerChart F A.tower)
    (hR0 : R0.IsTowerChart) (E : Derivation k Ω Ω) {b : ℕ} (hb : b ≤ A.tower.numBlocks) :
    ∀ a ∈ A.tower.stageField F b, E a = derivationKillingYCoords A R0 E a + ∑ s ∈ yIndicesBelow A b, dualCoordDerivation R0 s a * E (chartRemainder R0 s) := by
  intro a ha
  have hsplit : ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a +
      ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => ¬ s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a =
      ∑ s ∈ yIndices A, E (chartRemainder R0 s) * dualCoordDerivation R0 s a := sum_filter_add_sum_filter_not _ _ _
  have h2 : ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => ¬ s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have := (mem_filter.mp hs).2
    rw [dualCoordDerivation_eq_zero_of_mem_L hStd hC hO A.isMaxThick R0 hR0 s hb (by omega) a ha, mul_zero]
  rw [h2, add_zero] at hsplit
  have h3 : ∑ s ∈ yIndicesBelow A b, dualCoordDerivation R0 s a * E (chartRemainder R0 s) =
      ∑ s ∈ (yIndices A).filter (fun s : A.tower.Index => s.1.val < b), E (chartRemainder R0 s) * dualCoordDerivation R0 s a :=
    sum_congr rfl fun s _ => mul_comm _ _
  rw [derivationKillingYCoords_apply, ← hsplit, h3]
  ring

end Step6

section Claim
variable {T : BlockTower Ω}

theorem u_mem_R_succ_of_sub_a_mem_monomialMulSet (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hT : T.IsBlockTower F)
    (R0 R : TowerChart F T) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart) (hlat : R0.lattice ≤ R.lattice) (p : T.Index)
    (N' : ℝ) (hN' : N' ∈ R.lattice)
    (ha : R.center p - R0.center p ∈ monomialMulSet F.valuePow (R.stageRing p.1.val).toSubring N')
    (h1 : F.valuePow (R.radius p - R0.radius p) ∈ R.stageRing 0) (h2 : F.valuePow (N' - R0.radius p) ∈ R.stageRing 0) :
    R0.normalizedCoord p ∈ R.stageRing (p.1.val + 1) := by
  have hF := hStd.2
  obtain ⟨r, hr, hra⟩ := ha
  have hr' : r ∈ R.stageRing p.1.val := hr
  have hρ0 : R0.radius p ∈ R.lattice := hlat (hR0.radius_mem_lattice p)
  have hρ : R.radius p ∈ R.lattice := hR.radius_mem_lattice p
  have hadd := frame_xpow_add_of_mem_Lat hF R hR
  have e1 : F.valuePow (R0.radius p) * F.valuePow (N' - R0.radius p) = F.valuePow N' := by
    rw [← hadd _ hρ0 _ (sub_mem hN' hρ0)]; congr 1; ring
  have e2 : F.valuePow (R0.radius p) * F.valuePow (R.radius p - R0.radius p) = F.valuePow (R.radius p) := by
    rw [← hadd _ hρ0 _ (sub_mem hρ hρ0)]; congr 1; ring
  have hyR : T.elemAt p - R.center p = F.valuePow (R.radius p) * R.normalizedCoord p := chartRemainder_eq_xpow_rho_mul_u hF R hR p
  have hne0 : F.valuePow (R0.radius p) ≠ 0 := hF.valuePow_ne_zero _ (mem_divisibleValueGroup_of_mem_lat' R0 hR0 (hR0.radius_mem_lattice p))
  have key : R0.normalizedCoord p = F.valuePow (N' - R0.radius p) * r + F.valuePow (R.radius p - R0.radius p) * R.normalizedCoord p := by
    rw [TowerChart.normalizedCoord, div_eq_iff hne0]
    have : T.elemAt p - R0.center p = (R.center p - R0.center p) + (T.elemAt p - R.center p) := by ring
    rw [this, hra, hyR, ← e1, ← e2]; ring
  have hJ : p.1.val + 1 ≤ T.numBlocks := p.1.isLt
  rw [key]
  refine add_mem (mul_mem (chart_R_mono hO.tower_basic_facts hC.eval_dynamic hT R hR (Nat.zero_le _) hJ h2)
    (chart_R_mono hO.tower_basic_facts hC.eval_dynamic hT R hR (Nat.le_succ _) hJ hr'))
    (mul_mem (chart_R_mono hO.tower_basic_facts hC.eval_dynamic hT R hR (Nat.zero_le _) hJ h1)
      (chart_u_mem_R_of_lt hC.truncations_regularLocal hT R hR hJ p (Nat.lt_succ_self _)))

def rhoShiftSum (R0 R : TowerChart F T) : ℝ := ∑ p, (R.radius p - R0.radius p)

theorem rhoShiftSum_nonneg_le_eta_mem_Lat (hC : ChartFacts K F) (hT : T.IsMaximalThick F) (R0 R : TowerChart F T) (hR0 : R0.IsTowerChart)
    (hR : R.IsTowerChart) (hu0 : ∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks) (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField) :
    0 ≤ rhoShiftSum R0 R ∧ ((rhoShiftSum R0 R : ℝ) : EReal) ≤ R0.totalGap ∧ rhoShiftSum R0 R ∈ R.lattice := by
  obtain ⟨-, h0, hle, -⟩ := hC.lattice_change_of_chart T hT.1 hT.2.1 R0 R hR0 hR hu0 hlat hkap
  exact ⟨h0, hle, sum_mem fun p _ => sub_mem (hR.radius_mem_lattice p) (hlat (hR0.radius_mem_lattice p))⟩

theorem dualCoordDerivation_mem_monomialMulSet_of_mem_monomialMulSet (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (hD : ChartDerivedFacts K F) (hT : T.IsMaximalThick F) (R0 R : TowerChart F T) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    (hu0 : ∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks) (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField)
    {b : ℕ} (hb : b ≤ T.numBlocks) {a : Ω} {N' : ℝ} (hN' : N' ∈ R.lattice)
    (ha : a ∈ monomialMulSet F.valuePow (R.stageRing b).toSubring N') (s : T.Index) (hs : s.1.val < b) :
    dualCoordDerivation R0 s a ∈ monomialMulSet F.valuePow (R.stageRing b).toSubring (N' - R0.radius s - rhoShiftSum R0 R) := by
  have hF := hStd.2
  obtain ⟨-, -, -, -, ⟨sL, hsL, hLam⟩, -⟩ := hC.lattice_change_of_chart T hT.1 hT.2.1 R0 R hR0 hR hu0 hlat hkap
  obtain ⟨r, hr, rfl⟩ := ha
  have hrb : r ∈ R.stageRing b := hr
  have hrJ : r ∈ R.stageRing T.numBlocks := chart_R_le_R_top hC.eval_dynamic hT.1 R hR hb hrb
  have hrLb : r ∈ T.stageField F b := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT.1 R hR hb hrb).1
  have hrL : r ∈ T.stageField F T.numBlocks := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT.1 R hR le_rfl hrJ).1
  have hθ := (hLam (.inr (.inr s))).1 ⟨r, hrL⟩ hrJ
  have hspec := (basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts hT R0 (.inr (.inr s))).2 ⟨r, hrL⟩
  have hθ' : F.valuePow (rhoShiftSum R0 R) * basisDerivationExtension R0 (.inr (.inr s)) r ∈ R.stageRing T.numBlocks := by
    have e : ((((sL • R0.basisDerivation (.inr (.inr s))) ⟨r, hrL⟩ : T.stageField F T.numBlocks)) : Ω) =
        F.valuePow (rhoShiftSum R0 R) * basisDerivationExtension R0 (.inr (.inr s)) r := by
      rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hsL, hspec]; rfl
    rw [← e]; exact hθ
  have hbL : basisDerivationExtension R0 (.inr (.inr s)) r ∈ T.stageField F b := by
    rw [hspec]
    exact ((hD.basisDerivation_preserves_level T hT.1 R0 hR0 b hb (.inr (.inr s)) ⟨r, hrL⟩).1
      (show BasisIndexAtLevel F T b (.inr (.inr s)) from hs)).1 hrLb
  obtain ⟨-, -, hσ⟩ := rhoShiftSum_nonneg_le_eta_mem_Lat hC hT R0 R hR0 hR hu0 hlat hkap
  have hσG : rhoShiftSum R0 R ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' R hR hσ
  have hw : F.valuePow (rhoShiftSum R0 R) * basisDerivationExtension R0 (.inr (.inr s)) r ∈ R.stageRing b :=
    mem_chart_R_of_mem_R_top_of_mem_L hC.eval_dynamic hT.1 R hR hb hθ' (mul_mem (frame_xpow_mem_L hO.tower_basic_facts hT.1 hσG b) hbL)
  have hN'G : N' ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' R hR hN'
  have hk : basisDerivationExtension R0 (.inr (.inr s)) (F.valuePow N') = 0 :=
    basisDerivationExtension_coord_eq_zero_of_mem_L hStd hC hO hT R0 hR0 s (Nat.zero_le _) (Nat.zero_le _) _
      (frame_xpow_mem_L hO.tower_basic_facts hT.1 hN'G 0)
  refine ⟨F.valuePow (rhoShiftSum R0 R) * basisDerivationExtension R0 (.inr (.inr s)) r, hw, ?_⟩
  rw [dualCoordDerivation_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hk, mul_zero, add_zero]
  have hρ0 : R0.radius s ∈ R.lattice := hlat (hR0.radius_mem_lattice s)
  have hadd := frame_xpow_add_of_mem_Lat hF R hR
  have e3 : F.valuePow (N' - R0.radius s - rhoShiftSum R0 R) * F.valuePow (rhoShiftSum R0 R) = F.valuePow (-R0.radius s) * F.valuePow N' := by
    rw [← hadd _ (sub_mem (sub_mem hN' hρ0) hσ) _ hσ, ← hadd _ (neg_mem hρ0) _ hN']; congr 1; ring
  rw [← mul_assoc (F.valuePow (N' - R0.radius s - rhoShiftSum R0 R)), e3, mul_assoc]

end Claim

end

end Foliation.Curves.Local.ThickTowers

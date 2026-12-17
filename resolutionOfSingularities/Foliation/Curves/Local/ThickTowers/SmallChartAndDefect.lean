import Foliation.Curves.Local.ThickTowers.AdaptedTowerToCyclicBlocks
import Foliation.Curves.Local.ThickTowers.SplittingStability
import Foliation.Curves.Local.ThickTowers.DensityAndGapBounds
import Foliation.Curves.Local.Derivations.FrameTowerBasics

open Foliation.Curves.Local.Derivations

universe u
namespace Foliation.Curves.Local.ThickTowers
noncomputable section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem nu_le_br_at_zero (L : IntermediateField k Ω) (h : Ω) : addVal h ≤ breadth L h := by
  have := le_iSup (fun a : L => addVal (h - (a : Ω))) 0
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  exact this

theorem br_ne_bot_at_zero (L : IntermediateField k Ω) (h : Ω) : breadth L h ≠ ⊥ := by
  intro hb
  have := nu_le_br_at_zero L h
  rw [hb, le_bot_iff] at this
  exact nu_ne_bot' _ this

def nextOfFamily (F : MonomialFrame K) (T : BlockTower Ω) (c : T.Index → Ω) (φ' : ℝ) (z : T.Index → Ω) (p : T.Index) : Ω := by
  classical exact
  if h : p.2.val + 1 < T.blockLen p.1 then z ⟨p.1, ⟨p.2.val + 1, h⟩⟩
  else ∑ s : Fin (T.blockLen p.1), c ⟨p.1, s⟩ * F.valuePow (((T.blockLen p.1 : ℝ) - (s.val : ℝ)) * φ') * z ⟨p.1, s⟩

theorem nextTowerElem_eq_nextOfFamily (T : BlockTower Ω) (c : T.Index → Ω) (φ' : ℝ) (p : T.Index) :
    nextTowerElem F T c φ' p = nextOfFamily F T c φ' T.elemAt p := by
  unfold nextTowerElem nextOfFamily; rfl

theorem nextOfFamily_sub (T : BlockTower Ω) (c : T.Index → Ω) (φ' : ℝ) (z z' : T.Index → Ω) (p : T.Index) :
    nextOfFamily F T c φ' z p - nextOfFamily F T c φ' z' p = nextOfFamily F T c φ' (z - z') p := by
  unfold nextOfFamily
  split_ifs
  · rfl
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp only [Pi.sub_apply]; ring

theorem nextOfFamily_mem (hF : F.IsMonomialFrame) (T : BlockTower Ω) (c : T.Index → Ω) (φ' : ℝ) (z : T.Index → Ω)
    (p : T.Index) (M : IntermediateField k Ω) (hM : frameFieldAlgClosure F ≤ M) (hz : ∀ s, z ⟨p.1, s⟩ ∈ M)
    (hc : ∀ s : Fin (T.blockLen p.1), c ⟨p.1, s⟩ ∈ residueCoordAlgClosure F ∧
      (c ⟨p.1, s⟩ ≠ 0 → ((T.blockLen p.1 : ℝ) - (s.val : ℝ)) * φ' ∈ divisibleValueGroup K)) :
    nextOfFamily F T c φ' z p ∈ M := by
  unfold nextOfFamily
  split_ifs
  · exact hz _
  · refine sum_mem fun s _ => ?_
    by_cases h0 : c ⟨p.1, s⟩ = 0
    · rw [h0, zero_mul, zero_mul]; exact zero_mem _
    · refine mul_mem (mul_mem (hM (residueCoordAlgClosure_le_frameFieldAlgClosure (hc s).1)) (hM (xpow_mem_frameFieldAlgClosure hF ((hc s).2 h0)))) (hz s)

theorem boundedDifferential_map_sub' (L : IntermediateField k Ω) (x y : Ω) : boundedDifferential L (x - y) = boundedDifferential L x - boundedDifferential L y := by
  ext θ; simp [boundedDifferential]

theorem coe_sub_le_of_coe_le_add_coe {β η : ℝ} {Y : EReal} (h : (β : EReal) ≤ Y + (η : EReal)) :
    ((β - η : ℝ) : EReal) ≤ Y := by
  induction Y using EReal.rec with
  | bot => simp at h
  | top => exact le_top
  | coe y => rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h; exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem divisibleValueGroup_ne_bot_of_isStandardSetup (h : IsStandardSetup K) : divisibleValueGroup K ≠ ⊥ := by
  obtain ⟨a, ha, ha0, ha1⟩ := h.2.2.exists_norm_ne_one
  intro hb
  have hm : addValReal a ∈ divisibleValueGroup K := Submodule.subset_span ⟨a, ⟨ha, ha0⟩, rfl⟩
  rw [hb, Submodule.mem_bot] at hm
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  unfold addValReal at hm
  have : Real.log ‖a‖ = 0 := by linarith
  rcases Real.log_eq_zero.mp this with h0 | h1 | hm1
  · linarith
  · exact ha1 h1
  · linarith

theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem exists_blockData_gap_pos_lt (hΓ : divisibleValueGroup K ≠ ⊥) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω)
    (hfin : ∀ t, breadth L (y t) ≠ ⊤) {g : ℝ} (hg : 0 < g) :
    ∃ d : BlockData Ω q, IsBlockData K L y d ∧ ∀ t, d.gap L y t < (g : EReal) ∧ 0 < d.gap L y t := by
  have key : ∀ t, ∃ a : Ω, ∃ ρ : ℝ, a ∈ L ∧ ρ ∈ divisibleValueGroup K ∧ ((ρ : ℝ) : EReal) < addVal (y t - a) ∧
      breadth L (y t) - (ρ : EReal) < (g : EReal) ∧ 0 < breadth L (y t) - (ρ : EReal) := by
    intro t
    set β := (breadth L (y t)).toReal with hβ
    have hb : breadth L (y t) = (β : EReal) := (EReal.coe_toReal (hfin t) (br_ne_bot_at_zero L (y t))).symm
    have hlt : ((β - g : ℝ) : EReal) < breadth L (y t) := by
      rw [hb, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨a, ha⟩ := lt_iSup_iff.mp hlt
    have hle : addVal (y t - (a : Ω)) ≤ breadth L (y t) := le_iSup (fun a : L => addVal (y t - (a : Ω))) a
    have hne : addVal (y t - (a : Ω)) ≠ ⊤ := fun h => hfin t (top_le_iff.mp (h ▸ hle))
    set v := (addVal (y t - (a : Ω))).toReal with hv
    have hv' : addVal (y t - (a : Ω)) = (v : EReal) := (EReal.coe_toReal hne (nu_ne_bot' _)).symm
    rw [hv', EReal.coe_lt_coe_iff] at ha
    rw [hv', hb, EReal.coe_le_coe_iff] at hle
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_mem_between_of_ne_bot (divisibleValueGroup K) hΓ ha
    refine ⟨a, ρ, a.2, hρ, by rw [hv', EReal.coe_lt_coe_iff]; exact h2, ?_, ?_⟩
    · rw [hb, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
    · rw [hb, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  choose a ρ ha hρ hlt hgap hpos using key
  exact ⟨⟨a, ρ⟩, fun t => ⟨ha t, hρ t, hlt t⟩, fun t => ⟨hgap t, hpos t⟩⟩

theorem exists_chart_eta_lt (hStd : IsStandardFramedSetup K F) (hOC : ExistsChartWithRequirements K F) (T : BlockTower Ω) (hT : T.IsBlockTower F)
    (hTh : T.IsThick F) {B : ℝ} (hB : 0 < B) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ ∃ η₀ : ℝ, c.totalGap = (η₀ : EReal) ∧ 0 ≤ η₀ ∧ η₀ < B ∧
      ∀ p : T.Index, T.breadthAt F p - (η₀ : EReal) ≤ ((c.radius p : ℝ) : EReal) ∧
        ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) := by
  classical
  have hΓ := divisibleValueGroup_ne_bot_of_isStandardSetup hStd.1
  set N : ℕ := Fintype.card T.Index with hN
  set g : ℝ := B / (N + 1) with hgdef
  have hg : 0 < g := div_pos hB (by positivity)
  let Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)) := fun b _ =>
    {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧ ∀ t, db.gap (T.stageField F b) (T.generator b) t < (g : EReal)}
  have hfin : ∀ (b : Fin T.numBlocks) (t : Fin (T.blockLen b)), breadth (T.stageField F b) (T.generator b t) ≠ ⊤ := fun b t => hTh ⟨b, t⟩
  obtain ⟨c, hc, hadm, -⟩ := hOC T hT (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) Adm
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ => by simp) (fun _ _ e he => by simp at he) (fun _ _ e he => by simp at he)
    (fun _ _ => by simp) (fun _ _ _ _ => rfl) (fun b d db hdb => hdb.1)
    (fun b d g0 rho0 hg0 => by
      obtain ⟨db, hdb, hgap⟩ := exists_blockData_gap_pos_lt hΓ (T.stageField F b) (T.generator b) (hfin b) (lt_min hg hg0)
      refine ⟨db, ⟨hdb, fun t => lt_of_lt_of_le (hgap t).1 (EReal.coe_le_coe_iff.mpr (min_le_left _ _))⟩,
        fun t => ⟨fun _ => lt_of_lt_of_le (hgap t).1 (EReal.coe_le_coe_iff.mpr (min_le_right _ _)),
          fun h => absurd h (hfin b t)⟩⟩)

  have hgap_p : ∀ p : T.Index, T.breadthAt F p - ((c.radius p : ℝ) : EReal) < (g : EReal) ∧
      0 < T.breadthAt F p - ((c.radius p : ℝ) : EReal) := by
    intro p
    have h1 := (hadm p.1).2 p.2
    refine ⟨h1, ?_⟩
    have h2 := ((hadm p.1).1 p.2).2.2
    have hle : addVal (T.elemAt p - c.center p) ≤ T.breadthAt F p :=
      le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) ⟨c.center p, ((hadm p.1).1 p.2).1⟩
    have h3 : ((c.radius p : ℝ) : EReal) < T.breadthAt F p := lt_of_lt_of_le h2 hle
    exact EReal.sub_pos.mpr h3
  have hreal : ∀ p : T.Index, ∃ gp : ℝ, T.breadthAt F p - ((c.radius p : ℝ) : EReal) = (gp : EReal) ∧
      gp < g ∧ 0 < gp := by
    intro p
    have hb : T.breadthAt F p = ((T.breadthAt F p).toReal : EReal) := (EReal.coe_toReal (hTh p) (br_ne_bot_at_zero _ _)).symm
    refine ⟨(T.breadthAt F p).toReal - c.radius p, by rw [EReal.coe_sub, ← hb], ?_, ?_⟩
    · have := (hgap_p p).1; rw [hb, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at this; exact this
    · have := (hgap_p p).2; rw [hb, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at this
      exact this
  choose gp hgp hgpg hgp0 using hreal
  refine ⟨c, hc, ∑ p, gp p, ?_, ?_, ?_, ?_⟩
  · rw [TowerChart.totalGap, ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun p _ => hgp p
  · exact Finset.sum_nonneg fun p _ => (hgp0 p).le
  · calc ∑ p, gp p ≤ ∑ _p : T.Index, g := Finset.sum_le_sum fun p _ => (hgpg p).le
      _ = N * g := by simp [hN]
      _ < B := by
        rw [hgdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  · intro p
    refine ⟨?_, ((hadm p.1).1 p.2).2.2⟩
    have hle : gp p ≤ ∑ p, gp p :=
      Finset.single_le_sum (f := gp) (fun q _ => (hgp0 q).le) (Finset.mem_univ p)
    have hb : T.breadthAt F p = ((c.radius p : ℝ) : EReal) + (gp p : EReal) := by
      rw [← hgp p, add_comm, EReal.sub_add_cancel]
    rw [hb, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

variable {D : Derivation k Ω Ω}

def chartRemainder {T : BlockTower Ω} (R0 : TowerChart F T) : T.Index → Ω := fun p => T.elemAt p - R0.center p

def derivNextDefect (A : AdaptedTowerData F D) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (p : A.tower.Index) : Ω :=
  E (chartRemainder R0 p) - nextOfFamily F A.tower A.blockConst A.φ' (chartRemainder R0) p

theorem derivNextDefect_mem_and_le_nu_partial (hStd : IsStandardFramedSetup K F) (hO : DifferentialFormFacts K F) (A : AdaptedTowerData F D)
    (R0 : TowerChart F A.tower) (hR0 : R0.IsTowerChart) {η₀ μ ε : ℝ}
    (hη : R0.totalGap = (η₀ : EReal)) (hηε : η₀ < ε)
    (hgap : ∀ p, A.tower.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal))
    (E : Derivation k Ω Ω) (hE : E ∈ Derivations.boundedDerivations k Ω) (hEL : ∀ a ∈ A.tieField, E a ∈ A.tieField)
    (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (hH : A.TowerIndexedLieEstimate E (fun _ => μ) (fun _ => ε)) :
    ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∃ hr : derivNextDefect A R0 E p ∈ A.topField,
      A.tower.breadthAt F p + ((A.φ' + μ : ℝ) : EReal) ≤
        differentialVal (A.tower.stageField F p.1) (boundedDifferential (A.tower.stageField F p.1) (derivNextDefect A R0 E p)) ∧
      ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
        A.tower.breadthAt F p + ((A.φ' + μ - η₀ : ℝ) : EReal) ≤
          addVal ((R0.basisDerivation (.inr (.inr p')) ⟨derivNextDefect A R0 E p, hr⟩ : A.topField) : Ω) := by
  intro p hip
  have hB := towerFieldsBasicFacts K F hStd
  have hF : F.IsMonomialFrame := hStd.2
  have hTT : A.tower.IsBlockTower F := A.isMaxThick.1
  set M := A.tower.stageField F p.1 with hMdef
  have hiM : A.tieField ≤ M := A.tower.L_mono F hip
  have hL0M : frameFieldAlgClosure F ≤ M := A.tower.L_mono F (Nat.zero_le _)
  have haM : ∀ q : A.tower.Index, R0.center q ∈ A.tower.stageField F q.1 := fun q => (hB.2.2.2.2 A.tower hTT R0 hR0 q).1
  have hy0top : ∀ q : A.tower.Index, chartRemainder R0 q ∈ A.topField := fun q =>
    sub_mem (A.tower.L_mono F (Nat.succ_le_of_lt q.1.isLt) (A.tower.y_mem_L_succ F q.1 q.2))
      (A.tower.L_mono F q.1.isLt.le (haM q))
  have hB3 : ∀ s : Fin (A.tower.blockLen p.1), A.blockConst ⟨p.1, s⟩ ∈ residueCoordAlgClosure F ∧
      (A.blockConst ⟨p.1, s⟩ ≠ 0 → ((A.tower.blockLen p.1 : ℝ) - (s.val : ℝ)) * A.φ' ∈ divisibleValueGroup K) :=
    fun s => A.blockConst_spec ⟨p.1, s⟩ hip
  have hr : derivNextDefect A R0 E p ∈ A.topField :=
    sub_mem (hEtop _ (hy0top p)) (nextOfFamily_mem hF A.tower A.blockConst A.φ' (chartRemainder R0) p A.topField
      (A.tower.L_mono F (Nat.zero_le _)) (fun s => hy0top _) hB3)
  refine ⟨hr, ?_⟩

  have hmem : IsThickTowerMember F A.tieField := ⟨A.tower, hTT, A.isMaxThick.2.1, A.tieLength, A.tieLength_le, rfl⟩
  have h1 : boundedDifferential A.tieField (chartRemainder R0 p) - boundedDifferential A.tieField (A.tower.elemAt p) ∈ spanDifferentials A.tieField M := by
    have e : boundedDifferential A.tieField (chartRemainder R0 p) - boundedDifferential A.tieField (A.tower.elemAt p) = -(boundedDifferential A.tieField (R0.center p)) := by
      rw [chartRemainder, boundedDifferential_map_sub']; abel
    rw [e]
    exact neg_mem (Submodule.subset_span ⟨R0.center p, haM p, rfl⟩)
  have hbfin : A.tower.breadthAt F p = (((A.tower.breadthAt F p).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (A.isMaxThick.2.1 p) (br_ne_bot_at_zero _ _)).symm
  set β := (A.tower.breadthAt F p).toReal with hβ
  have h2 : A.tower.breadthAt F p - ((ε : ℝ) : EReal) < differentialVal A.tieField (boundedDifferential A.tieField (chartRemainder R0 p)) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth _ hmem]
    have hρ : ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p) := (hR0.isBlockData p.1 p.2).2.2
    calc A.tower.breadthAt F p - ((ε : ℝ) : EReal) = ((β - ε : ℝ) : EReal) := by rw [hbfin, EReal.coe_sub]
      _ < ((β - η₀ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = A.tower.breadthAt F p - (η₀ : EReal) := by rw [hbfin, EReal.coe_sub]
      _ ≤ ((R0.radius p : ℝ) : EReal) := hgap p
      _ < addVal (chartRemainder R0 p) := hρ
      _ ≤ breadth A.tieField (chartRemainder R0 p) := nu_le_br_at_zero _ _

  have h3 := hH p hip (boundedDifferential A.tieField (chartRemainder R0 p)) h1 h2

  have e1 : lieDerivative A.tieField E (boundedDifferential A.tieField (chartRemainder R0 p)) = boundedDifferential A.tieField (E (chartRemainder R0 p)) := lieDerivative_boundedDifferential hE hEL _
  have e2 : restrictForm A.tieField M (boundedDifferential A.tieField (E (chartRemainder R0 p))) = boundedDifferential M (E (chartRemainder R0 p)) := restrictForm_boundedDifferential hiM _
  have e3 : boundedDifferential M (nextTowerElem F A.tower A.blockConst A.φ' p) = boundedDifferential M (nextOfFamily F A.tower A.blockConst A.φ' (chartRemainder R0) p) := by
    have hdiff : nextTowerElem F A.tower A.blockConst A.φ' p - nextOfFamily F A.tower A.blockConst A.φ' (chartRemainder R0) p ∈ M := by
      rw [nextTowerElem_eq_nextOfFamily, nextOfFamily_sub]
      have : A.tower.elemAt - chartRemainder R0 = R0.center := by funext q; simp [chartRemainder]
      rw [this]
      exact nextOfFamily_mem hF _ _ _ _ p M hL0M (fun s => haM ⟨p.1, s⟩) hB3
    have := boundedDifferential_eq_zero_of_mem (L := M) hdiff
    rw [boundedDifferential_map_sub', sub_eq_zero] at this
    exact this
  have hiii : A.tower.breadthAt F p + ((A.φ' + μ : ℝ) : EReal) ≤ differentialVal M (boundedDifferential M (derivNextDefect A R0 E p)) := by
    rw [e1, e2, e3, ← boundedDifferential_map_sub'] at h3
    exact h3
  refine ⟨hiii, ?_⟩

  intro p' hp'
  obtain ⟨θ, hθ, -, -, -, hv⟩ := hO.thickTowerDerivation_dualBasis A.tower A.isMaxThick R0 hR0 p.1 p.1.isLt.le
  have hv2 := (hv (boundedDifferential M (derivNextDefect A R0 E p))).2
  rw [hη] at hv2
  have hinf : (⨅ q, addVal ((boundedDifferential M (derivNextDefect A R0 E p)) (θ q))) ≤
      addVal ((R0.basisDerivation (.inr (.inr p')) ⟨derivNextDefect A R0 E p, hr⟩ : A.topField) : Ω) := by
    refine (iInf_le _ ⟨p', hp'⟩).trans (le_of_eq ?_)
    show addVal ((θ ⟨p', hp'⟩ : Derivation k Ω Ω) (derivNextDefect A R0 E p)) = _
    have := hθ ⟨p', hp'⟩ ⟨derivNextDefect A R0 E p, hr⟩
    rw [← this]
  have hfin := hiii.trans (hv2.trans (add_le_add hinf le_rfl))
  rw [hbfin, ← EReal.coe_add] at hfin
  have := coe_sub_le_of_coe_le_add_coe hfin
  rw [hbfin, ← EReal.coe_add]
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

def adaptedMinMu (A : AdaptedTowerData F D) : ℝ :=
  minMu (fun b : Fin (A.tower.numBlocks - A.tieLength) => A.μ ⟨A.tieLength + b.val, by have := b.isLt; omega⟩) (A.τ / 2) A.τ

def adaptedMinEps (A : AdaptedTowerData F D) : ℝ :=
  minEps (fun b : Fin (A.tower.numBlocks - A.tieLength) => A.ε ⟨A.tieLength + b.val, by have := b.isLt; omega⟩) (A.τ / 2)

theorem adaptedMinMu_adaptedMinEps_bounds (A : AdaptedTowerData F D) :
    0 < adaptedMinMu A ∧ 0 < adaptedMinEps A ∧ adaptedMinMu A ≤ A.τ / 4 ∧
      (∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → adaptedMinMu A ≤ min (A.μ b) (A.τ / 2 / 2)) ∧
      (∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → adaptedMinEps A ≤ min (A.ε b) (A.τ / 2 / 2)) := by
  obtain ⟨h1, h2, h3, -, -, h6, h7⟩ := minMu_minEps_bounds
    (fun b : Fin (A.tower.numBlocks - A.tieLength) => A.μ ⟨A.tieLength + b.val, by have := b.isLt; omega⟩)
    (fun b : Fin (A.tower.numBlocks - A.tieLength) => A.ε ⟨A.tieLength + b.val, by have := b.isLt; omega⟩) A.τ (A.τ / 2) A.hτ rfl
    (fun b => A.μ_pos _ (by simp)) (fun b => A.ε_pos _ (by simp))
  refine ⟨h1, h2, h3, fun b hb => ?_, fun b hb => ?_⟩
  · have := h6 ⟨b.val - A.tieLength, by have := b.isLt; omega⟩
    have e : (⟨A.tieLength + (b.val - A.tieLength), by have := b.isLt; omega⟩ : Fin A.tower.numBlocks) = b := Fin.ext (by simp; omega)
    simp only [e] at this
    exact this
  · have := h7 ⟨b.val - A.tieLength, by have := b.isLt; omega⟩
    have e : (⟨A.tieLength + (b.val - A.tieLength), by have := b.isLt; omega⟩ : Fin A.tower.numBlocks) = b := Fin.ext (by simp; omega)
    simp only [e] at this
    exact this

theorem exists_chart_eta_lt_adaptedMin (hStd : IsStandardFramedSetup K F) (hOC : ExistsChartWithRequirements K F) (A : AdaptedTowerData F D) :
    ∃ R0 : TowerChart F A.tower, R0.IsTowerChart ∧ ∃ η₀ : ℝ, R0.totalGap = (η₀ : EReal) ∧ 0 ≤ η₀ ∧
      η₀ < min (adaptedMinEps A) (adaptedMinMu A / 10) ∧ η₀ < A.τ / 4 ∧ η₀ < adaptedMinEps A ∧
      ∀ p : A.tower.Index, A.tower.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal) ∧
        ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p) := by
  obtain ⟨hmu, heps, hmuτ, -, -⟩ := adaptedMinMu_adaptedMinEps_bounds A
  obtain ⟨R0, hR0, η₀, hη, h0, hlt, hgap⟩ := exists_chart_eta_lt hStd hOC A.tower A.isMaxThick.1
    A.isMaxThick.2.1 (min_eps_mu_div_ten_pos _ _ heps hmu)
  obtain ⟨-, h2, h3, -, -, -⟩ := eta_bounds_of_lt_min_eps_mu_div_ten A.τ (adaptedMinMu A) (adaptedMinEps A) η₀ hmuτ h0 hlt
  exact ⟨R0, hR0, η₀, hη, h0, hlt, h2, h3, hgap⟩

end
end Foliation.Curves.Local.ThickTowers

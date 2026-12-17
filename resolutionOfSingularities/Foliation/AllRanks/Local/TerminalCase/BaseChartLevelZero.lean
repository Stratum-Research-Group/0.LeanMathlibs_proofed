import Foliation.AllRanks.Local.TerminalCase.CharacterStableLatticeGraded
import Foliation.Curves.Local.ThickTowers.SplittingChartExistence
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_chart_eta_Kh_lat [CharZero Ω] {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (hL3 : BreadthNotAttainedAndApproximation K F)
    (hL8 : ExistsChartWithRequirements K F) (hT : T.IsMaximalThick F) (hTK : ∀ p, T.elemAt p ∈ K) {ε : ℝ} (hε : 0 < ε) {ρ : ℕ}
    (gam : Fin ρ → ℝ) (hgam : ∀ i, gam i ∈ divisibleValueGroup K) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ c.totalGap < (ε : EReal) ∧ (∀ p, c.center p ∈ henselizationField K) ∧ ∀ i, gam i ∈ c.lattice := by
  classical
  have hr : 0 < F.valueRank := hD1.2.2.1
  set N := Fintype.card T.Index
  set δ := ε / (N + 1) with hδdef
  have hδ : 0 < δ := by positivity
  let Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)) := fun b _ =>
    {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧ ∀ t, db.center t ∈ henselizationField K ∧ db.gap (T.stageField F b) (T.generator b) t < (δ : EReal)}
  have hfine : ∀ (b : Fin T.numBlocks) d (g0 rho0 : ℝ), 0 < g0 →
      ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0 := by
    intro b _ g0 rho0 hg0
    have hBF : IsBaseField F (T.stageField F b) :=
      ⟨Foliation.Curves.Local.ThickTowers.relAlgClosure_stageField T b, (hB.2.2.2.1 T hT.1 0 b (Nat.zero_le _)).1, (hB.2.2.2.1 T hT.1 0 b (Nat.zero_le _)).2⟩
    have hEK : IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ blockElemsBelow T b) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro v ((⟨l, rfl⟩ | ⟨j, rfl⟩) | ⟨p, -, rfl⟩)
      · exact hF.valueCoord_mem l
      · exact hF.residueCoord_mem j
      · exact hTK p
    have hLE := L_eq_relAlgClosure_adjoin_blockElemsBelow (F := F) T b (le_of_lt b.isLt)
    choose a ha haK ρ hρ h1 h2 h3 using fun t => exists_bDatum_centre_mem_kh hF hr hL3 hBF hEK hLE
      (subset_closure (hTK ⟨b, t⟩)) (min g0 δ) rho0 (lt_min hg0 hδ)
    refine ⟨⟨a, ρ⟩, ⟨fun t => ⟨ha t, hρ t, h1 t⟩, fun t => ⟨haK t, ?_⟩⟩, fun t => ⟨fun hne => ?_, h3 t⟩⟩
    · exact lt_of_lt_of_le (h2 t (hT.2.1 ⟨b, t⟩)) (EReal.coe_le_coe_iff.mpr (min_le_right _ _))
    · exact lt_of_lt_of_le (h2 t hne) (EReal.coe_le_coe_iff.mpr (min_le_left _ _))
  obtain ⟨c, hc, hadm, hreq⟩ := hL8 T hT.1 (fun _ _ => ∅) (fun _ _ => Finset.univ.image gam) (fun _ _ => ∅)
    (fun _ _ => ∅) Adm
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by intro j d z hz; simp at hz)
    (by intro j d e he; simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he; exact hgam i)
    (by intro j d e he; simp at he)
    (by intro j d z hz; simp at hz) (fun _ => fun _ _ _ => rfl) (fun _ _ _ hdb => hdb.1) hfine
  refine ⟨c, hc, ?_, fun p => ((hadm p.1).2 p.2).1,
    fun i => (hreq 0 (Nat.zero_le _)).2.1 (gam i) (by simp)⟩
  have hsum := Curves.Local.ThickTowers.ereal_sum_le_card_mul (Finset.univ : Finset T.Index)
    (fun p => T.breadthAt F p - ((c.radius p : ℝ) : EReal)) (δ := δ) (fun p _ => ((hadm p.1).2 p.2).2.le)
  unfold TowerChart.totalGap
  refine lt_of_le_of_lt hsum (EReal.coe_lt_coe_iff.mpr ?_)
  rw [Finset.card_univ, hδdef]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem baseChartLevelZero_of_towerRescaling (K : IntermediateField k Ω) (F : MonomialFrame K) (hR2 : RescaledTowerCharts K F) : BaseChartExists K F := by
  intro hS T ρ gam g hT hgam hg η hη
  have hnat := norm_natCast_eq_one_of_std hS
  have : CharZero Ω := charZero_of_inj_zero fun n hn => by
    by_contra h
    have := hnat n h
    rw [hn, norm_zero] at this
    exact zero_ne_one this
  have hF := hS.2
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, -, hL3, -, -, -, -, -, -, -, hL8, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hB, -⟩ := allStatements_of_std K F hS
  have hgΓ : ∀ p, g p ∈ divisibleValueGroup K := fun p =>
    (AddSubmonoid.closure_le (S := (divisibleValueGroup K).toAddSubmonoid)).mpr
      (by rintro _ ⟨i, rfl⟩; exact hgam i) (hg p).1
  obtain ⟨-, -, -, hMT, hfwd, hconv, -⟩ := hR2 hS T g hgΓ
  have hMTK : (rescaledTower F T g).IsMaximalThick F := hMT.mp hT
  have hTK : ∀ p, (rescaledTower F T g).elemAt p ∈ K := fun p => (hg p).2
  obtain ⟨⟨⟨kap, gm⟩, a', rho'⟩, hc', hηc', hKh, hlat⟩ :=
    exists_chart_eta_Kh_lat hF hD1 hB hL3 hL8 hMTK hTK hη gam hgam
  let c : TowerChart F T := ⟨⟨kap, gm⟩, fun p => F.valuePow (g p) * a' p, fun p => rho' p + g p⟩
  have hx00 : F.valuePow 0 = 1 := by
    have h1 := hF.valuePow_add 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h1
    have h2 := hF.valuePow_ne_zero 0 (zero_mem _)
    exact (mul_eq_left₀ h2).mp h1.symm
  have hx0 : ∀ p, F.valuePow (-(g p)) * F.valuePow (g p) = 1 := fun p => by
    rw [← hF.valuePow_add _ (neg_mem (hgΓ p)) _ (hgΓ p), neg_add_cancel, hx00]
  have hglat : ∀ p, g p ∈ c.lattice := fun p =>
    (AddSubmonoid.closure_le (S := (c.lattice).toAddSubmonoid)).mpr
      (by rintro _ ⟨i, rfl⟩; exact hlat i) (hg p).1
  have hcK : rescaledChart c g = (⟨⟨kap, gm⟩, a', rho'⟩ : TowerChart F (rescaledTower F T g)) := by
    show (⟨⟨kap, gm⟩, fun p => F.valuePow (-(g p)) * (F.valuePow (g p) * a' p), fun p => rho' p + g p - g p⟩ :
      TowerChart F (rescaledTower F T g)) = ⟨⟨kap, gm⟩, a', rho'⟩
    congr 1
    · funext p
      have h := hx0 p
      calc F.valuePow (-(g p)) * (F.valuePow (g p) * a' p) = (F.valuePow (-(g p)) * F.valuePow (g p)) * a' p :=
            (mul_assoc _ _ _).symm
        _ = a' p := by rw [h, one_mul]
    · funext p; ring
  have hcChart : c.IsTowerChart := hconv c (hcK ▸ hc') hglat
  obtain ⟨-, -, -, hηeq, -⟩ := hfwd c hcChart hglat
  refine ⟨c, hcChart, ?_, hlat, fun p => ?_⟩
  · rw [← hηeq, hcK]; exact hηc'
  · show F.valuePow (-(g p)) * (F.valuePow (g p) * a' p) ∈ henselizationField K
    rw [← mul_assoc, hx0, one_mul]; exact hKh p

end Foliation.AllRanks.Local.TerminalCase

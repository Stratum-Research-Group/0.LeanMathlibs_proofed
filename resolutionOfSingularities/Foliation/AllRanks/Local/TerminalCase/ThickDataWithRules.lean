import Foliation.AllRanks.Local.TerminalCase.TerminalChartInputs
import Foliation.AllRanks.Local.TerminalCase.IntegralityBeforeThickData
import Foliation.Curves.Local.BoundedCase.SnocCharts
import Foliation.AllRanks.Local.Splitting.AdjointBracketMatrix

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Curves.Local.BoundedCase Foliation.Statement GoodLocus Statement TerminalCase

section Gen

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem req_top_const {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω} (Q : RequirementRules (T.snoc z)) (hQ : Q.IsAdmissible F)
    (d d' : (T.snoc z).Index → Ω × ℝ) : Q.required (T.numBlocks + 1) d = Q.required (T.numBlocks + 1) d' :=
  (hQ.1 (T.numBlocks + 1)).1 d d' (fun p hp => absurd p.1.isLt (by simp only [BlockTower.snoc_J]; omega))

theorem exists_lift_rules_snoc (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock)
    (hLF2 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F)
    {C : ℝ} (hCG : C ∈ divisibleValueGroup K) (hC0 : 0 ≤ C) (hz : ∀ l, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock l))
    {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (hrho_pos : ∀ l, 0 < zd.radius l)
    (Q : RequirementRules S.towerSnocDense) (hQ : Q.IsAdmissible F) (htop : ∀ d, (↑(Q.required S.towerSnocDense.numBlocks d) : Set Ω) ⊆ S.denseHenselAlgebra zd) :
    ∃ Ql : RequirementRules S.tower, Ql.IsAdmissible F ∧ ∀ c0 : TowerChart F S.tower, c0.IsTowerChart → Ql.Meets c0 →
      (TowerChart.snocOfBlockData (z := S.denseBlock) c0 zd).IsTowerChart ∧ Q.Meets (TowerChart.snocOfBlockData (z := S.denseBlock) c0 zd) := by
  classical
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  let d0 : S.towerSnocDense.Index → Ω × ℝ := fun _ => (0, 0)
  set Top : Finset Ω := Q.required S.towerSnocDense.numBlocks d0 with hTop
  have htopc : ∀ d, Q.required S.towerSnocDense.numBlocks d = Top := fun d => req_top_const Q hQ d d0
  have hLF2' := hLF2 S.towerTopField (isBaseField_towerTopField_of_dFree S hS) S.denseBlock hL1.1 zd hzd
  have hSh : ∀ h ∈ Top, ∃ Sh : Finset Ω, (↑Sh : Set Ω) ⊆ normLeOneIn S.towerTopField ∧
      ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn S.towerTopField → IsDominatedHenselianSubring B → IsIntegrallyClosed B →
        (↑Sh : Set Ω) ⊆ B → h ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (zd.normalizedCoord F S.denseBlock)) :=
    fun h hh => hLF2'.2 h (htop d0 hh)
  choose Sh hSh1 hSh2 using hSh
  set SU : Finset Ω := Top.attach.biUnion (fun h => Sh h.1 h.2) with hSU
  set reqJ : Finset Ω := SU ∪ Finset.univ.image (fun l => F.valuePow C * zd.center l) with hreqJ
  set eR : Finset ℝ := Finset.univ.image zd.radius ∪ {C} with heR
  let Qx : RequirementRules S.tower := ⟨fun j _ => if j = S.tower.numBlocks then reqJ else ∅, fun _ _ => eR, fun _ _ => ∅, fun _ _ => ∅⟩
  have ha_norm : ∀ l, ‖zd.center l‖ ≤ Real.exp C := by
    intro l
    have h1 : ‖S.denseBlock l - zd.center l‖ < Real.exp (-zd.radius l) := (coe_lt_nu_iff' _ _).1 (hzd l).2.2
    have h2 : Real.exp (-zd.radius l) ≤ Real.exp C :=
      Real.exp_le_exp.2 (by linarith [hrho_pos l])
    have h3 : ‖S.denseBlock l‖ ≤ Real.exp C := by
      have := (coe_le_nu_iff' _ _).1 (hz l); rwa [neg_neg] at this
    have e : zd.center l = S.denseBlock l + -(S.denseBlock l - zd.center l) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h3 ?_)
    rw [norm_neg]; exact (h1.trans_le h2).le
  have hL0LJ : frameFieldAlgClosure F ≤ S.towerTopField := S.tower.L_mono F (Nat.zero_le _)
  have hreqJO : (↑reqJ : Set Ω) ⊆ normLeOneIn S.towerTopField := by
    intro x hx
    simp only [hreqJ, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with hx | ⟨l, rfl⟩
    · rw [hSU, Finset.mem_biUnion] at hx
      obtain ⟨⟨h, hh⟩, -, hx⟩ := hx
      exact hSh1 h hh hx
    · refine ⟨mul_mem (hL0LJ (xpow_mem_frameFieldAlgClosure hF hCG)) (hzd l).1, ?_⟩
      rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hCG]
      calc Real.exp (-C) * ‖zd.center l‖ ≤ Real.exp (-C) * Real.exp C := by gcongr; exact ha_norm l
        _ = 1 := by rw [← Real.exp_add]; simp
  have hQx : Qx.IsAdmissible F := by
    refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro j d x hx
      simp only [Qx] at hx
      split_ifs at hx with hj
      · rw [hj]; exact hreqJO hx
      · simp at hx
    · intro j d e he
      simp only [Qx, heR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at he
      rcases he with ⟨l, rfl⟩ | rfl
      · exact (hzd l).2.1
      · exact hCG
    · intro j d e he; simp [Qx] at he
    · intro j d x hx; simp [Qx] at hx
  refine ⟨(Q.restrictTo zd).union Qx, RequirementRules.union_isAdmissible (Q.restrictTo_isAdmissible hQ zd) hQx, ?_⟩
  intro c0 hc0 hm
  have hmR : (Q.restrictTo zd).Meets c0 := RequirementRules.meets_union_left hm
  have hmX : Qx.Meets c0 := RequirementRules.meets_union_right hm
  have hJ : (↑reqJ : Set Ω) ⊆ c0.stageRing S.tower.numBlocks := by
    have := (hmX S.tower.numBlocks le_rfl).1
    simpa [Qx] using this
  have heRL : ∀ e ∈ eR, e ∈ c0.lattice := (hmX 0 (Nat.zero_le _)).2.1
  set c' : TowerChart F S.towerSnocDense := TowerChart.snocOfBlockData (z := S.denseBlock) c0 zd with hc'
  have hrestr : c'.restrict = c0 := TowerChart.restrict_snocOfBlockData c0 zd
  have hlast : c'.lastBlockData = zd := TowerChart.lastBlockData_snocOfBlockData c0 zd
  have hLat : c'.lattice = c0.lattice := rfl
  have hRJ : c'.restrict.stageRing S.tower.numBlocks = c0.stageRing S.tower.numBlocks := by rw [hrestr]
  have hCL : C ∈ c0.lattice := heRL C (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hchart : c'.IsTowerChart := by
    refine (TowerChart.isChart_snoc_iff c').2 ⟨by rw [hrestr]; exact hc0, by rw [hlast]; exact hzd,
      fun t => ?_, fun t => ?_⟩
    · rw [hlast, hLat]; exact heRL _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
    · rw [hlast, hrestr]
      exact chart_mem_Rx_of_xpow_mul_mem c0 hF hc0.isBaseChart hCL
        (hJ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
  refine ⟨hchart, ?_⟩
  have hB := (hL7 S.tower hT c0 hc0).2 S.tower.numBlocks le_rfl
  refine RequirementRules.meets_of_restrictTo Q c' (by rw [hlast, hrestr]; exact hmR) ?_
  intro h hh
  have hh' : h ∈ Top := by
    have := htopc c'.dataPairs
    simp only [BlockTower.snoc_J] at this
    rw [this] at hh; exact hh
  show h ∈ c'.stageRing S.towerSnocDense.numBlocks
  rw [TowerChart.R_snoc_J, hlast, hRJ]
  refine hSh2 h hh' (c0.stageRing S.tower.numBlocks) hB.1 hB.2.1 hB.2.2.2.2.2.2.1 (fun x hx => hJ ?_)
  simp only [hreqJ, Finset.coe_union, Set.mem_union]
  left
  rw [hSU, Finset.coe_biUnion]
  exact Set.mem_iUnion₂.2 ⟨⟨h, hh'⟩, Finset.mem_coe.2 (Finset.mem_attach _ _), hx⟩

end Gen

section Cast

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem cast_cast_symm {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T2) :
    (h ▸ (h.symm ▸ c : TowerChart F T1) : TowerChart F T2) = c := by subst h; rfl

theorem isChart_cast_symm_iff {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T2) :
    (h.symm ▸ c : TowerChart F T1).IsTowerChart ↔ c.IsTowerChart := by subst h; rfl

theorem meets_castChart_symm_iff {T1 T2 : BlockTower Ω} (h : T1 = T2) (Q : RequirementRules T1) (c : TowerChart F T2) :
    Q.Meets (h.symm ▸ c : TowerChart F T1) ↔ (h ▸ Q : RequirementRules T2).Meets c := by subst h; rfl

theorem isAdmissible_castRules_iff {T1 T2 : BlockTower Ω} (h : T1 = T2) (Q : RequirementRules T1) :
    (h ▸ Q : RequirementRules T2).IsAdmissible F ↔ Q.IsAdmissible F := by subst h; rfl

theorem exists_req_castRules {T1 T2 : BlockTower Ω} (h : T1 = T2) (Q : RequirementRules T1) (d : T2.Index → Ω × ℝ) :
    ∃ d' : T1.Index → Ω × ℝ, (h ▸ Q : RequirementRules T2).required T2.numBlocks d = Q.required T1.numBlocks d' := by subst h; exact ⟨d, rfl⟩

def castDerivation {L1 L2 : IntermediateField k Ω} (h : L1 = L2) (θ : Derivation k L1 L1) : Derivation k L2 L2 := h ▸ θ

theorem castDerivation_apply {L1 L2 : IntermediateField k Ω} (h : L1 = L2) (θ : Derivation k L1 L1) (a : L2) :
    ((castDerivation h θ a : L2) : Ω) = ((θ ⟨a, h ▸ a.2⟩ : L1) : Ω) := by subst h; rfl

theorem derivationOrderOn_cast {L1 L2 : IntermediateField k Ω} (h : L1 = L2) (f1 : L1 → Ω) (f2 : L2 → Ω)
    (hf : ∀ a : L2, f2 a = f1 ⟨a, h ▸ a.2⟩) : derivationOrderOn L2 f2 = derivationOrderOn L1 f1 := by
  subst h
  have : f2 = f1 := funext fun a => hf a
  rw [this]

end Cast

section Main

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem derivation_sum_smul_apply_coe {L : IntermediateField k Ω} {ι : Type*} (s : Finset ι) (c : ι → L)
    (θ : ι → Derivation k L L) (a : L) :
    (((∑ e ∈ s, c e • θ e) a : L) : Ω) = ∑ e ∈ s, (c e : Ω) * ((θ e a : L) : Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply,
      IntermediateField.coe_add, ih, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def sharpDerivation (S' : DenseBlockData F) (zd : BlockData Ω S'.trdeg) (C : ℝ) (L : IntermediateField k Ω)
    (h : S'.towerTopField = L) (hcf : ∀ e, S'.denseEval zd C (S'.coeff e) ∈ S'.towerTopField) : Derivation k L L :=
  castDerivation h (∑ e, (⟨S'.denseEval zd C (S'.coeff e), hcf e⟩ : S'.towerTopField) • S'.basisDerivation e)

theorem sharpDerivation_apply (S' : DenseBlockData F) (zd : BlockData Ω S'.trdeg) (C : ℝ) (L : IntermediateField k Ω)
    (h : S'.towerTopField = L) (hcf : ∀ e, S'.denseEval zd C (S'.coeff e) ∈ S'.towerTopField) (a : L) :
    ((sharpDerivation S' zd C L h hcf a : L) : Ω) = S'.sharpDerivationFn zd C a := by
  classical
  unfold sharpDerivation
  rw [castDerivation_apply, derivation_sum_smul_apply_coe]
  unfold DenseBlockData.sharpDerivationFn
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  have ha : (a : Ω) ∈ S'.towerTopField := by rw [h]; exact a.2
  unfold derivationToFun
  rw [dif_pos ha]

theorem exists_sharpDerivation (S' : DenseBlockData F) (zd : BlockData Ω S'.trdeg) (C : ℝ) (L : IntermediateField k Ω)
    (hLeq : S'.towerTopField = L) (hcf : ∀ (e : S'.FlatCoordIndex), S'.denseEval zd C (S'.coeff e) ∈ S'.towerTopField) :
    ∃ Dsh : Derivation k L L, ∀ (a : L), ((Dsh a : L) : Ω) = S'.sharpDerivationFn zd C a :=
  ⟨sharpDerivation S' zd C L hLeq hcf, fun a => sharpDerivation_apply S' zd C L hLeq hcf a⟩

end Main

section Thm

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

open TerminalCase

theorem existsThickDataWithRules_of_terminalDerivation (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) : ExistsThickDataWithRules (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS hTw hc2 M C zd hM hCB hCG hC0 hzC hrho hzd haKh hFF hm2 hm3 Q hQ hQtop
  classical
  have hfree0 : IsStandardDenseData TS.denseBlockDataNoDeriv := hTS.denseBlock_derivationFree
  have hstd : IsStandardFramedSetup S.residueField S.frame := hfree0.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hL4p, -, hLF2, -, hL7, -, -, -, hOC, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hstd
  have hfreej : ∀ j, IsStandardDenseData (TS.denseBlockData j) := fun j => ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem,
    hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep, hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  have hL1 : TS.denseBlockDataNoDeriv.IsInfiniteBreadthBlock := Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame TS.denseBlockDataNoDeriv hfree0 hc2
  have hL1j : ∀ j, (TS.denseBlockData j).IsInfiniteBreadthBlock := fun j => Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth S.residueField S.frame (TS.denseBlockData j) (hfreej j) hc2
  obtain ⟨-, hgcl, hτ0, -, -, hmain⟩ := hTS.terminalTower_spec.2
  have hgG : ∀ p, TS.towerShift p ∈ divisibleValueGroup S.residueField := fun p => by
    have hcl : AddSubmonoid.closure (Set.range TS.frame.frameExponent) ≤ (divisibleValueGroup S.residueField).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨l, rfl⟩; exact hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup l)
    exact hcl (hgcl p).1
  set lam := TS.adaptedExponent₁ with hlamdef
  have hle : ∀ l, lam l ≤ exponentMax lam := fun l => le_ciSup (Set.finite_range _).bddAbove l
  have hrho_pos : ∀ l, 0 < zd.radius l := fun l => by rw [hrho l]; linarith [hle l]

  set T2 : BlockTower Ω := (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock with hT2
  let Q2 : RequirementRules T2 := hTw ▸ Q
  have hQ2 : Q2.IsAdmissible S.frame := (isAdmissible_castRules_iff hTw Q).2 hQ
  have hQ2top : ∀ d, (↑(Q2.required T2.numBlocks d) : Set Ω) ⊆ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd := by
    intro d
    obtain ⟨d', hd'⟩ := exists_req_castRules hTw Q d
    rw [hd']; exact hQtop d'
  obtain ⟨Ql, hQl, hlift⟩ := exists_lift_rules_snoc TS.denseBlockDataNoDeriv hfree0 hL1 hLF2 hL7 hCG hC0 hzC hzd hrho_pos Q2 hQ2 hQ2top
  have hQy := rescaledRules_isAdmissible hstd TS.tower TS.towerShift hgG Ql hQl

  have hLeq : ∀ j, (TS.denseBlockData j).towerTopField = TS.tower.stageField S.frame TS.tower.numBlocks := fun j =>
    rescaledTower_L hstd TS.tower TS.towerShift hgG TS.tower.numBlocks
  have hcf : ∀ j (e : (TS.denseBlockData j).FlatCoordIndex), (TS.denseBlockData j).denseEval zd C ((TS.denseBlockData j).coeff e) ∈ (TS.denseBlockData j).towerTopField := by
    intro j e
    have hev := (hL4p (TS.denseBlockData j).towerTopField (isBaseField_towerTopField_of_dFree (TS.denseBlockData j) (hfreej j)) S.denseBlock (hL1j j).1 zd hzd).2.2.2.2.1.1
    have hfe : (TS.denseBlockData j).coeff e ∈ (TS.denseBlockData j).coeffDerivativeSet :=
      Set.mem_union_left _ (Set.mem_union_left _ ⟨Sum.inl e, rfl⟩)
    have h1 := (hev _ (hFF j _ hfe)).1
    exact mul_mem (xpow_mem_tower_L hstd (TS.denseBlockData j).tower (neg_mem hCG) _) h1
  have hDshE : ∀ j, ∃ D : Derivation k (TS.tower.stageField S.frame TS.tower.numBlocks) (TS.tower.stageField S.frame TS.tower.numBlocks),
      ∀ (a : TS.tower.stageField S.frame TS.tower.numBlocks), ((D a : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) = (TS.denseBlockData j).sharpDerivationFn zd C a :=
    fun j => exists_sharpDerivation (TS.denseBlockData j) zd C _ (hLeq j) (hcf j)
  choose Dsh hDsh using hDshE

  have hphi : ∀ i, ((TS.τ₀ + 1 : ℝ) : EReal) ≤ derivationOrderOn (TS.tower.stageField S.frame TS.tower.numBlocks)
      (fun h => S.frame.valuePow (TS.frame.frameExponent i) * TS.frame.frameAnchor i h - ((Dsh i h : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω)) := by
    intro i
    obtain ⟨hDj, hbdd⟩ := hDjT S Ξ TS hTS i
    have hdh := (scaledFrameAnchor_eq_and_B_eq_nablaMatrix TS hTS i hDj hbdd).1
    obtain ⟨c, hadm, -, -, -, -⟩ := exists_admissible_chart_of_dFree (TS.denseBlockData i) (hfreej i) hc2 (hL1j i) hOC hLF2 hL7 (hCB i) hzC hzd
      hrho_pos (hFF i) ∅ (by simp) ∅ (by simp) ∅ (by simp)
    have hL6 := (Foliation.AllRanks.Local.DenseDecomposition.sharpDerivationApproximation S.residueField S.frame (TS.denseBlockData i) (hfreej i) (hL1j i) C zd (hCB i)).2.1 ⟨C, c, Or.inr rfl, hadm⟩
    obtain ⟨⟨-, hση, -, -⟩, -, -⟩ := Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart S.residueField S.frame (TS.denseBlockData i) (hfreej i) (hL1j i) C C zd c (hCB i)
      (Or.inr rfl) hadm
    have hetaF : (TS.denseBlockData i).flatChart.totalGap < ((1 : ℝ) : EReal) := by
      show (rescaledChart TS.baseChart TS.towerShift).totalGap < _
      rw [rescaledChart_eta hstd TS.tower TS.baseChart TS.towerShift hgG]
      exact hTS.baseChart_spec.2.1.trans_le (EReal.coe_le_coe_iff.2 (min_le_right _ _))
    have hηbot : (TS.denseBlockData i).flatChart.totalGap ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hση
    have hηtop : (TS.denseBlockData i).flatChart.totalGap ≠ ⊤ := ne_top_of_lt hetaF
    set et := (TS.denseBlockData i).flatChart.totalGap.toReal with het
    have hηe : (TS.denseBlockData i).flatChart.totalGap = ((et : ℝ) : EReal) := (EReal.coe_toReal hηtop hηbot).symm
    have het1 : et < 1 := by have := hetaF; rw [hηe] at this; exact_mod_cast this
    obtain ⟨l, hl⟩ := (TS.denseBlockData i).exists_rhoMin_eq_rho hc2 zd
    have hrm : M - exponentMax lam ≤ (TS.denseBlockData i).minDenseExponent zd := by rw [hl, hrho l]; linarith [hle l]
    have heq : derivationOrderOn (TS.tower.stageField S.frame TS.tower.numBlocks)
        (fun h => S.frame.valuePow (TS.frame.frameExponent i) * TS.frame.frameAnchor i h - ((Dsh i h : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω)) =
        derivationOrderOn (TS.denseBlockData i).towerTopField (fun a => (TS.denseBlockData i).extendedDerivation a - (TS.denseBlockData i).sharpDerivationFn zd C a) := by
      refine derivationOrderOn_cast (hLeq i) _ _ fun a => ?_
      rw [hDsh i a, hdh]
      congr 1
      unfold TerminalFrame.scaledFrameAnchor TerminalFrame.frameAnchor TerminalFrame.scaledFrameMatrix
      rw [Splitting.hat_smul, Derivation.smul_apply, smul_eq_mul]
    rw [heq]
    refine le_trans ?_ hL6
    rw [hηe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

  obtain ⟨Ry, hRy, hQyM, hLat, hkap, hu, hgam, hD⟩ := hmain TS.baseChart hTS.baseChart_spec.1
    (hTS.baseChart_spec.2.1.trans_le (EReal.coe_le_coe_iff.2 (min_le_left _ _))) Dsh hphi _ hQy
  have hrhoG : ∀ p, Ry.radius p ∈ divisibleValueGroup S.residueField := fun p => ((hRy.isBlockData p.1) p.2).2.1
  have hgl : ∀ p, TS.towerShift p ∈ Ry.lattice := fun p => by
    have hcl : AddSubmonoid.closure (Set.range TS.frame.frameExponent) ≤ Ry.lattice.toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨l, rfl⟩; exact hgam l)
    exact hcl (hgcl p).1
  have hc0 : (rescaledChart Ry TS.towerShift).IsTowerChart := (rescaledChart_isChart hstd TS.tower Ry TS.towerShift hgG hgl).2 hRy
  have hQl0 : Ql.Meets (rescaledChart Ry TS.towerShift) := (rescaledRules_meets hstd TS.tower Ry TS.towerShift hgG hrhoG Ql).1 hQyM
  obtain ⟨hc1, hQ1⟩ := hlift (rescaledChart Ry TS.towerShift) hc0 hQl0
  refine ⟨hTw.symm ▸ (TowerChart.snocOfBlockData (z := S.denseBlock) (rescaledChart Ry TS.towerShift) zd : TowerChart S.frame T2), Ry, Dsh,
    (isChart_cast_symm_iff hTw _).2 hc1, (meets_castChart_symm_iff hTw Q _).2 hQ1, cast_cast_symm hTw _, ⟨hRy, hLat, hkap, hu, hgam, hD⟩, hDsh⟩

end Thm

end Foliation.AllRanks.Local.TerminalCase

import Foliation.Curves.Local.NormalModule.DenseBlockBase
import Foliation.Statement.CodimOneInputsLocalStep
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem isBaseField_towerTopField_of_dFree (S : DenseBlockData F) (hS : IsStandardDenseData S) : IsBaseField F S.towerTopField :=
  ⟨relAlgClosure_L_eq_self S.tower _, S.tower.L_mono F (Nat.zero_le _), S.tower.L_le_Ka hS.std.2 hS.maxThick.1 _⟩

theorem exists_admissible_chart_of_dFree (S : DenseBlockData F) (hS : IsStandardDenseData S) (hc2 : 0 < S.trdeg) (hL1 : S.IsInfiniteBreadthBlock)
    (hOC : ExistsChartSmallEtaWithRequirements K F) (hLF2 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F)
    {C : ℝ} (hC : S.IsCoeffBound C) (hz : ∀ l, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock l))
    {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (hrho_pos : ∀ l, 0 < zd.radius l)
    (hFF : ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ S.denseHenselAlgebra zd) (U0 : Finset Ω) (hU0 : (↑U0 : Set Ω) ⊆ S.denseHenselAlgebra zd)
    (eX : Finset ℝ) (heX : ∀ e ∈ eX, e ∈ divisibleValueGroup K)
    (epX : Finset ℝ) (hepX : ∀ e ∈ epX, e ∈ divisibleValueGroup K ∧ 0 < e) :
    ∃ c : TowerChart F S.towerSnocDense, S.IsAdmissibleChart C C zd c ∧ c.restrict.totalGap < ((1 : ℝ) : EReal) ∧
      (↑U0 : Set Ω) ⊆ c.stageRing S.towerSnocDense.numBlocks ∧ (∀ e ∈ eX, e ∈ c.lattice) ∧ (∀ e ∈ epX, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) := by
  classical
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hTh := hS.maxThick.2.1
  have hCa0 : 0 ≤ C := hC.2.1
  have hCaG : C ∈ divisibleValueGroup K := hC.1
  set U : Finset Ω := S.scaledCoeffDerivativeSet C ∪ U0 with hUdef
  have hUA : (↑U : Set Ω) ⊆ S.denseHenselAlgebra zd := by
    intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · unfold DenseBlockData.scaledCoeffDerivativeSet at hx
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      exact hFF h hh
    · exact hU0 hx
  have hLF2' := hLF2 S.towerTopField (isBaseField_towerTopField_of_dFree S hS) S.denseBlock hL1.1 zd hzd
  have hSh : ∀ h ∈ U, ∃ Sh : Finset Ω, (↑Sh : Set Ω) ⊆ normLeOneIn S.towerTopField ∧
      ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn S.towerTopField → IsDominatedHenselianSubring B → IsIntegrallyClosed B →
        (↑Sh : Set Ω) ⊆ B → h ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (zd.normalizedCoord F S.denseBlock)) :=
    fun h hh => hLF2'.2 h (hUA hh)
  choose Sh hSh1 hSh2 using hSh
  set SU : Finset Ω := U.attach.biUnion (fun h => Sh h.1 h.2) with hSU
  set reqJ : Finset Ω := SU ∪ Finset.univ.image (fun l => F.valuePow C * zd.center l) ∪
    Finset.univ.image S.flatChart.normalizedCoord with hreqJ
  obtain ⟨S0, hS0⟩ := hS.Rf_isChart.isBaseChart.residueField_fg
  set eR : Finset ℝ := Finset.univ.image S.flatChart.exponent ∪ Finset.univ.image zd.radius ∪ {S.minDenseExponent zd, C} ∪ eX
    with heR
  set epR : Finset ℝ := ((Finset.univ.image (fun q => zd.radius q - S.minDenseExponent zd)) ∪ {C}).filter
    (fun e => 0 < e) ∪ epX with hepR
  have hmemA : ∀ l, F.valuePow C * zd.center l ∈ reqJ := fun l => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have hmemU : ∀ p, S.flatChart.normalizedCoord p ∈ reqJ := fun p =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)
  have hgamE : ∀ i, S.flatChart.exponent i ∈ eR := fun i => Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))
  have hrhoE : ∀ l, zd.radius l ∈ eR := fun l => Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)))
  have hminE : S.minDenseExponent zd ∈ eR :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hXE : ∀ e ∈ eX, e ∈ eR := fun e he => Finset.mem_union_right _ he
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
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨p, rfl⟩
    · rw [hSU, Finset.mem_biUnion] at hx
      obtain ⟨⟨h, hh⟩, -, hx⟩ := hx
      exact hSh1 h hh hx
    · refine ⟨mul_mem (hL0LJ (xpow_mem_frameFieldAlgClosure hF hCaG)) (hzd l).1, ?_⟩
      rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hCaG]
      calc Real.exp (-C) * ‖zd.center l‖ ≤ Real.exp (-C) * Real.exp C := by gcongr; exact ha_norm l
        _ = 1 := by rw [← Real.exp_add]; simp
    · exact TowerChart.u_mem_normLeOneIn hF S.flatChart hS.Rf_isChart p
  have hrhoMinG : S.minDenseExponent zd ∈ divisibleValueGroup K := by
    obtain ⟨l, hl⟩ := S.exists_rhoMin_eq_rho hc2 zd; rw [hl]; exact (hzd l).2.1
  have heRG : ∀ e ∈ eR, e ∈ divisibleValueGroup K := by
    intro e he
    simp only [heR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ((⟨i, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl) | he
    · exact hS.Rf_isChart.isBaseChart.exponent_mem i
    · exact (hzd l).2.1
    · exact hrhoMinG
    · exact hCaG
    · exact heX e he
  have hepRG : ∀ e ∈ epR, e ∈ divisibleValueGroup K ∧ 0 < e := by
    intro e he
    rw [hepR, Finset.mem_union] at he
    rcases he with he | he
    · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton] at he
      obtain ⟨he | rfl, hpos⟩ := he
      · obtain ⟨q, rfl⟩ := he
        exact ⟨sub_mem (hzd q).2.1 hrhoMinG, hpos⟩
      · exact ⟨hCaG, hpos⟩
    · exact hepX e he
  have hS0k : (↑S0 : Set Ω) ⊆ residueCoordAlgClosure F := fun x hx =>
    hS.Rf_isChart.isBaseChart.residueField_le (hS0 ▸ IntermediateField.subset_adjoin k _ (Or.inr hx))
  obtain ⟨c, hc, heta, hcReq⟩ := hOC S.tower hT hTh 1 one_pos
    (fun j _ => if j = S.tower.numBlocks then reqJ else ∅) (fun _ _ => eR) (fun _ _ => epR) (fun _ _ => S0)
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun j d x hx => by
      split_ifs at hx with hj
      · rw [hj]; exact hreqJO hx
      · simp at hx)
    (fun _ _ e he => heRG e he) (fun _ _ e he => hepRG e he) (fun _ _ => hS0k)
  have hJ := hcReq S.tower.numBlocks le_rfl
  have h0' := hcReq 0 (Nat.zero_le _)
  simp only [if_true] at hJ
  have hreqR : (↑reqJ : Set Ω) ⊆ c.stageRing S.tower.numBlocks := hJ.1
  have heRL : ∀ e ∈ eR, e ∈ c.lattice := h0'.2.1
  have hepRm : ∀ e ∈ epR, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := h0'.2.2.1
  have hS0c : (↑S0 : Set Ω) ⊆ c.residueField := h0'.2.2.2
  set c' : TowerChart F S.towerSnocDense := TowerChart.snocOfBlockData (z := S.denseBlock) c zd with hc'
  have hrestr : c'.restrict = c := TowerChart.restrict_snocOfBlockData c zd
  have hlast : c'.lastBlockData = zd := TowerChart.lastBlockData_snocOfBlockData c zd
  have hR0 : c'.stageRing 0 = c.stageRing 0 := rfl
  have hLat : c'.lattice = c.lattice := rfl
  have hkap : c'.residueField = c.residueField := rfl
  have hRJ : c'.restrict.stageRing S.tower.numBlocks = c.stageRing S.tower.numBlocks := by rw [hrestr]
  have hB := (hL7 S.tower hT c hc).2 S.tower.numBlocks le_rfl
  have htop : ∀ h ∈ U, h ∈ c'.stageRing S.towerSnocDense.numBlocks := by
    intro h hh
    rw [TowerChart.R_snoc_J, hlast, hRJ]
    refine hSh2 h hh (c.stageRing S.tower.numBlocks) hB.1 hB.2.1 hB.2.2.2.2.2.2.1 (fun x hx => hreqR ?_)
    simp only [hreqJ, Finset.coe_union, Set.mem_union]
    left; left
    rw [hSU, Finset.coe_biUnion]
    exact Set.mem_iUnion₂.2 ⟨⟨h, hh⟩, Finset.mem_coe.2 (Finset.mem_attach _ _), hx⟩
  have hxpow_R0 : ∀ e : ℝ, e ∈ divisibleValueGroup K → 0 ≤ e → (0 < e → e ∈ epR) → F.valuePow e ∈ c.stageRing 0 := by
    intro e heG he0 hin
    rcases he0.lt_or_eq with hpos | heq
    · exact (hepRm e (hin hpos)).1
    · rw [← heq, xpow_zero hF]; exact one_mem _
  have hepIn : ∀ e ∈ ((Finset.univ.image (fun q => zd.radius q - S.minDenseExponent zd)) ∪ {C}).filter
      (fun e => 0 < e), e ∈ epR := fun e he => Finset.mem_union_left _ he
  refine ⟨c', ⟨?_, hlast, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hrestr]; exact heta, fun x hx => htop x
    (Finset.mem_union_right _ hx), fun e he => by rw [hLat]; exact heRL e (hXE e he),
    fun e he => by rw [hR0]; exact hepRm e (Finset.mem_union_right _ he)⟩
  · refine (TowerChart.isChart_snoc_iff c').2 ⟨by rw [hrestr]; exact hc, by rw [hlast]; exact hzd,
      fun t => ?_, fun t => ?_⟩
    · rw [hlast]; exact heRL _ (hrhoE t)
    · rw [hlast, hrestr]
      exact chart_mem_Rx_of_xpow_mul_mem c hF hc.isBaseChart (heRL C (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) (hreqR (hmemA t))
  · intro p; rw [hRJ]; exact hreqR (hmemU p)
  · rw [hLat]
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact heRL _ (hgamE i)
  · rw [hkap, hS0]
    rw [IntermediateField.adjoin_le_iff]
    refine Set.union_subset ?_ hS0c
    obtain ⟨S1, hS1⟩ := hc.isBaseChart.residueField_fg
    rintro _ ⟨j, rfl⟩
    rw [hS1]; exact IntermediateField.subset_adjoin k _ (Or.inl ⟨j, rfl⟩)
  · intro l; rw [hRJ]; exact hreqR (hmemA l)
  · intro h hh
    exact htop _ (Finset.mem_union_left _ (S.xpow_mul_mem_scaledCoeffDerivativeSet hh))
  · intro q
    rw [hR0]
    refine hxpow_R0 _ (sub_mem (hzd q).2.1 hrhoMinG) (sub_nonneg.2 (S.rhoMin_le hc2 zd q))
      (fun hpos => hepIn _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _
        (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩), hpos⟩))
  · rw [hR0]
    exact hxpow_R0 C hCaG hCa0 (fun hpos =>
      hepIn _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_singleton_self C), hpos⟩))
  · rw [hLat]; exact heRL _ hminE

end Foliation.AllRanks.Local.TerminalCase

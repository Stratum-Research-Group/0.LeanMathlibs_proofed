import Foliation.AllRanks.Local.TerminalCase.ThickDataWithRules
import Foliation.AllRanks.Local.TerminalCase.ExistsCentredZData
import Foliation.CodimOne.CurvesInputs.ZetaExtendedDerivations
import Foliation.AllRanks.Local.LieAlgebroid.SnocTowerTopFieldClosure

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Foliation.Statement GoodLocus Statement Curves.LocalToGlobal RuleLists

section Cast

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem meets_castRules_symm_iff {T1 T2 : BlockTower Ω} (h : T1 = T2) (Q : RequirementRules T2) (c : TowerChart F T1) :
    (h.symm ▸ Q : RequirementRules T1).Meets c ↔ Q.Meets (h ▸ c : TowerChart F T2) := by subst h; rfl

theorem isAdmissible_castRules_symm_iff {T1 T2 : BlockTower Ω} (h : T1 = T2) (Q : RequirementRules T2) :
    (h.symm ▸ Q : RequirementRules T1).IsAdmissible F ↔ Q.IsAdmissible F := by subst h; rfl

theorem exists_req_castRules_symm {T1 T2 : BlockTower Ω} (h : T1 = T2) (Q : RequirementRules T2) (d : T1.Index → Ω × ℝ) :
    ∃ d' : T2.Index → Ω × ℝ, (h.symm ▸ Q : RequirementRules T1).required T1.numBlocks d = Q.required T2.numBlocks d' := by
  subst h; exact ⟨d, rfl⟩

theorem isChart_cast_iff {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) :
    (h ▸ c : TowerChart F T2).IsTowerChart ↔ c.IsTowerChart := by subst h; rfl

theorem cast_chart_data_eq {T1 T2 : BlockTower Ω} (h : T1 = T2) (c c' : TowerChart F T1) (hg : c'.exponent = c.exponent) (hk : c'.residueField = c'.residueField)
    (ha : c'.center = c.center) (hr : c'.radius = c.radius) :
    (h ▸ c' : TowerChart F T2).exponent = (h ▸ c : TowerChart F T2).exponent ∧ (h ▸ c' : TowerChart F T2).center = (h ▸ c : TowerChart F T2).center ∧
      (h ▸ c' : TowerChart F T2).radius = (h ▸ c : TowerChart F T2).radius ∧ (h ▸ c' : TowerChart F T2).residueField = c'.residueField := by
  subst h; exact ⟨hg, ha, hr, rfl⟩

theorem cast_kap_lat_R_zero_eq {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) : (h ▸ c : TowerChart F T2).residueField = c.residueField ∧
    (h ▸ c : TowerChart F T2).lattice = c.lattice ∧ (h ▸ c : TowerChart F T2).stageRing 0 = c.stageRing 0 := by
  subst h; exact ⟨rfl, rfl, rfl⟩

theorem cast_R_eq {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1) (j : ℕ) : (h ▸ c : TowerChart F T2).stageRing j = c.stageRing j := by
  subst h; rfl

theorem dependsOnlyAbove_zero {T : BlockTower Ω} {α : Sort*} (f : (T.Index → Ω × ℝ) → α) : DependsOnlyAbove 0 f :=
  fun d d' h => by rw [show d = d' from funext fun p => h p (Nat.zero_le _)]

end Cast

section Setting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def conjugatePoleSum (S : StrictHenselianSetting k Ω E) (a : Ω) : ℝ := ∑ p : S.CoordIndex, max 0 (-addValReal (derivationToFun (S.coordDerivation p) a))

theorem isCentreBoundAdmissible_conjugatePoleSum (hS : S.IsStandardRings) : S.IsCentreBoundAdmissible (conjugatePoleSum S) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hv : ∀ h : Ω, addValReal h ∈ divisibleValueGroup S.residueField := fun h => by
    by_cases h0 : h = 0
    · subst h0; simp [addValReal]
    · exact hD1.1 h h0
  have hmax : ∀ h : Ω, max 0 (-addValReal h) ∈ divisibleValueGroup S.residueField := fun h => by
    rcases le_total 0 (-addValReal h) with h1 | h1
    · rw [max_eq_right h1]; exact neg_mem (hv h)
    · rw [max_eq_left h1]; exact zero_mem _
  intro a
  refine ⟨sum_mem fun p _ => hmax _, Finset.sum_nonneg fun p _ => le_max_left _ _, fun p' _ => ?_⟩
  calc -addValReal (derivationToFun (S.coordDerivation p') a) ≤ max 0 (-addValReal (derivationToFun (S.coordDerivation p') a)) := le_max_right _ _
    _ ≤ conjugatePoleSum S a := Finset.single_le_sum (f := fun p => max 0 (-addValReal (derivationToFun (S.coordDerivation p) a)))
        (fun p _ => le_max_left _ _) (Finset.mem_univ p')

theorem centre_isAlgebraic (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    IsAlgebraic (S.lowerTowerField p.1.val) (c.center p) := by
  have hall := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hB : TowerFieldsBasicFacts S.residueField S.frame := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha := (hB.2.2.2.2 S.extendedTower hS.extendedTower_spec.2.2.2.2.2.1 c hc p).1
  have h2 := LieAlgebroid.towerField_le_relAlgClosure_fieldBelowLevel' S.frame S.extendedTower p.1.val ha
  rw [Curves.Local.NormalModule.mem_relAlgClosure_iff] at h2
  exact h2

end Setting

section Bounds

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_nu_lower_bound (s : Finset Ω) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ h ∈ s, ((-C0 : ℝ) : EReal) ≤ addVal h := by
  classical
  refine ⟨∑ h ∈ s, |addValReal h|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun h hh => ?_⟩
  by_cases h0 : h = 0
  · subst h0; simp [addVal]
  · rw [nu_eq_addValReal_of_ne_zero h0, EReal.coe_le_coe_iff]
    have h1 : |addValReal h| ≤ ∑ h ∈ s, |addValReal h| := Finset.single_le_sum (f := fun h => |addValReal h|) (fun _ _ => abs_nonneg _) hh
    have h2 := neg_abs_le (addValReal h)
    linarith

end Bounds

section Cev

open Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem xpow_mem_Az (S' : DenseBlockData F) (hS : IsStandardDenseData S') {zd : BlockData Ω S'.trdeg} {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K)
    (h0 : 0 ≤ γ) : F.valuePow γ ∈ S'.denseHenselAlgebra zd := by
  have hO : F.valuePow γ ∈ normLeOneIn S'.towerTopField := ⟨CodimOne.CurvesInputs.xpow_mem_towerTopField S' hS hγ, Curves.Local.NormalModule.norm_xpow_le_one hS.std.2 hγ h0⟩
  exact Curves.Local.Derivations.subset_henselizationIn' _ (Or.inl hO)

theorem mem_Az_of_normLeOneIn (S' : DenseBlockData F) {zd : BlockData Ω S'.trdeg} {h : Ω} (hh : h ∈ normLeOneIn S'.towerTopField) : h ∈ S'.denseHenselAlgebra zd :=
  Curves.Local.Derivations.subset_henselizationIn' _ (Or.inl hh)

theorem exists_threshold_xpow_mul_mem_Az (S' : DenseBlockData F) (hS : IsStandardDenseData S') {C : ℝ} (hCG : C ∈ divisibleValueGroup K) (hC0 : 0 ≤ C)
    {zd : BlockData Ω S'.trdeg} (hzd : S'.IsValidDenseData zd) (hFF : ∀ h ∈ S'.coeffDerivativeSet, F.valuePow C * h ∈ S'.denseHenselAlgebra zd) :
    ∃ N : ℝ, ∀ Cev : ℝ, Cev ∈ divisibleValueGroup K → N ≤ Cev →
      ∀ i, F.valuePow Cev * S'.derivationOfDenseDifference zd i ∈ S'.denseHenselAlgebra zd ∧ ∀ q, F.valuePow Cev * S'.approxConnectionEntry zd i q ∈ S'.denseHenselAlgebra zd := by
  classical
  have hF : F.IsMonomialFrame := hS.std.2
  set Bs : Finset Ω := Finset.univ.image (fun x : S'.FlatCoordIndex × Fin S'.trdeg => derivationToFun (S'.basisDerivation x.1) (zd.center x.2)) with hBs
  obtain ⟨C0, -, hC0B⟩ := exists_nu_lower_bound Bs
  obtain ⟨γ, hγ, hγ1, hγ0⟩ := CodimOne.CurvesInputs.exists_mem_divisibleValueGroup_ge_nonneg S' hS C0
  have hθ : ∀ e i, F.valuePow γ * derivationToFun (S'.basisDerivation e) (zd.center i) ∈ S'.denseHenselAlgebra zd := by
    intro e i
    have hb : derivationToFun (S'.basisDerivation e) (zd.center i) ∈ S'.towerTopField := by
      unfold derivationToFun
      rw [dif_pos (hzd i).1]
      exact (S'.basisDerivation e ⟨zd.center i, (hzd i).1⟩).2
    have hnu := hC0B _ (Finset.mem_image.2 ⟨(e, i), Finset.mem_univ _, rfl⟩)
    have hn : ‖derivationToFun (S'.basisDerivation e) (zd.center i)‖ ≤ Real.exp C0 := by
      have := (coe_le_nu_iff' _ _).1 hnu; rwa [neg_neg] at this
    refine mem_Az_of_normLeOneIn S' ⟨mul_mem (CodimOne.CurvesInputs.xpow_mem_towerTopField S' hS hγ) hb, ?_⟩
    rw [norm_mul, Curves.Local.NormalModule.norm_xpow_eq_exp_neg hF hγ]
    calc Real.exp (-γ) * ‖derivationToFun (S'.basisDerivation e) (zd.center i)‖ ≤ Real.exp (-γ) * Real.exp C0 := by gcongr
      _ = Real.exp (C0 - γ) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hf : ∀ e, F.valuePow C * S'.coeff e ∈ S'.denseHenselAlgebra zd := fun e =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨Sum.inl e, rfl⟩))
  have hf' : ∀ i, F.valuePow C * S'.denseCoeff i ∈ S'.denseHenselAlgebra zd := fun i =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨Sum.inr i, rfl⟩))
  have hdf : ∀ e q, F.valuePow C * S'.partialDenseFn q (S'.coeff e) ∈ S'.denseHenselAlgebra zd := fun e q =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(Sum.inl e, q), rfl⟩))
  have hdf' : ∀ i q, F.valuePow C * S'.partialDenseFn q (S'.denseCoeff i) ∈ S'.denseHenselAlgebra zd := fun i q =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(Sum.inr i, q), rfl⟩))
  refine ⟨C + γ, fun Cev hCev hN i => ?_⟩
  have hd : Cev - (C + γ) ∈ divisibleValueGroup K := sub_mem hCev (add_mem hCG hγ)
  have hsplit : F.valuePow Cev = F.valuePow (Cev - (C + γ)) * (F.valuePow C * F.valuePow γ) := by
    rw [← hF.valuePow_add _ hCG _ hγ, ← hF.valuePow_add _ hd _ (add_mem hCG hγ)]; ring_nf
  have hx0 : F.valuePow (Cev - (C + γ)) ∈ S'.denseHenselAlgebra zd := xpow_mem_Az S' hS hd (by linarith)
  have hxγ : F.valuePow γ ∈ S'.denseHenselAlgebra zd := xpow_mem_Az S' hS hγ hγ0
  constructor
  · have e : F.valuePow Cev * S'.derivationOfDenseDifference zd i = F.valuePow (Cev - (C + γ)) * (F.valuePow γ * (F.valuePow C * S'.denseCoeff i) -
        ∑ e, (F.valuePow C * S'.coeff e) * (F.valuePow γ * derivationToFun (S'.basisDerivation e) (zd.center i))) := by
      rw [hsplit]; unfold DenseBlockData.derivationOfDenseDifference; simp only [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun e _ => ?_; ring
    rw [e]
    exact mul_mem hx0 (sub_mem (mul_mem hxγ (hf' i)) (sum_mem fun e _ => mul_mem (hf e) (hθ e i)))
  · intro q
    have e : F.valuePow Cev * S'.approxConnectionEntry zd i q = F.valuePow (Cev - (C + γ)) * (F.valuePow γ * (F.valuePow C * S'.partialDenseFn q (S'.denseCoeff i)) -
        ∑ e, (F.valuePow C * S'.partialDenseFn q (S'.coeff e)) * (F.valuePow γ * derivationToFun (S'.basisDerivation e) (zd.center i))) := by
      rw [hsplit]; unfold DenseBlockData.approxConnectionEntry; simp only [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun e _ => ?_; ring
    rw [e]
    exact mul_mem hx0 (sub_mem (mul_mem hxγ (hdf' i q)) (sum_mem fun e _ => mul_mem (hdf e q) (hθ e i)))

end Cev

section MkR

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

open Classical in

noncomputable def rulesOfLists (F : MonomialFrame K) (T : BlockTower Ω) (jt jm : ℕ) (Top RM : Finset Ω)
    (E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ) (cs0 : Finset Ω) : RequirementRules T :=
  ⟨fun j _ => if j = jt then Top.filter (· ∈ normLeOneIn (T.stageField F jt)) else if j = jm then RM.filter (· ∈ normLeOneIn (T.stageField F jm)) else ∅,
   fun j d => if j = 0 then (E0 d).filter (· ∈ divisibleValueGroup K) else ∅,
   fun j d => if j = 0 then (Ep0 d).filter (fun e => e ∈ divisibleValueGroup K ∧ 0 < e) else ∅,
   fun j _ => if j = 0 then cs0.filter (· ∈ residueCoordAlgClosure F) else ∅⟩

theorem rulesOfLists_isAdmissible (F : MonomialFrame K) (T : BlockTower Ω) (jt jm : ℕ) (Top RM : Finset Ω)
    (E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ) (cs0 : Finset Ω) : (rulesOfLists F T jt jm Top RM E0 Ep0 cs0).IsAdmissible F := by
  classical
  refine ⟨fun j => ⟨fun _ _ _ => rfl, ?_, ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro d d' h
    show (if j = 0 then (E0 d).filter _ else ∅) = (if j = 0 then (E0 d').filter _ else ∅)
    split_ifs with hj
    · subst hj; rw [dependsOnlyAbove_zero E0 d d' h]
    · rfl
  · intro d d' h
    show (if j = 0 then (Ep0 d).filter _ else ∅) = (if j = 0 then (Ep0 d').filter _ else ∅)
    split_ifs with hj
    · subst hj; rw [dependsOnlyAbove_zero Ep0 d d' h]
    · rfl
  · intro j d x hx
    simp only [rulesOfLists] at hx
    split_ifs at hx with h1 h2
    · subst h1; exact (Finset.mem_filter.1 hx).2
    · subst h2; exact (Finset.mem_filter.1 hx).2
    · simp at hx
  · intro j d e he
    simp only [rulesOfLists] at he
    split_ifs at he with h1
    · exact (Finset.mem_filter.1 he).2
    · simp at he
  · intro j d e he
    simp only [rulesOfLists] at he
    split_ifs at he with h1
    · exact (Finset.mem_filter.1 he).2
    · simp at he
  · intro j d x hx
    simp only [rulesOfLists] at hx
    split_ifs at hx with h1
    · exact (Finset.mem_filter.1 hx).2
    · simp at hx

theorem rulesOfLists_meets_spec {F : MonomialFrame K} {T : BlockTower Ω} {jt jm : ℕ} {Top RM : Finset Ω}
    {E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ} {cs0 : Finset Ω} {c : TowerChart F T}
    (h : (rulesOfLists F T jt jm Top RM E0 Ep0 cs0).Meets c) :
    (jt ≤ T.numBlocks → ∀ x ∈ Top, x ∈ normLeOneIn (T.stageField F jt) → x ∈ c.stageRing jt) ∧
    (jm ≠ jt → jm ≤ T.numBlocks → ∀ x ∈ RM, x ∈ normLeOneIn (T.stageField F jm) → x ∈ c.stageRing jm) ∧
    (∀ e ∈ E0 c.dataPairs, e ∈ divisibleValueGroup K → e ∈ c.lattice) ∧
    (∀ e ∈ Ep0 c.dataPairs, e ∈ divisibleValueGroup K → 0 < e → F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧
    (∀ x ∈ cs0, x ∈ residueCoordAlgClosure F → x ∈ c.residueField) := by
  classical
  have h0 := h 0 (Nat.zero_le _)
  refine ⟨fun hjt x hx hO => ?_, fun hne hjm x hx hO => ?_, fun e he hG => ?_, fun e he hG hp => ?_,
    fun x hx hk => ?_⟩
  · have := (h jt hjt).1
    simp only [rulesOfLists, if_pos rfl] at this
    exact this (by simpa using ⟨hx, hO⟩)
  · have := (h jm hjm).1
    simp only [rulesOfLists, if_neg hne, if_pos rfl] at this
    exact this (by simpa using ⟨hx, hO⟩)
  · have := h0.2.1
    simp only [rulesOfLists, if_pos rfl] at this
    exact this e (Finset.mem_filter.2 ⟨he, hG⟩)
  · have := h0.2.2.1
    simp only [rulesOfLists, if_pos rfl] at this
    exact this e (Finset.mem_filter.2 ⟨he, hG, hp⟩)
  · have := h0.2.2.2
    simp only [rulesOfLists, if_pos rfl] at this
    exact this (by simpa using ⟨hx, hk⟩)

theorem rulesOfLists_req_subset (F : MonomialFrame K) (T : BlockTower Ω) (jt jm : ℕ) (Top RM : Finset Ω)
    (E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ) (cs0 : Finset Ω) (hne : jm ≠ jt) (d : T.Index → Ω × ℝ) :
    (↑((rulesOfLists F T jt jm Top RM E0 Ep0 cs0).required jt d) : Set Ω) ⊆ ↑Top := by
  classical
  intro x hx
  have hx' : x ∈ ((rulesOfLists F T jt jm Top RM E0 Ep0 cs0).required jt d) := hx
  simp only [rulesOfLists, if_true] at hx'
  exact (Finset.mem_filter.1 hx').1

end MkR

end Foliation.AllRanks.Local.TerminalCase

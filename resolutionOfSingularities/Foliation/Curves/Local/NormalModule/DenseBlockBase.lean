import Foliation.Curves.Local.NormalModule.BasisChangeCompanion
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.NormalModule.MonomialPowersInCharts

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem isAlgebraic_of_intermediateField_le {E E' : IntermediateField k Ω} (h : E ≤ E') {x : Ω}
    (hx : IsAlgebraic E x) : IsAlgebraic E' x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p.map (IntermediateField.inclusion h).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).toRingHom.injective).mpr hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap E' Ω).comp (IntermediateField.inclusion h).toRingHom = algebraMap E Ω :=
      RingHom.ext fun _ => rfl
    rw [hc]; simpa [Polynomial.aeval_def] using hpx

theorem br_mono_field {L L' : IntermediateField k Ω} (h : L ≤ L') (x : Ω) : breadth L x ≤ breadth L' x :=
  iSup_le fun a => le_iSup_of_le (⟨a, h a.2⟩ : L') le_rfl

end

open NormalModule

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem field_le_Ka : K ≤ algClosureInCompletion K := Derivations.le_relAlgClosure K

theorem towerTopField_le_Ka (hS : S.IsStandard) : S.towerTopField ≤ algClosureInCompletion K := S.tower.L_le_Ka hS.standard.2 hS.tower_maxThick.1 _

theorem baseWithTower_le_towerTopField : S.baseWithTower ≤ S.towerTopField := by
  unfold baseWithTower
  rw [IntermediateField.adjoin_le_iff]
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := S.tower.L_mono F (Nat.zero_le _)
  rintro w ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact hL0 (Derivations.le_relAlgClosure _ (x_mem_frameField i))
  · exact hL0 (Derivations.le_relAlgClosure _ (t_mem_frameField j))
  · exact S.tower.L_mono F (Nat.succ_le_of_lt p.1.isLt) (S.tower.y_mem_L_succ F p.1 p.2)

theorem L_le_relAlgClosure_baseWithTower : ∀ j, S.tower.stageField F j ≤ relAlgClosure S.baseWithTower
  | 0 => by
    apply Derivations.relAlgClosure_mono
    unfold frameField baseWithTower
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    exact IntermediateField.subset_adjoin _ _ (Or.inl hw)
  | j + 1 => by
    by_cases hj : j < S.tower.numBlocks
    · rw [S.tower.L_succ_of_lt F hj]
      apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (L_le_relAlgClosure_baseWithTower j) ?_
      rintro _ ⟨t, rfl⟩
      exact Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨⟨j, hj⟩, t⟩, rfl⟩))
    · rw [S.tower.L_succ_of_not_lt F hj]; exact L_le_relAlgClosure_baseWithTower j

theorem algebraicIndependent_z_towerTopField (hS : S.IsStandard) : AlgebraicIndependent S.towerTopField S.denseBlock := by
  let _ : Algebra S.baseWithTower S.towerTopField := (IntermediateField.inclusion S.baseWithTower_le_towerTopField).toRingHom.toAlgebra
  have : IsScalarTower S.baseWithTower S.towerTopField Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic S.baseWithTower S.towerTopField := ⟨fun y => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.baseWithTower S.towerTopField Ω) Subtype.val_injective]
    have h1 := (Derivations.mem_relAlgClosure_iff _ _).1 (S.L_le_relAlgClosure_baseWithTower S.tower.numBlocks y.2)
    exact h1.isAlgebraic⟩
  exact AlgebraicIndependent.extendScalars (↥S.towerTopField) hS.denseBlock_algebraicIndependent

theorem field_le_relAlgClosureAdjoin_towerTopField_z (hS : S.IsStandard) : K ≤ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := by
  intro x hx
  have h1 : IsAlgebraic ((IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)).restrictScalars k) x :=
    hS.isAlgebraic_adjoin_denseBlock x hx
  rw [IntermediateField.restrictScalars_adjoin] at h1
  have h2 : IntermediateField.adjoin k ((S.baseWithTower : Set Ω) ∪ Set.range S.denseBlock) ≤
      IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | hw)
    · exact IntermediateField.subset_adjoin k _ (Or.inl (S.baseWithTower_le_towerTopField hw))
    · exact IntermediateField.subset_adjoin k _ (Or.inr hw)
  exact (Derivations.mem_relAlgClosure_iff _ _).2 (isAlgebraic_of_intermediateField_le h2 h1).isIntegral

theorem isInfiniteBreadthBlock (hS : S.IsStandard) (hc2 : 0 < S.trdeg) : S.IsInfiniteBreadthBlock := by
  have htop : ∀ l, breadth S.towerTopField (S.denseBlock l) = ⊤ := fun l => hS.tower_maxThick.2.2 _ (hS.denseBlock_mem_field l)
  refine ⟨⟨hc2, fun t => field_le_Ka (hS.denseBlock_mem_field t), S.algebraicIndependent_z_towerTopField hS, fun t => ?_⟩, htop, ?_⟩
  · rw [htop t]
    exact (eq_top_iff.2 ((htop t).symm.le.trans (br_mono_field (le_relAlgClosureAdjoin _ _) _))).symm
  · show S.towerSnocDense.stageField F S.towerSnocDense.numBlocks = algClosureInCompletion K
    rw [S.tower.L_snoc_J S.denseBlock F]
    refine le_antisymm ?_ ?_
    · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (fun x hx => S.towerTopField_le_Ka hS hx) ?_
      rintro _ ⟨l, rfl⟩; exact Derivations.le_relAlgClosure _ (hS.denseBlock_mem_field l)
    · have := relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (S.field_le_relAlgClosureAdjoin_towerTopField_z hS)
      exact this

end DenseBlockData

section

theorem norm_xpow_eq_exp_neg {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h1 := hF.addValReal_valuePow γ hγ
  have h2 : 0 < ‖F.valuePow γ‖ := norm_pos_iff.2 (hF.valuePow_ne_zero γ hγ)
  unfold addValReal at h1
  rw [show -γ = Real.log ‖F.valuePow γ‖ by linarith, Real.exp_log h2]

theorem derivationToFun_mem_Ka (θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (a : Ω) : derivationToFun θ a ∈ algClosureInCompletion K := by
  unfold derivationToFun; split_ifs with h
  · exact (θ ⟨a, h⟩).2
  · exact zero_mem _

theorem relAlgClosure_L_eq_self {F : MonomialFrame K} (T : BlockTower Ω) : ∀ j, relAlgClosure (T.stageField F j) = T.stageField F j
  | 0 => relAlgClosure_relAlgClosure _
  | j + 1 => by
    by_cases hj : j < T.numBlocks
    · rw [T.L_succ_of_lt F hj]; exact relAlgClosure_relAlgClosure _
    · rw [T.L_succ_of_not_lt F hj]; exact relAlgClosure_L_eq_self T j

end

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem coeffDerivativeSet_subset_Ka : S.coeffDerivativeSet ⊆ algClosureInCompletion K := by
  have hf : ∀ e, S.coeff e ∈ algClosureInCompletion K := by
    intro e
    rcases e with i | j | p
    · show S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i ∈ algClosureInCompletion K
      by_cases hx : S.flatChart.monomial i ∈ algClosureInCompletion K
      · exact div_mem (derivationToFun_mem_Ka _ _) hx
      · have : S.derivationFn (S.flatChart.monomial i) = 0 := by unfold derivationFn derivationToFun; rw [dif_neg hx]
        rw [this, zero_div]; exact zero_mem _
    · exact derivationToFun_mem_Ka _ _
    · exact derivationToFun_mem_Ka _ _
  have hA : ∀ x, S.allCoeffs x ∈ algClosureInCompletion K := by
    rintro (e | l)
    · exact hf e
    · exact derivationToFun_mem_Ka _ _
  rintro h ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
  · exact hA x
  · exact derivationToFun_mem_Ka _ _
  · exact derivationToFun_mem_Ka _ _

theorem coeffDerivativeSet_finite : S.coeffDerivativeSet.Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

theorem xpow_mul_mem_normLeOneIn (hS : S.IsStandard) {C : ℝ} (hC : S.IsCoeffBound C) {h : Ω} (hh : h ∈ S.coeffDerivativeSet) :
    F.valuePow C * h ∈ normLeOneIn (algClosureInCompletion K) := by
  have hF := hS.standard.2
  refine ⟨mul_mem (hF.valuePow_mem C hC.1) (S.coeffDerivativeSet_subset_Ka hh), ?_⟩
  rw [norm_mul, norm_xpow_eq_exp_neg hF hC.1]
  have := (coe_le_nu_iff' h (-C)).1 (hC.2.2 h hh)
  rw [neg_neg] at this
  calc Real.exp (-C) * ‖h‖ ≤ Real.exp (-C) * Real.exp C := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

theorem isBaseField_towerTopField (hS : S.IsStandard) : IsBaseField F S.towerTopField :=
  ⟨relAlgClosure_L_eq_self S.tower _, S.tower.L_mono F (Nat.zero_le _), S.towerTopField_le_Ka hS⟩

theorem relAlgClosureAdjoin_towerTopField_z_eq_Ka (hS : S.IsStandard) (hc2 : 0 < S.trdeg) : relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) = algClosureInCompletion K := by
  have e : S.denseTopField = relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := S.tower.L_snoc_J S.denseBlock F
  rw [← e]; exact (S.isInfiniteBreadthBlock hS hc2).2.2

theorem rhoMin_le (hc2 : 0 < S.trdeg) (zd : BlockData Ω S.trdeg) (l : Fin S.trdeg) : S.minDenseExponent zd ≤ zd.radius l := by
  unfold minDenseExponent; rw [dif_pos hc2]; exact Finset.inf'_le _ (Finset.mem_univ l)

theorem exists_subset_Az_of_lt_rhoMin (hS : S.IsStandard) (hc2 : 0 < S.trdeg) (hLF1 : FiniteSetInBlockRingOfFine K F) (U : Finset Ω)
    (hU : (↑U : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K)) :
    ∃ rho0 : ℝ, 0 ≤ rho0 ∧ ∀ zd : BlockData Ω S.trdeg, S.IsValidDenseData zd → rho0 < S.minDenseExponent zd →
      (↑U : Set Ω) ⊆ S.denseHenselAlgebra zd := by
  have hL1 := S.isInfiniteBreadthBlock hS hc2
  obtain ⟨g0, -, r1, hr1⟩ := hLF1 S.towerTopField (S.isBaseField_towerTopField hS) S.denseBlock hL1.1 U
    (by rw [S.relAlgClosureAdjoin_towerTopField_z_eq_Ka hS hc2]; exact hU)
  refine ⟨max r1 0, le_max_right _ _, fun zd hzd hr => hr1 zd hzd fun t =>
    ⟨fun hne => absurd (hL1.2.1 t) hne, fun _ => ?_⟩⟩
  exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hr (S.rhoMin_le hc2 zd t))

noncomputable def scaledCoeffDerivativeSet (C : ℝ) : Finset Ω := (S.coeffDerivativeSet_finite.image (fun h => F.valuePow C * h)).toFinset

theorem xpow_mul_mem_scaledCoeffDerivativeSet {C : ℝ} {h : Ω} (hh : h ∈ S.coeffDerivativeSet) : F.valuePow C * h ∈ S.scaledCoeffDerivativeSet C := by
  unfold scaledCoeffDerivativeSet; rw [Set.Finite.mem_toFinset]; exact ⟨h, hh, rfl⟩

theorem scaledCoeffDerivativeSet_subset_normLeOneIn (hS : S.IsStandard) {C : ℝ} (hC : S.IsCoeffBound C) : (↑(S.scaledCoeffDerivativeSet C) : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
  intro x hx
  unfold scaledCoeffDerivativeSet at hx
  rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
  obtain ⟨h, hh, rfl⟩ := hx
  exact S.xpow_mul_mem_normLeOneIn hS hC hh

theorem eventuallyXPowMulMemBlockAlgebra_of_finiteSetInBlockRingOfFine (hS : S.IsStandard) (hc2 : 0 < S.trdeg) (hLF1 : FiniteSetInBlockRingOfFine K F) (C : ℝ) : S.EventuallyXPowMulMemBlockAlgebra C := by
  intro hC
  obtain ⟨rho0, -, H⟩ := S.exists_subset_Az_of_lt_rhoMin hS hc2 hLF1 (S.scaledCoeffDerivativeSet C) (S.scaledCoeffDerivativeSet_subset_normLeOneIn hS hC)
  exact ⟨rho0, fun zd hzd hr h hh => H zd hzd hr (S.xpow_mul_mem_scaledCoeffDerivativeSet hh)⟩

end DenseBlockData

end Foliation.Curves.Local.NormalModule

namespace Foliation.Curves.Local.Derivations.TowerChart

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem snocOfBlockData_a_castSuccIdx (c0 : TowerChart F T) (zd : BlockData Ω n) (p : T.Index) :
    (snocOfBlockData (z := z) c0 zd).center (T.castSuccIdx z p) = c0.center p := by
  obtain ⟨j, t⟩ := p
  simp only [snocOfBlockData]
  split
  · rfl
  · rename_i h; exact absurd j.isLt h

theorem snocOfBlockData_rho_castSuccIdx (c0 : TowerChart F T) (zd : BlockData Ω n) (p : T.Index) :
    (snocOfBlockData (z := z) c0 zd).radius (T.castSuccIdx z p) = c0.radius p := by
  obtain ⟨j, t⟩ := p
  simp only [snocOfBlockData]
  split
  · rfl
  · rename_i h; exact absurd j.isLt h

theorem snocOfBlockData_a_lastIdx (c0 : TowerChart F T) (zd : BlockData Ω n) (t : Fin n) :
    (snocOfBlockData (z := z) c0 zd).center (T.lastIdx z t) = zd.center t := by
  simp only [snocOfBlockData]
  split
  · rename_i h; exact absurd h (lt_irrefl T.numBlocks)
  · rfl

theorem snocOfBlockData_rho_lastIdx (c0 : TowerChart F T) (zd : BlockData Ω n) (t : Fin n) :
    (snocOfBlockData (z := z) c0 zd).radius (T.lastIdx z t) = zd.radius t := by
  simp only [snocOfBlockData]
  split
  · rename_i h; exact absurd h (lt_irrefl T.numBlocks)
  · rfl

theorem restrict_snocOfBlockData (c0 : TowerChart F T) (zd : BlockData Ω n) : (snocOfBlockData (z := z) c0 zd).restrict = c0 := by
  have ha := snocOfBlockData_a_castSuccIdx (z := z) c0 zd
  have hr := snocOfBlockData_rho_castSuccIdx (z := z) c0 zd
  obtain ⟨b, a, rho⟩ := c0
  simp only [restrict]
  congr 1 <;> funext p
  · exact ha p
  · exact hr p

theorem lastBlockData_snocOfBlockData (c0 : TowerChart F T) (zd : BlockData Ω n) : (snocOfBlockData (z := z) c0 zd).lastBlockData = zd := by
  have ha := snocOfBlockData_a_lastIdx (z := z) c0 zd
  have hr := snocOfBlockData_rho_lastIdx (z := z) c0 zd
  obtain ⟨a, rho⟩ := zd
  simp only [lastBlockData]
  congr 1 <;> funext t
  · exact ha t
  · exact hr t

theorem u_mem_normLeOneIn (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    c.normalizedCoord p ∈ normLeOneIn (T.stageField F T.numBlocks) := by
  obtain ⟨ha, hrho, hlt⟩ := hc.isBlockData p.1 p.2
  have hrho' : c.radius p ∈ divisibleValueGroup K := hrho
  have hlt' : ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) := hlt
  have hLle : T.stageField F p.1 ≤ T.stageField F T.numBlocks := T.L_mono F (le_of_lt p.1.isLt)
  have hyy : T.elemAt p ∈ T.stageField F T.numBlocks :=
    T.L_mono F (Nat.succ_le_of_lt p.1.isLt) (T.y_mem_L_succ F p.1 p.2)
  refine ⟨div_mem (sub_mem hyy (hLle ha)) (T.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hrho')), ?_⟩
  unfold normalizedCoord
  rw [norm_div, NormalModule.norm_xpow_eq_exp_neg hF hrho', div_le_one (Real.exp_pos _)]
  exact ((coe_lt_nu_iff' _ _).1 hlt').le

end Foliation.Curves.Local.Derivations.TowerChart

namespace Foliation.Curves.Local.NormalModule

open Derivations NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem exists_rhoMin_eq_rho (hc2 : 0 < S.trdeg) (zd : BlockData Ω S.trdeg) : ∃ l, S.minDenseExponent zd = zd.radius l := by
  unfold minDenseExponent; rw [dif_pos hc2]
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hc2⟩, Finset.mem_univ _⟩ zd.radius
  exact ⟨l, hl⟩

theorem admissibleChartsExist_of_finiteSetInBlockRingOfFine_c1L5_c1L7_existsChartWithRequirements (hS : S.IsStandard) (hc2 : 0 < S.trdeg) (hLF1 : FiniteSetInBlockRingOfFine K F) (hLF2 : BlockRingHenselisationOverHenselianBase K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hOC : ExistsChartWithRequirements K F) (C Ca : ℝ) : S.AdmissibleChartsExist C Ca := by
  classical
  intro hC hCa hz Top hTop
  have hF := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hCa0 : 0 ≤ Ca := by
    rcases hCa with h | h
    · rw [h]
    · rw [h]; exact hC.2.1
  have hCaG : Ca ∈ divisibleValueGroup K := by
    rcases hCa with h | h
    · rw [h]; exact (divisibleValueGroup K).zero_mem
    · rw [h]; exact hC.1
  set U : Finset Ω := S.scaledCoeffDerivativeSet C ∪ Top with hUdef
  have hU : (↑U : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
    intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    exacts [S.scaledCoeffDerivativeSet_subset_normLeOneIn hS hC hx, hTop hx]
  obtain ⟨rho0, h0, H⟩ := S.exists_subset_Az_of_lt_rhoMin hS hc2 hLF1 U hU
  refine ⟨rho0, h0, fun zd hzd hr => ?_⟩
  have hUA : (↑U : Set Ω) ⊆ S.denseHenselAlgebra zd := H zd hzd hr
  refine ⟨fun h hh => hUA (Finset.mem_union_left _ (S.xpow_mul_mem_scaledCoeffDerivativeSet hh)),
    fun x hx => hUA (Finset.mem_union_right _ hx), fun Q hQ => ?_⟩
  have hL1 := S.isInfiniteBreadthBlock hS hc2
  have hLF2' := hLF2 S.towerTopField (S.isBaseField_towerTopField hS) S.denseBlock hL1.1 zd hzd
  have hSh : ∀ h ∈ U, ∃ Sh : Finset Ω, (↑Sh : Set Ω) ⊆ normLeOneIn S.towerTopField ∧
      ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn S.towerTopField → IsDominatedHenselianSubring B → IsIntegrallyClosed B →
        (↑Sh : Set Ω) ⊆ B → h ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (zd.normalizedCoord F S.denseBlock)) :=
    fun h hh => hLF2'.2 h (hUA hh)
  choose Sh hSh1 hSh2 using hSh
  set SU : Finset Ω := U.attach.biUnion (fun h => Sh h.1 h.2) with hSU
  set reqJ : Finset Ω := SU ∪ Finset.univ.image (fun l => F.valuePow Ca * zd.center l) ∪
    Finset.univ.image S.flatChart.normalizedCoord with hreqJ
  obtain ⟨S0, hS0⟩ := hS.flatChart_isChart.isBaseChart.residueField_fg
  set eR : Finset ℝ := Finset.univ.image S.flatChart.exponent ∪ Finset.univ.image zd.radius ∪ {S.minDenseExponent zd, Ca}
    with heR
  set epR : Finset ℝ := ((Finset.univ.image (fun q => zd.radius q - S.minDenseExponent zd)) ∪ {C}).filter
    (fun e => 0 < e) with hepR

  have hmemA : ∀ l, F.valuePow Ca * zd.center l ∈ reqJ := fun l => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have hmemU : ∀ p, S.flatChart.normalizedCoord p ∈ reqJ := fun p =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)
  have hgamE : ∀ i, S.flatChart.exponent i ∈ eR := fun i => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hrhoE : ∀ l, zd.radius l ∈ eR := fun l => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have hminE : S.minDenseExponent zd ∈ eR := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hCaE : Ca ∈ eR :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hrho_pos : ∀ l, 0 < zd.radius l := fun l =>
    lt_of_le_of_lt h0 (lt_of_lt_of_le hr (S.rhoMin_le hc2 zd l))
  have ha_norm : ∀ l, ‖zd.center l‖ ≤ Real.exp Ca := by
    intro l
    have h1 : ‖S.denseBlock l - zd.center l‖ < Real.exp (-zd.radius l) := (coe_lt_nu_iff' _ _).1 (hzd l).2.2
    have h2 : Real.exp (-zd.radius l) ≤ Real.exp Ca :=
      Real.exp_le_exp.2 (by linarith [hrho_pos l])
    have h3 : ‖S.denseBlock l‖ ≤ Real.exp Ca := by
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
      rw [norm_mul, norm_xpow_eq_exp_neg hF hCaG]
      calc Real.exp (-Ca) * ‖zd.center l‖ ≤ Real.exp (-Ca) * Real.exp Ca := by gcongr; exact ha_norm l
        _ = 1 := by rw [← Real.exp_add]; simp
    · exact TowerChart.u_mem_normLeOneIn hF S.flatChart hS.flatChart_isChart p
  have hrhoMinG : S.minDenseExponent zd ∈ divisibleValueGroup K := by
    obtain ⟨l, hl⟩ := S.exists_rhoMin_eq_rho hc2 zd; rw [hl]; exact (hzd l).2.1
  have heRG : ∀ e ∈ eR, e ∈ divisibleValueGroup K := by
    intro e he
    simp only [heR, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (⟨i, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl
    · exact hS.flatChart_isChart.isBaseChart.exponent_mem i
    · exact (hzd l).2.1
    · exact hrhoMinG
    · exact hCaG
  have hepRG : ∀ e ∈ epR, e ∈ divisibleValueGroup K ∧ 0 < e := by
    intro e he
    simp only [hepR, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton] at he
    obtain ⟨he | rfl, hpos⟩ := he
    · obtain ⟨q, rfl⟩ := he
      exact ⟨sub_mem (hzd q).2.1 hrhoMinG, hpos⟩
    · exact ⟨hC.1, hpos⟩
  have hS0k : (↑S0 : Set Ω) ⊆ residueCoordAlgClosure F := fun x hx =>
    hS.flatChart_isChart.isBaseChart.residueField_le (hS0 ▸ IntermediateField.subset_adjoin k _ (Or.inr hx))
  obtain ⟨hdep, hO, hE, hEp, hcs, hAdep, hAdm, hfine⟩ := hQ
  obtain ⟨c, hc, hcAdm, hcReq⟩ := hOC S.tower hT
    (fun j d => Q.requiredElements j d ∪ (if j = S.tower.numBlocks then reqJ else ∅))
    (fun j d => Q.exponents j d ∪ (if j = 0 then eR else ∅))
    (fun j d => Q.positiveExponents j d ∪ (if j = 0 then epR else ∅))
    (fun j d => Q.residueConstants j d ∪ (if j = 0 then S0 else ∅)) Q.admissibleData
    (fun j => ⟨fun d d' h => by simp only; rw [(hdep j).1 d d' h],
      fun d d' h => by simp only; rw [(hdep j).2.1 d d' h],
      fun d d' h => by simp only; rw [(hdep j).2.2.1 d d' h],
      fun d d' h => by simp only; rw [(hdep j).2.2.2 d d' h]⟩)
    (fun j d x hx => by
      rw [Finset.coe_union, Set.mem_union] at hx
      rcases hx with hx | hx
      · exact hO j d hx
      · split_ifs at hx with hj
        · rw [hj]; exact hreqJO hx
        · simp at hx)
    (fun j d e he => by
      rw [Finset.mem_union] at he
      rcases he with he | he
      · exact hE j d e he
      · split_ifs at he with hj
        · exact heRG e he
        · simp at he)
    (fun j d e he => by
      rw [Finset.mem_union] at he
      rcases he with he | he
      · exact hEp j d e he
      · split_ifs at he with hj
        · exact hepRG e he
        · simp at he)
    (fun j d x hx => by
      rw [Finset.coe_union, Set.mem_union] at hx
      rcases hx with hx | hx
      · exact hcs j d hx
      · split_ifs at hx with hj
        · exact hS0k hx
        · simp at hx)
    hAdep hAdm hfine
  have hJ := hcReq S.tower.numBlocks le_rfl
  have h0' := hcReq 0 (Nat.zero_le _)
  simp only [if_true] at hJ h0'
  have hreqR : (↑reqJ : Set Ω) ⊆ c.stageRing S.tower.numBlocks := fun x hx =>
    hJ.1 (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
  have heRL : ∀ e ∈ eR, e ∈ c.lattice := fun e he => h0'.2.1 e (Finset.mem_union_right _ he)
  have hepRm : ∀ e ∈ epR, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := fun e he =>
    h0'.2.2.1 e (Finset.mem_union_right _ he)
  have hS0c : (↑S0 : Set Ω) ⊆ c.residueField := fun x hx =>
    h0'.2.2.2 (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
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
  refine ⟨c', ⟨?_, hlast, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  ·
    refine (TowerChart.isChart_snoc_iff c').2 ⟨by rw [hrestr]; exact hc, by rw [hlast]; exact hzd,
      fun t => ?_, fun t => ?_⟩
    · rw [hlast]; exact heRL _ (hrhoE t)
    · rw [hlast, hrestr]
      exact chart_mem_Rx_of_xpow_mul_mem c hF hc.isBaseChart (heRL Ca hCaE) (hreqR (hmemA t))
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
      (fun hpos => Finset.mem_filter.2 ⟨Finset.mem_union_left _
        (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩), hpos⟩)
  · rw [hR0]
    exact hxpow_R0 C hC.1 hC.2.1 (fun hpos =>
      Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_singleton_self C), hpos⟩)
  · rw [hLat]; exact heRL _ hminE
  · rw [hrestr]
    refine ⟨hcAdm, fun j hj => ⟨fun x hx => (hcReq j hj).1 (Finset.mem_coe.2
      (Finset.mem_union_left _ hx)), fun e he => (hcReq j hj).2.1 e (Finset.mem_union_left _ he),
      fun e he => (hcReq j hj).2.2.1 e (Finset.mem_union_left _ he),
      fun x hx => (hcReq j hj).2.2.2 (Finset.mem_coe.2 (Finset.mem_union_left _ hx))⟩⟩
  · intro x hx
    exact htop x (Finset.mem_union_right _ hx)

end DenseBlockData

end Foliation.Curves.Local.NormalModule

namespace Foliation.Curves.Local.NormalModule

open Derivations NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem blockAndBoundAfterBasisChange_of_valueGroupAndRankBounds (hD1 : ValueGroupAndRankBounds K F) : S.BlockAndBoundAfterBasisChange := by
  classical
  intro hS hc2
  refine ⟨S.isInfiniteBreadthBlock hS hc2, fun C0 hC0 => ?_⟩
  set V : Finset Ω := S.coeffDerivativeSet_finite.toFinset ∪ Finset.univ.image S.denseBlock with hV
  set M : Finset ℝ := insert C0 (insert 0 ((V.filter (· ≠ 0)).image (fun h => -addValReal h))) with hM
  have hMne : M.Nonempty := ⟨C0, Finset.mem_insert_self _ _⟩
  have hle : ∀ x ∈ M, x ≤ M.max' hMne := fun x hx => Finset.le_max' M x hx
  have hbound : ∀ h ∈ V, ((-(M.max' hMne) : ℝ) : EReal) ≤ addVal h := by
    intro h hh
    by_cases h0 : h = 0
    · rw [h0, nu_zero']; exact le_top
    · rw [nu_eq_neg_log_norm h0]
      have := hle (-addValReal h) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨h, Finset.mem_filter.2 ⟨hh, h0⟩, rfl⟩)))
      exact EReal.coe_le_coe_iff.2 (neg_le.1 this)
  have hMG : ∀ x ∈ M, x ∈ divisibleValueGroup K := by
    intro x hx
    rw [hM, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with h | h | ⟨h, hh, he⟩
    · rw [h]; exact hC0
    · rw [h]; exact (divisibleValueGroup K).zero_mem
    · rw [← he]; exact neg_mem (hD1.1 h (Finset.mem_filter.1 hh).2)
  have hCG : M.max' hMne ∈ divisibleValueGroup K := hMG _ (Finset.max'_mem M hMne)
  refine ⟨M.max' hMne, ⟨hCG, hle 0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    fun h hh => hbound h (Finset.mem_union_left _ (S.coeffDerivativeSet_finite.mem_toFinset.2 hh))⟩,
    hle C0 (Finset.mem_insert_self _ _),
    fun l => hbound _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))⟩

theorem towerTopField_eq_Ka_of_trdeg_eq_zero (hS : S.IsStandard) (hc2 : S.trdeg = 0) : S.towerTopField = algClosureInCompletion K := by
  refine le_antisymm (S.towerTopField_le_Ka hS) ?_
  have h1 : IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) ≤ S.towerTopField := by
    rw [IntermediateField.adjoin_le_iff]
    refine Set.union_subset (fun x hx => hx) ?_
    rintro _ ⟨l, rfl⟩
    exact absurd l.2 (by omega)
  have h2 : K ≤ relAlgClosure S.towerTopField := (S.field_le_relAlgClosureAdjoin_towerTopField_z hS).trans (Derivations.relAlgClosure_mono h1)
  have h3 := relAlgClosure_le_relAlgClosure_of_le_relAlgClosure h2
  rwa [relAlgClosure_L_eq_self] at h3

end DenseBlockData

end Foliation.Curves.Local.NormalModule

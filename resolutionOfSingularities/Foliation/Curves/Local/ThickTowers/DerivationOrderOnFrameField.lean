import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates
import Foliation.Curves.Local.Derivations.DecompositionGroup
import Foliation.Curves.Local.Derivations.TowerSnoc

namespace Foliation.Curves.Local.ThickTowers

open Foliation.Curves.Local.Derivations

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CharZero Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_isMaximalThick (hL15 : MaxThickTowerDerivationStructure K F) : ∃ T : BlockTower Ω, T.IsMaximalThick F := by
  obtain ⟨T', hT', -⟩ := hL15.1 ⟨0, fun j => j.elim0, fun j => j.elim0⟩ (fun j => j.elim0)
    (fun p => p.1.elim0)
  exact ⟨T', hT'⟩

theorem derivationOrderOn_le_of_mem {L : IntermediateField k Ω} {θ : Ω → Ω} {z : Ω} (hz : z ∈ L) (hz0 : z ≠ 0) :
    derivationOrderOn L (fun h => θ h) ≤ addVal (θ z) - addVal z := by
  unfold derivationOrderOn
  refine iInf_le_of_le ⟨z, hz⟩ (iInf_le_of_le ?_ le_rfl)
  intro h; apply hz0; have := congrArg Subtype.val h; simpa using this

theorem norm_residueCoord_eq_one (hF : F.IsMonomialFrame) (j : Fin F.residueTrdeg) : ‖F.residueCoord j‖ = 1 := by
  have := hF.residueCoord_algIndep (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
  simpa using this

theorem residueCoord_ne_zero (hF : F.IsMonomialFrame) (j : Fin F.residueTrdeg) : F.residueCoord j ≠ 0 := by
  intro h; have := Foliation.Curves.Local.ThickTowers.norm_residueCoord_eq_one hF j; rw [h, norm_zero] at this; exact zero_ne_one this

theorem derivation_eq_sum_on_frameFieldAlgClosure (hF : F.IsMonomialFrame) (θx : Fin F.valueRank → Derivation k Ω Ω) (θt : Fin F.residueTrdeg → Derivation k Ω Ω)
    (hxx : ∀ l l', θx l (F.valueCoord l') = if l = l' then F.valueCoord l else 0) (hxt : ∀ l j, θx l (F.residueCoord j) = 0)
    (htx : ∀ j l, θt j (F.valueCoord l) = 0) (htt : ∀ j j', θt j (F.residueCoord j') = if j = j' then 1 else 0)
    (D : Derivation k Ω Ω) :
    ∀ z ∈ frameFieldAlgClosure F, D z = ∑ l, D (F.valueCoord l) / F.valueCoord l * θx l z + ∑ j, D (F.residueCoord j) * θt j z := by
  set Θ := D - (∑ l, (D (F.valueCoord l) / F.valueCoord l) • θx l + ∑ j, D (F.residueCoord j) • θt j) with hΘ
  have happ : ∀ z, Θ z = D z - (∑ l, D (F.valueCoord l) / F.valueCoord l * θx l z + ∑ j, D (F.residueCoord j) * θt j z) := by
    intro z
    simp only [Θ, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_add, Pi.add_apply,
      Foliation.Curves.Local.ThickTowers.derivation_sum_smul_apply]
  have hx0 : ∀ l', Θ (F.valueCoord l') = 0 := by
    intro l'
    rw [happ]
    simp only [hxx, htx, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [div_mul_cancel₀ _ (hF.valueCoord_ne_zero l'), sub_self]
  have ht0 : ∀ j', Θ (F.residueCoord j') = 0 := by
    intro j'
    rw [happ]
    simp [hxt, htt]
  intro z hz
  have := Foliation.Curves.Local.ThickTowers.derivation_vanishes_on_frameFieldAlgClosure F Θ hx0 ht0 z hz
  rwa [happ, sub_eq_zero] at this

theorem derivationOrderOn_frameFieldAlgClosure_eq_min [CharZero k] (hset : IsCompletedAlgClosureSetup K) (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (D : Derivation k Ω Ω) :
    derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) = min (⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l)) (⨅ j, addVal (D (F.residueCoord j))) := by
  apply le_antisymm
  · refine le_min (le_iInf fun l => ?_) (le_iInf fun j => ?_)
    · have hx0 := hF.valueCoord_ne_zero l
      refine (Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (le_relAlgClosure _ (x_mem_frameField l)) hx0).trans (le_of_eq ?_)
      rw [div_eq_mul_inv, nu_mul', nu_inv' hx0, sub_eq_add_neg]
    · have ht0 := Foliation.Curves.Local.ThickTowers.residueCoord_ne_zero hF j
      refine (Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (le_relAlgClosure _ (t_mem_frameField j)) ht0).trans (le_of_eq ?_)
      rw [Foliation.Curves.Local.ThickTowers.nu_eq_neg_log_norm ht0, Foliation.Curves.Local.ThickTowers.norm_residueCoord_eq_one hF j, Real.log_one, neg_zero, EReal.coe_zero, sub_zero]
  · by_contra hlt'
    have hlt := not_le.mp hlt'
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have ha : ∀ l, ‖D (F.valueCoord l) / F.valueCoord l‖ ≤ Real.exp (-c) := fun l =>
      Foliation.Curves.Local.ThickTowers.coe_le_nu_iff_norm_le.mp (hc2.le.trans ((min_le_left _ _).trans (iInf_le _ l)))
    have hb : ∀ j, ‖D (F.residueCoord j)‖ ≤ Real.exp (-c) := fun j =>
      Foliation.Curves.Local.ThickTowers.coe_le_nu_iff_norm_le.mp (hc2.le.trans ((min_le_right _ _).trans (iInf_le _ j)))
    have hbd : Foliation.Curves.Local.ThickTowers.DerivationOrderGeOn (⇑D) (frameFieldAlgClosure F : Set Ω) c := by
      intro h hh
      by_cases h0 : h = 0
      · subst h0; simp
      obtain ⟨T, hT⟩ := Foliation.Curves.Local.ThickTowers.exists_isMaximalThick hL15
      have hhJ : h ∈ T.stageField F T.numBlocks := (hB.2.2.2.1 T hT.1 0 T.numBlocks (Nat.zero_le _)).1 hh
      obtain ⟨R, hR, hmu⟩ := Foliation.Curves.Local.ThickTowers.exists_chart_monoUnit hF hD1 hB hL8 hT.1 hhJ h0
      have hmon : ∀ e, ‖Foliation.Curves.Local.ThickTowers.basisDerivationExtension R e h‖ ≤ ‖h‖ := fun e => by
        rw [(Foliation.Curves.Local.ThickTowers.basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT R e).2 ⟨h, hhJ⟩]
        exact Foliation.Curves.Local.ThickTowers.norm_basisDerivation_le_of_monoUnit hL7 hL10 hL14 hT.1 R hR e ⟨h, hhJ⟩ h0 hmu
      have hxdx : ∀ l, ‖Foliation.Curves.Local.ThickTowers.natLogDerivXComb hF R l h‖ ≤ ‖h‖ := fun l => by
        unfold Foliation.Curves.Local.ThickTowers.natLogDerivXComb
        rw [Foliation.Curves.Local.ThickTowers.derivation_sum_smul_apply]
        refine Foliation.Curves.Local.ThickTowers.norm_sum_le_of_forall_norm_le _ _ (norm_nonneg _) fun m _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Foliation.Curves.Local.ThickTowers.norm_ratCast_le hset _)).trans (hmon _)
      have hform := Foliation.Curves.Local.ThickTowers.derivation_eq_sum_on_frameFieldAlgClosure hF (Foliation.Curves.Local.ThickTowers.natLogDerivXComb hF R) (fun j => Foliation.Curves.Local.ThickTowers.basisDerivationExtension R (.inr (.inl j)))
        (Foliation.Curves.Local.ThickTowers.natLogDerivXComb_x hF hL10 hL15 hB hT R hR) (Foliation.Curves.Local.ThickTowers.natLogDerivXComb_t hF hL10 hL15 hB hT R hR)
        (fun j l => Foliation.Curves.Local.ThickTowers.basisDerivationExtension_t_x hF hL10 hL15 hB hT R hR j l)
        (fun j j' => by
          show Foliation.Curves.Local.ThickTowers.basisDerivationExtension R (.inr (.inl j)) (R.coord (.inr (.inl j'))) = _
          rw [Foliation.Curves.Local.ThickTowers.basisDerivationExtension_coord hL10 hL15 hB hT R hR]
          by_cases hjj : j = j'
          · subst hjj; simp [Foliation.Curves.Local.ThickTowers.chartNormalizer]
          · rw [if_neg (by simpa using hjj), if_neg hjj])
        D h hh
      have hC : 0 ≤ Real.exp (-c) * ‖h‖ := by positivity
      rw [hform]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine Foliation.Curves.Local.ThickTowers.norm_sum_le_of_forall_norm_le _ _ hC fun l _ => ?_
        rw [norm_mul]; exact mul_le_mul (ha l) (hxdx l) (norm_nonneg _) (Real.exp_pos _).le
      · refine Foliation.Curves.Local.ThickTowers.norm_sum_le_of_forall_norm_le _ _ hC fun j _ => ?_
        rw [norm_mul]; exact mul_le_mul (hb j) (hmon _) (norm_nonneg _) (Real.exp_pos _).le
    have := (Foliation.Curves.Local.ThickTowers.coe_le_derivationOrderOn_iff_derivationOrderGeOn (map_zero D)).mpr hbd
    exact absurd (lt_of_le_of_lt this hc1) (lt_irrefl _)

theorem derivationOrderOn_le_of_le {L L' : IntermediateField k Ω} (hLL : L ≤ L') (θ : Ω → Ω) :
    derivationOrderOn L' (fun z => θ z) ≤ derivationOrderOn L (fun z => θ z) := by
  unfold derivationOrderOn
  refine le_iInf₂ fun z hz => ?_
  refine iInf₂_le_of_le ⟨z, hLL z.2⟩ ?_ le_rfl
  intro e; apply hz; have := congrArg Subtype.val e; exact Subtype.ext (by simpa using this)

theorem derivationOrder_le_derivationOrderOn (θ : Derivation k Ω Ω) (L : IntermediateField k Ω) :
    derivationOrder θ ≤ derivationOrderOn L (fun z => θ z) := by
  unfold derivationOrder derivationOrderOn
  refine le_iInf₂ fun z hz => ?_
  refine iInf₂_le_of_le (z : Ω) ?_ le_rfl
  intro e; apply hz; exact Subtype.ext (by simpa using e)

theorem derivationOrderOn_le_and_derivationOrder_le_derivationOrderOn (D : Derivation k Ω Ω) {L L' : IntermediateField k Ω} (hLL : L ≤ L') :
    derivationOrderOn L' (fun z => D z) ≤ derivationOrderOn L (fun z => D z) ∧ derivationOrder D ≤ derivationOrderOn L' (fun z => D z) :=
  ⟨Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_le hLL _, Foliation.Curves.Local.ThickTowers.derivationOrder_le_derivationOrderOn D L'⟩

theorem derivationOrderOn_stageField_numBlocks_eq_derivationOrder (hL15 : MaxThickTowerDerivationStructure K F) {T : BlockTower Ω} (hT : T.IsMaximalThick F) (D : Derivation k Ω Ω)
    (hD : D ∈ boundedDerivations k Ω) : derivationOrderOn (T.stageField F T.numBlocks) (fun z => D z) = derivationOrder D :=
  ((hL15.2.2.1 T hT).2 D hD).symm

theorem mem_henselizationField_of_norm_sub_lt_one (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) (hB : TowerFieldsBasicFacts K F) {a abar : Ω}
    (ha : a ∈ completionIn K) (habar : abar ∈ residueCoordAlgClosure F) (hlt : ‖a - abar‖ < 1) : abar ∈ henselizationField K := by
  have hKa : abar ∈ algClosureInCompletion K := hB.2.2.1 (hB.2.1 habar)
  refine ⟨hKa, fun σ hσ => ?_⟩
  have haG : a ∈ fixedByDecompositionGroup K := by rw [hL2.2.1]; exact ha
  obtain ⟨b, hb1, hb2⟩ := haG σ hσ 1 one_pos
  set A : algClosureInCompletion K := ⟨abar, hKa⟩
  have hAb : ‖(A : Ω) - (b : Ω)‖ < 1 := by
    have : (A : Ω) - b = (abar - a) + (a - b) := by simp [A]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rw [norm_sub_rev]; exact hlt) hb1)
  have hσAb : ‖((σ A : algClosureInCompletion K) : Ω) - ((σ b : algClosureInCompletion K) : Ω)‖ < 1 := by
    have h1 := hσ.2 (A - b)
    rw [map_sub] at h1
    simpa using h1 ▸ hAb
  have hdiff : ‖((σ A : algClosureInCompletion K) : Ω) - abar‖ < 1 := by
    have : ((σ A : algClosureInCompletion K) : Ω) - abar = (((σ A : algClosureInCompletion K) : Ω) - ((σ b : algClosureInCompletion K) : Ω)) +
        ((((σ b : algClosureInCompletion K) : Ω) - a) + (a - abar)) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hσAb ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rw [norm_sub_rev]; exact hb2) hlt)
  have hmem : ((σ A : algClosureInCompletion K) : Ω) - abar ∈ residueCoordAlgClosure F :=
    sub_mem ((hL1.2.2.2.2.2 σ hσ).2.2 A habar) habar
  have hzero : ((σ A : algClosureInCompletion K) : Ω) - abar = 0 := by
    by_contra hne
    exact absurd (hL1.1 _ hmem hne) (ne_of_lt hdiff)
  exact Subtype.ext (sub_eq_zero.mp hzero)

theorem div_mem_completionIn {a b : Ω} (ha : a ∈ completionIn K) (hb : b ∈ completionIn K) : a / b ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).div_mem ha hb

theorem mem_completionIn_of_mem {a : Ω} (ha : a ∈ K) : a ∈ completionIn K := subset_closure ha

theorem iInf_pos_of_forall_pos {ι : Type*} [Finite ι] (f : ι → EReal) (h : ∀ i, 0 < f i) : 0 < ⨅ i, f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iInf_of_empty]; exact EReal.zero_lt_top
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := f)
    rw [← hi]; exact h i

theorem residues_mem_henselizationField_and_exists_ne_zero (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) (hB : TowerFieldsBasicFacts K F) (hF : F.IsMonomialFrame)
    (D : Derivation k Ω Ω) (hDK : ∀ h ∈ completionIn K, D h ∈ completionIn K) (abar : Fin F.valueRank → Ω)
    (bbar : Fin F.residueTrdeg → Ω) (hab : ∀ l, abar l ∈ residueCoordAlgClosure F ∧ 0 < addVal (D (F.valueCoord l) / F.valueCoord l - abar l))
    (hbb : ∀ j, bbar j ∈ residueCoordAlgClosure F ∧ 0 < addVal (D (F.residueCoord j) - bbar j)) :
    (∀ l, abar l ∈ residueCoordAlgClosure F ∧ abar l ∈ henselizationField K) ∧ (∀ j, bbar j ∈ residueCoordAlgClosure F ∧ bbar j ∈ henselizationField K) ∧
      (min (⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l)) (⨅ j, addVal (D (F.residueCoord j))) = 0 →
        (∃ l, abar l ≠ 0) ∨ ∃ j, bbar j ≠ 0) := by
  have hpos : ∀ {z : Ω}, 0 < addVal z → ‖z‖ < 1 := fun {z} h => by
    have := Foliation.Curves.Local.ThickTowers.coe_lt_nu_iff_norm_lt.mp (show ((0 : ℝ) : EReal) < addVal z from h)
    simpa using this
  refine ⟨fun l => ⟨(hab l).1, ?_⟩, fun j => ⟨(hbb j).1, ?_⟩, fun h0 => ?_⟩
  · refine Foliation.Curves.Local.ThickTowers.mem_henselizationField_of_norm_sub_lt_one hL1 hL2 hB ?_ (hab l).1 (hpos (hab l).2)
    exact Foliation.Curves.Local.ThickTowers.div_mem_completionIn (hDK _ (Foliation.Curves.Local.ThickTowers.mem_completionIn_of_mem (hF.valueCoord_mem l))) (Foliation.Curves.Local.ThickTowers.mem_completionIn_of_mem (hF.valueCoord_mem l))
  · exact Foliation.Curves.Local.ThickTowers.mem_henselizationField_of_norm_sub_lt_one hL1 hL2 hB (hDK _ (Foliation.Curves.Local.ThickTowers.mem_completionIn_of_mem (hF.residueCoord_mem j))) (hbb j).1 (hpos (hbb j).2)
  · by_contra hall
    simp only [not_or, not_exists, not_not] at hall
    have h1 : 0 < ⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l) := Foliation.Curves.Local.ThickTowers.iInf_pos_of_forall_pos _ fun l => by
      have := (hab l).2; rwa [hall.1 l, sub_zero] at this
    have h2 : 0 < ⨅ j, addVal (D (F.residueCoord j)) := Foliation.Curves.Local.ThickTowers.iInf_pos_of_forall_pos _ fun j => by
      have := (hbb j).2; rwa [hall.2 j, sub_zero] at this
    exact absurd h0 (ne_of_gt (lt_min h1 h2))

theorem relAlgClosure_stageField (T : BlockTower Ω) (j : ℕ) : relAlgClosure (T.stageField F j) = T.stageField F j := by
  cases j with
  | zero => exact relAlgClosure_relAlgClosure _
  | succ j =>
    by_cases hj : j < T.numBlocks
    · rw [BlockTower.L_succ_of_lt T F hj]; exact relAlgClosure_relAlgClosure _
    · rw [BlockTower.L_succ_of_not_lt T F hj]; exact Foliation.Curves.Local.ThickTowers.relAlgClosure_stageField T j

theorem exists_snoc_isThick_of_derivationOrder_lt (hL15 : MaxThickTowerDerivationStructure K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (hTh : T.IsThick F)
    (D : Derivation k Ω Ω) (hD : D ∈ boundedDerivations k Ω) (hgt : derivationOrder D < derivationOrderOn (T.stageField F T.numBlocks) (fun z => D z)) :
    ∃ w ∈ K, breadth (T.stageField F T.numBlocks) w ≠ ⊤ ∧ (T.snoc (fun _ : Fin 1 => w)).IsBlockTower F ∧
      (T.snoc (fun _ : Fin 1 => w)).IsThick F := by
  by_cases hall : ∀ z ∈ K, breadth (T.stageField F T.numBlocks) z = ⊤
  · exact absurd (Foliation.Curves.Local.ThickTowers.derivationOrderOn_stageField_numBlocks_eq_derivationOrder hL15 ⟨hT, hTh, hall⟩ D hD) (ne_of_gt hgt)
  push Not at hall
  obtain ⟨w, hwK, hw⟩ := hall
  set L := T.stageField F T.numBlocks
  have hwL : w ∉ L := by
    intro h
    apply hw
    refine eq_top_iff.mpr ?_
    have : addVal (w - ((⟨w, h⟩ : L) : Ω)) ≤ breadth L w := by
      unfold breadth; exact le_iSup (fun b : L => addVal (w - (b : Ω))) ⟨w, h⟩
    simpa [Foliation.Curves.Local.ThickTowers.nu_zero_eq_top] using this
  have htr : Transcendental L w := by
    intro halg
    apply hwL
    have : w ∈ relAlgClosure L := (mem_relAlgClosure_iff L w).mpr halg.isIntegral
    rwa [Foliation.Curves.Local.ThickTowers.relAlgClosure_stageField] at this
  have hblock : IsBreadthBlock K L (fun _ : Fin 1 => w) := by
    refine ⟨Nat.one_pos, fun _ => K_le_Ka K hwK,
      (algebraicIndependent_unique_type_iff).mpr htr, fun t => ?_⟩
    have hempty : (fun _ : Fin 1 => w) '' {s | s < t} = ∅ := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, -⟩; exact absurd hs (by omega)
    rw [hempty]
    unfold relAlgClosureAdjoin
    rw [Set.union_empty, IntermediateField.adjoin_self, Foliation.Curves.Local.ThickTowers.relAlgClosure_stageField]
  refine ⟨w, hwK, hw, (BlockTower.isTower_snoc_iff _ _ F).mpr ⟨hT, hblock⟩, fun p => ?_⟩
  rcases BlockTower.snoc_idx_cases _ _ p with ⟨p', rfl⟩ | ⟨t, rfl⟩
  · rw [BlockTower.b_castSuccIdx]; exact hTh p'
  · rw [BlockTower.b_lastIdx]; exact hw

theorem numElems_le_numElems_of_isMaximalThick (hL15 : MaxThickTowerDerivationStructure K F) {T T' : BlockTower Ω} (hT : T.IsBlockTower F) (hTh : T.IsThick F)
    (hT' : T'.IsMaximalThick F) : T.numElems ≤ T'.numElems := by
  obtain ⟨-, h⟩ := hL15.2.2.2.2.1 T T' hT hTh hT' T.numBlocks le_rfl
  have hc : Fintype.card {p : T.Index // p.1.val < T.numBlocks} = Fintype.card T.Index :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun p => p.1.isLt)
  unfold BlockTower.numElems at h ⊢
  omega

theorem numElems_eq_numBlocks_of_blockLen_eq_one {T : BlockTower Ω} (hq : ∀ b, T.blockLen b = 1) : T.numElems = T.numBlocks := by
  unfold BlockTower.numElems BlockTower.Index
  rw [Fintype.card_sigma]
  simp [hq]

def IsThickSingletonTowerWithOrderGap (D : Derivation k Ω Ω) (T : BlockTower Ω) : Prop :=
  T.IsBlockTower F ∧ T.IsThick F ∧ (∀ b, T.blockLen b = 1) ∧ (∀ p, T.elemAt p ∈ K) ∧
    ∀ m < T.numBlocks, derivationOrder D < derivationOrderOn (T.stageField F m) (fun z => D z)

theorem exists_isThickSingletonTowerWithOrderGap_derivationOrderOn_eq (hL15 : MaxThickTowerDerivationStructure K F) (D : Derivation k Ω Ω) (hD : D ∈ boundedDerivations k Ω) :
    ∃ T : BlockTower Ω, Foliation.Curves.Local.ThickTowers.IsThickSingletonTowerWithOrderGap (F := F) D T ∧ derivationOrderOn (T.stageField F T.numBlocks) (fun z => D z) = derivationOrder D ∧
      ∀ T' : BlockTower Ω, T'.IsMaximalThick F → T.numBlocks ≤ T'.numElems := by
  obtain ⟨T0, hT0⟩ := Foliation.Curves.Local.ThickTowers.exists_isMaximalThick hL15
  have hbound : ∀ T : BlockTower Ω, Foliation.Curves.Local.ThickTowers.IsThickSingletonTowerWithOrderGap (F := F) D T → T.numBlocks ≤ T0.numElems := fun T hT => by
    have := Foliation.Curves.Local.ThickTowers.numElems_le_numElems_of_isMaximalThick hL15 hT.1 hT.2.1 hT0
    rwa [Foliation.Curves.Local.ThickTowers.numElems_eq_numBlocks_of_blockLen_eq_one hT.2.2.1] at this
  have key : ∀ n : ℕ, ∃ T : BlockTower Ω, Foliation.Curves.Local.ThickTowers.IsThickSingletonTowerWithOrderGap (F := F) D T ∧
      (n ≤ T.numBlocks ∨ derivationOrderOn (T.stageField F T.numBlocks) (fun z => D z) = derivationOrder D) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨0, fun j => j.elim0, fun j => j.elim0⟩, ⟨fun j => j.elim0, fun p => p.1.elim0,
        fun b => b.elim0, fun p => p.1.elim0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩, Or.inl le_rfl⟩
    | succ n ih =>
      obtain ⟨T, hT, hn | heq⟩ := ih
      · by_cases heq : derivationOrderOn (T.stageField F T.numBlocks) (fun z => D z) = derivationOrder D
        · exact ⟨T, hT, Or.inr heq⟩
        have hgt : derivationOrder D < derivationOrderOn (T.stageField F T.numBlocks) (fun z => D z) :=
          lt_of_le_of_ne (Foliation.Curves.Local.ThickTowers.derivationOrder_le_derivationOrderOn D _) (Ne.symm heq)
        obtain ⟨w, hwK, -, hTw, hThw⟩ := Foliation.Curves.Local.ThickTowers.exists_snoc_isThick_of_derivationOrder_lt hL15 hT.1 hT.2.1 D hD hgt
        refine ⟨T.snoc (fun _ : Fin 1 => w), ⟨hTw, hThw, fun b => ?_, fun p => ?_, fun m hm => ?_⟩,
          Or.inl (by simp; omega)⟩
        · induction b using Fin.lastCases with
          | last => exact BlockTower.snoc_q_last _ _
          | cast j => rw [BlockTower.snoc_q_castSucc]; exact hT.2.2.1 j
        · rcases BlockTower.snoc_idx_cases _ _ p with ⟨p', rfl⟩ | ⟨t, rfl⟩
          · rw [BlockTower.yy_castSuccIdx]; exact hT.2.2.2.1 p'
          · rw [BlockTower.yy_lastIdx]; exact hwK
        · have hm' : m ≤ T.numBlocks := by simp at hm; omega
          rw [BlockTower.L_snoc_of_le _ _ F m hm']
          rcases Nat.lt_or_ge m T.numBlocks with h | h
          · exact hT.2.2.2.2 m h
          · have : m = T.numBlocks := le_antisymm hm' h
            subst this; exact hgt
      · exact ⟨T, hT, Or.inr heq⟩
  obtain ⟨T, hT, hc | heq⟩ := key (T0.numElems + 1)
  · exact absurd (hbound T hT) (by omega)
  · exact ⟨T, hT, heq, fun T' hT' => by
      have := Foliation.Curves.Local.ThickTowers.numElems_le_numElems_of_isMaximalThick hL15 hT.1 hT.2.1 hT'
      rwa [Foliation.Curves.Local.ThickTowers.numElems_eq_numBlocks_of_blockLen_eq_one hT.2.2.1] at this⟩

theorem exists_residues_of_nonneg_derivationOrderOn (hL1 : MonomialExpansionFacts K F) (hF : F.IsMonomialFrame) (D : Derivation k Ω Ω)
    (h0 : (0 : EReal) ≤ derivationOrderOn (frameFieldAlgClosure F) (fun z => D z)) :
    ∃ abar : Fin F.valueRank → Ω, ∃ bbar : Fin F.residueTrdeg → Ω, ∃ τ : ℝ, 0 < τ ∧
      (∀ l, abar l ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l - abar l)) ∧
      (∀ j, bbar j ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.residueCoord j) - bbar j)) := by
  have hres : ∀ z : Ω, (0 : EReal) ≤ addVal z → ∃ c ∈ residueCoordAlgClosure F, 0 < addVal (z - c) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      have := Foliation.Curves.Local.ThickTowers.coe_le_nu_iff_norm_le.mp (show ((0 : ℝ) : EReal) ≤ addVal z from hz); simpa using this
    obtain ⟨c, hc, hlt⟩ := hL1.2.1 z hz1
    refine ⟨c, hc, ?_⟩
    have := Foliation.Curves.Local.ThickTowers.coe_lt_nu_iff_norm_lt.mpr (show ‖z - c‖ < Real.exp (-(0 : ℝ)) by simpa using hlt)
    simpa using this
  have hxa : ∀ l, (0 : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l) := fun l => by
    have hx0 := hF.valueCoord_ne_zero l
    refine h0.trans ((Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (le_relAlgClosure _ (x_mem_frameField l)) hx0).trans (le_of_eq ?_))
    rw [div_eq_mul_inv, nu_mul', nu_inv' hx0, sub_eq_add_neg]
  have htb : ∀ j, (0 : EReal) ≤ addVal (D (F.residueCoord j)) := fun j => by
    have ht0 := Foliation.Curves.Local.ThickTowers.residueCoord_ne_zero hF j
    refine h0.trans ((Foliation.Curves.Local.ThickTowers.derivationOrderOn_le_of_mem (le_relAlgClosure _ (t_mem_frameField j)) ht0).trans (le_of_eq ?_))
    rw [Foliation.Curves.Local.ThickTowers.nu_eq_neg_log_norm ht0, Foliation.Curves.Local.ThickTowers.norm_residueCoord_eq_one hF j, Real.log_one, neg_zero, EReal.coe_zero, sub_zero]
  choose abar habar habarpos using fun l => hres _ (hxa l)
  choose bbar hbbar hbbarpos using fun j => hres _ (htb j)
  have hpos : 0 < min (⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l - abar l)) (⨅ j, addVal (D (F.residueCoord j) - bbar j)) :=
    lt_min (Foliation.Curves.Local.ThickTowers.iInf_pos_of_forall_pos _ habarpos) (Foliation.Curves.Local.ThickTowers.iInf_pos_of_forall_pos _ hbbarpos)
  obtain ⟨τ, hτ0, hτ⟩ := EReal.lt_iff_exists_real_btwn.mp hpos
  refine ⟨abar, bbar, τ, EReal.coe_pos.mp hτ0, fun l => ⟨habar l, ?_⟩, fun j => ⟨hbbar j, ?_⟩⟩
  · exact hτ.le.trans ((min_le_left _ _).trans (iInf_le _ l))
  · exact hτ.le.trans ((min_le_right _ _).trans (iInf_le _ j))

end Foliation.Curves.Local.ThickTowers

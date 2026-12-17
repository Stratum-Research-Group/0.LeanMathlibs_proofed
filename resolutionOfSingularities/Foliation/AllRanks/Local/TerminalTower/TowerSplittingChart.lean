import Foliation.AllRanks.Local.TerminalTower.TowerBlockConditions
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExists
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem nu_pos_of_norm_lt_one {a : Ω} (h : ‖a‖ < 1) : 0 < addVal a := by
  by_cases ha : a = 0
  · simp [addVal, ha]
  · rw [nu_eq_neg_log_norm ha]
    have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
    exact EReal.coe_pos.mpr (by have := Real.log_neg h0 h; linarith)

theorem exists_pos_le_one_le_of_finite {ι : Type*} [Fintype ι] (e : ι → EReal) (h : ∀ i, 0 < e i) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ i, (τ : EReal) ≤ e i := by
  classical
  have : ∀ i, ∃ r : ℝ, 0 < r ∧ (r : EReal) ≤ e i := fun i => by
    obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (h i)
    exact ⟨r, EReal.coe_pos.mp h1, h2.le⟩
  choose r hr0 hre using this
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    refine ⟨min 1 (r i0), lt_min one_pos (hr0 i0), min_le_left _ _, fun i => le_trans ?_ (hre i)⟩
    exact EReal.coe_le_coe_iff.mpr (le_trans (min_le_right _ _) (hi0 i (Finset.mem_univ _)))

variable {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ} {D0 : Fin ρ → Derivation k Ω Ω}
  {abar : Fin ρ → Fin F.valueRank → Ω} {bbar : Fin ρ → Fin F.residueTrdeg → Ω}

theorem exists_uniform_tau (hT : Statement.RescaledDerivationData F ρ gam D0 abar bbar) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      (∀ i l, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l)) ∧
      (∀ i q, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q)) := by
  obtain ⟨τ, h0, h1, h⟩ := exists_pos_le_one_le_of_finite (ι := (Fin ρ × Fin F.valueRank) ⊕ (Fin ρ × Fin F.residueTrdeg))
    (Sum.elim (fun p => addVal (F.valuePow (gam p.1) * D0 p.1 (F.valueCoord p.2) / F.valueCoord p.2 - abar p.1 p.2))
      (fun p => addVal (F.valuePow (gam p.1) * D0 p.1 (F.residueCoord p.2) - bbar p.1 p.2)))
    (by
      rintro (⟨i, l⟩ | ⟨i, q⟩)
      · exact nu_pos_of_norm_lt_one (hT.logDerivResidue_spec i l).2
      · exact nu_pos_of_norm_lt_one (hT.derivResidue_spec i q).2)
  exact ⟨τ, h0, h1, fun i l => h (.inl (i, l)), fun i q => h (.inr (i, q))⟩

theorem exists_splitting_chart (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tn : BlockTower Ω, Tn.IsMaximalThick F ∧ (∀ p, Tn.elemAt p ∈ K) ∧
      ∃ cn : TowerChart F Tn, cn.IsTowerChart ∧ cn.totalGap < (ε : EReal) ∧ ∀ p, cn.center p ∈ henselizationField K := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  obtain ⟨Tn, h1, h2, -, -, h5⟩ := Curves.Local.ThickTowers.exists_splitting_chart hStd.2 hO.valueGroup_facts hO.tower_basic_facts hO.breadth_facts hCF.exists_chart_meeting_requirements hO.maxThickTower_facts
    (T0 := emptyTower) (emptyTower_isTower F) (emptyTower_thick F) (fun b => Fin.elim0 b) (fun p => Fin.elim0 p.1) hε
  exact ⟨Tn, h1, h2, h5⟩

theorem splitting_properties (hStd : IsStandardFramedSetup K F) (hCF : ChartFacts K F) (hO : DifferentialFormFacts K F)
    (hT : Statement.RescaledDerivationData F ρ gam D0 abar bbar) {Tn : BlockTower Ω} (hTn : Tn.IsMaximalThick F) (cn : TowerChart F Tn)
    (hcn : cn.IsTowerChart) {τ : ℝ} (hτ : 0 < τ) (hη : cn.totalGap < ((τ / 4 : ℝ) : EReal))
    (hres_a : ∀ i l, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l))
    (hres_b : ∀ i q, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q)) (i : Fin ρ) :
    splitDerivationNoTie cn (abar i) (bbar i) (F.valuePow (gam i) • D0 i) ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧
      (∀ a ∈ frameFieldAlgClosure F, splitDerivationNoTie cn (abar i) (bbar i) (F.valuePow (gam i) • D0 i) a ∈ frameFieldAlgClosure F) ∧
      (0 : EReal) ≤ derivationOrder (splitDerivationNoTie cn (abar i) (bbar i) (F.valuePow (gam i) • D0 i)) := by
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  have hF : F.IsMonomialFrame := hStd.2
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  set η : ℝ := cn.totalGap.toReal with hηdef
  have hη' : cn.totalGap = (η : EReal) := (EReal.coe_toReal (ne_top_of_lt hη) (eta_ne_bot cn)).symm
  have hηlt : η < τ / 4 := by rw [hη'] at hη; exact EReal.coe_lt_coe_iff.mp hη
  rw [splitDerivationNoTie_eq_splitDerivationBase_ofChart hF hCF.logDerivations_free hO.maxThickTower_facts hO.tower_basic_facts hTn cn hcn hset hCF.monomial_phi_bounds η hη']
  set nf := BaseDualFrame.ofChart hF hCF.logDerivations_free hO.maxThickTower_facts hO.tower_basic_facts hTn cn hcn hset hCF.monomial_phi_bounds η hη' with hnf
  have hnfη : nf.η = η := rfl
  set E : Derivation k Ω Ω := F.valuePow (gam i) • D0 i with hE
  set ab : Fin F.valueRank ⊕ Fin F.residueTrdeg → Ω := Sum.elim (abar i) (bbar i) with hab
  have hco : ∀ p, ‖E (nf.ξ p) / nf.normalizer p - ab p‖ ≤ Real.exp (-τ) := by
    intro p
    rw [nf.ξ_eq, nf.normalizer_eq]
    rcases p with l | q
    · have := coe_le_nu_iff_norm_le.mp (hres_a i l)
      simpa [E, ab, Derivation.smul_apply, smul_eq_mul] using this
    · have := coe_le_nu_iff_norm_le.mp (hres_b i q)
      simpa [E, ab, Derivation.smul_apply, smul_eq_mul] using this
  have hlow : DerivationOrderGeOn (lowComponentBase nf ab E) Set.univ (τ - η) :=
    derivationOrderGeOn_frameCombination nf.toDualDerivationFrame Finset.univ _ (fun p _ => hco p)
  have hE0 : DerivationOrderGeOn E Set.univ 0 := coe_le_phi_iff_derivationOrderGeOn.mp (by rw [EReal.coe_zero]; exact hT.phi_rescaled_nonneg i)
  have hsp : DerivationOrderGeOn (splitDerivationBase nf ab E) Set.univ 0 :=
    (hE0.sub_of_same_bound (hlow.mono (by linarith))).congr fun x _ => by simp [splitDerivationBase]
  have hphi : (0 : EReal) ≤ derivationOrder (splitDerivationBase nf ab E) := by
    have := coe_le_phi_iff_derivationOrderGeOn.mpr hsp; rwa [EReal.coe_zero] at this
  refine ⟨mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, by rw [EReal.coe_zero]; exact hphi⟩, ?_, hphi⟩
  refine derivation_mapsTo_frameFieldAlgClosure_of_residues ab (fun p => ?_) _ (fun p => ?_)
  · rcases p with l | q
    · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hT.logDerivResidue_spec i l).1
    · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hT.derivResidue_spec i q).1
  · have := splitDerivationBase_coord (abar := ab) nf E p
    rwa [nf.ξ_eq, nf.normalizer_eq] at this

def splittingDatumOf (F : MonomialFrame K) (Dp : Derivation k Ω Ω) (τ : ℝ) : SplittingDatum K := ⟨frameFieldAlgClosure F, Dp, τ / 2⟩

theorem isStandard_splittingDatumOf (hStd : IsStandardFramedSetup K F) (hO : DifferentialFormFacts K F) {Dp : Derivation k Ω Ω} (hDD : Dp ∈ Curves.Local.Derivations.boundedDerivations k Ω)
    (hDL : ∀ a ∈ frameFieldAlgClosure F, Dp a ∈ frameFieldAlgClosure F) (hphi : (0 : EReal) ≤ derivationOrder Dp) {τ : ℝ} (hτ : 0 < τ) :
    (splittingDatumOf F Dp τ).IsStandard F :=
  ⟨hStd, hO, ⟨emptyTower, emptyTower_isTower F, emptyTower_thick F, rfl⟩, ⟨frameField F, frameField_le_K hStd.2, rfl⟩, hDD, hDL, hphi,
    half_pos hτ⟩

end

end Foliation.AllRanks.Local.TerminalTower

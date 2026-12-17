import Foliation.AllRanks.Local.TerminalTower.SplittingStepLemmas

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sharpSplittingEstimates_of_perturbation (K : IntermediateField k Ω) (F : MonomialFrame K)
    (hL7c : ∀ S : SplittingDatum K, LieNextBoundPerturbation F S) : SharpSplittingEstimates K F := by
  intro hStd ρ gam D0 abar bbar hTD A hHS R0 hR0 η₀ hη hηlt i Dsh hDsh
  have := charZero_of_std hStd
  have : CharZero k := hStd.1.1
  have hset : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hF : F.IsMonomialFrame := hStd.2
  have hB := towerFieldsBasicFacts K F hStd
  have hCF := chartFacts_of_std K F hStd
  have hO := omegaFacts_of_std K F hStd
  have hL10 := hCF.logDerivations_free
  have hL14 := hCF.monomial_phi_bounds
  have hL15 := hO.maxThickTower_facts
  have hτ := A.hτ

  obtain ⟨hmu, heps, hmuτ, -, -, hm6, he7⟩ := minMu_minEps_bounds (fun b : Fin A.tower.numBlocks => A.μ b)
    (fun b : Fin A.tower.numBlocks => A.ε b) A.τ (A.τ / 2) A.hτ rfl (fun b => A.μ_pos b) (fun b => A.ε_pos b)

  obtain ⟨h0, hgap⟩ := gap_le_eta hStd A.maxThick R0 hR0 hη
  obtain ⟨-, hτ4, hε, -, -, -⟩ := eta_bounds_of_lt_min_eps_mu_div_ten A.τ A.muMin A.epsMin η₀ hmuτ h0 hηlt

  obtain ⟨D, hDdef⟩ : ∃ D : Derivation k Ω Ω, D = F.valuePow (gam i) • D0 i := ⟨_, rfl⟩
  have hD0 : ((0 : ℝ) : EReal) ≤ derivationOrder D := by rw [EReal.coe_zero, hDdef]; exact hTD.phi_rescaled_nonneg i
  have hDDD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω := mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, hD0⟩

  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ ∀ a : A.topField, θ a = (Dsh a : Ω) :=
    ((hL15.2.2.1 A.tower A.maxThick).1 ((Algebra.linearMap A.topField Ω).compDer Dsh)).exists
  have hspec : A.extendDerivation Dsh ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ ∀ a : A.topField, A.extendDerivation Dsh a = (Dsh a : Ω) := by
    unfold TerminalTowerSystem.extendDerivation; rw [dif_pos hex]; exact hex.choose_spec
  obtain ⟨E, hEdef⟩ : ∃ E : Derivation k Ω Ω, E = A.extendDerivation Dsh := ⟨_, rfl⟩
  rw [← hEdef] at hspec
  have hphiE : derivationOrder (D - E) = derivationOrderOn A.topField (fun h => F.valuePow (gam i) * D0 i h - (Dsh h : Ω)) := by
    rw [(hL15.2.2.1 A.tower A.maxThick).2 _ (sub_mem hDDD hspec.1)]
    congr 1; funext a
    rw [Derivation.sub_apply, hspec.2 a, hDdef, Derivation.smul_apply, smul_eq_mul]
  have hDE1 : ((A.τ + 1 : ℝ) : EReal) ≤ derivationOrder (D - E) := hphiE ▸ hDsh
  have hDE : ((A.τ : ℝ) : EReal) ≤ derivationOrder (D - E) :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hDE1
  have hEtop : ∀ a ∈ A.topField, E a ∈ A.topField := fun a ha => by
    rw [hspec.2 ⟨a, ha⟩]; exact (Dsh ⟨a, ha⟩).2

  have H : SplittingHypotheses D F (Sum.elim (abar i) (bbar i)) A.τ := by
    refine ⟨hD0, A.hτ, ?_, derivation_mapsTo_frameFieldAlgClosure_of_residues _ ?_⟩
    · rintro (l | q)
      · simp only [Sum.elim_inl, hDdef, Derivation.smul_apply, smul_eq_mul]; exact A.tau_le_nu_coord_x i l
      · simp only [Sum.elim_inr, div_one, hDdef, Derivation.smul_apply, smul_eq_mul]; exact A.tau_le_nu_coord_t i q
    · rintro (l | q)
      · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hTD.logDerivResidue_spec i l).1
      · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hTD.derivResidue_spec i q).1

  have hηn := eta_eq_coe_toReal_of_thick A.splitTower_maxThick.2.1 A.splitChart
  set Fn := BaseDualFrame.ofChart hF hL10 hL15 hB A.splitTower_maxThick A.splitChart A.splitChart_isChart hset hL14 _ hηn with hFn
  have hFnη : Fn.η < A.τ / 4 := by
    show A.splitChart.totalGap.toReal < A.τ / 4
    have := A.splitChart_eta_lt; rw [hηn, EReal.coe_lt_coe_iff] at this; exact this
  set F0 := BaseDualFrame.ofChart hF hL10 hL15 hB A.maxThick R0 hR0 hset hL14 η₀ hη with hF0
  have hF0η : F0.η < A.τ / 4 := hτ4
  have hDp : A.splitting i = splitDerivationBase Fn (Sum.elim (abar i) (bbar i)) D := by
    rw [TerminalTowerSystem.splitting, hDdef]
    exact splitDerivationNoTie_eq_splitDerivationBase_ofChart hF hL10 hL15 hB A.splitTower_maxThick A.splitChart A.splitChart_isChart hset hL14 _ hηn (abar i) (bbar i) _
  have hnew : A.splittingBy R0 i Dsh = splitDerivationBase F0 (Sum.elim (abar i) (bbar i)) E := by
    rw [TerminalTowerSystem.splittingBy, ← hEdef]
    exact splitDerivationNoTie_eq_splitDerivationBase_ofChart hF hL10 hL15 hB A.maxThick R0 hR0 hset hL14 η₀ hη (abar i) (bbar i) _

  have hNN : ((0 : ℝ) : EReal) ≤ derivationOrder (A.splittingBy R0 i Dsh) := by
    rw [hnew]; exact phi_splitDerivationNoTie_nonneg H F0 hF0η hDE
  have hDD' : A.splittingBy R0 i Dsh ∈ Curves.Local.Derivations.boundedDerivations k Ω := mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, hNN⟩
  have hxt := splitDerivationNoTie_apply_coord (abar := Sum.elim (abar i) (bbar i)) F0 E
  have hLL : ∀ a ∈ frameFieldAlgClosure F, A.splittingBy R0 i Dsh a ∈ frameFieldAlgClosure F := by
    rw [hnew]; exact H.mapsTo_frameFieldAlgClosure_of_coord _ hxt

  have hNNp : ((0 : ℝ) : EReal) ≤ derivationOrder (A.splitting i) := by
    rw [hDp]; exact phi_splitDerivationNoTie_nonneg H Fn hFnη (le_phi_sub_self D _)
  have hLLp : ∀ a ∈ frameFieldAlgClosure F, A.splitting i a ∈ frameFieldAlgClosure F := by
    rw [hDp]; exact H.mapsTo_frameFieldAlgClosure_of_coord _ (splitDerivationNoTie_apply_coord (abar := Sum.elim (abar i) (bbar i)) Fn D)

  obtain ⟨hβ, hφβ⟩ := splitDerivationNoTie_sub_splitDerivationNoTie_estimate H F0 Fn hF0η hFnη E D hDE (le_phi_sub_self D _)
  rw [← hnew, ← hDp] at hβ hφβ
  have hφβ2 : ((A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (A.splittingBy R0 i Dsh - A.splitting i) :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hφβ

  let S : SplittingDatum K := ⟨frameFieldAlgClosure F, A.splitting i, A.τ / 2⟩
  have hSH : S.IsStandard F :=
    { std := hStd
      omegaFacts := hO
      exists_thick_tower := ⟨⟨0, fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0, fun p => p.1.elim0, rfl⟩
      eq_relAlgClosure_subfield := ⟨frameField F, frameField_le_K hF, rfl⟩
      splitting_mem_boundedDerivations := mem_boundedDerivations_iff_exists_le_phi.mpr ⟨0, hNNp⟩
      splitting_mapsTo_baseField := hLLp
      phi_splitting_nonneg := by have := hNNp; rwa [EReal.coe_zero] at this
      μ0_pos := by show 0 < A.τ / 2; linarith }
  have hSj : BlockAndLieNextConditions K F S (A.toCyclicBlockData i) A.tower.numBlocks :=
    ⟨A.blockConditionsWithCoeff_toCyclicBlockData i, (A.lieNextCondition_iff_lieNextBound i _ _ _).mp (hHS i)⟩
  have hL := hL7c S hSH (A.toCyclicBlockData i) A.tower.numBlocks hSj _ hβ hφβ2
  have e : S.splitting + (A.splittingBy R0 i Dsh - A.splitting i) = A.splittingBy R0 i Dsh := by
    show A.splitting i + (A.splittingBy R0 i Dsh - A.splitting i) = _; abel
  rw [e] at hL
  have hH1 : A.LieNextCondition i (A.splittingBy R0 i Dsh) (fun b => Min.min (A.μ b) (A.τ / 2 / 2))
      (fun b => Min.min (A.ε b) (A.τ / 2 / 2)) := by
    rw [A.lieNextCondition_iff_lieNextBound]
    refine lieNextBound_congr ?_ ?_ hL
    · intro l hl
      show Min.min (A.blockFamilyToNat A.μ l) (A.τ / 2 / 2) = _
      rw [A.blockFamilyToNat_of_lt _ hl, A.blockFamilyToNat_of_lt _ hl]
    · intro l hl
      show Min.min (A.blockFamilyToNat A.ε l) (A.τ / 2 / 2) = _
      rw [A.blockFamilyToNat_of_lt _ hl, A.blockFamilyToNat_of_lt _ hl]
  have hH := lieNextCondition_mono A i hH1 hm6 he7

  obtain ⟨hθt, -, -⟩ := chart_frame_mem_top_field hB hL15 A.maxThick R0 hR0
  have hL0top : frameFieldAlgClosure F ≤ A.topField := A.tower.L_mono F (Nat.zero_le _)
  have hDt := (baseDualFrame_splitting_mapsTo F0 (Sum.elim (abar i) (bbar i)) A.topField
    (fun p a ha => by
      rcases p with l | j
      · show natLogDerivXComb hF R0 l a ∈ A.topField
        unfold natLogDerivXComb
        rw [derivation_sum_smul_apply]
        exact sum_mem fun m _ => mul_mem (SubfieldClass.ratCast_mem _ _) (hθt _ a ha)
      · exact hθt _ a ha)
    (fun p => by
      rcases p with l | j
      · exact hL0top (Curves.Local.Derivations.le_relAlgClosure _ (x_mem_frameField l))
      · exact hL0top (Curves.Local.Derivations.le_relAlgClosure _ (t_mem_frameField j)))
    (fun p => by
      rcases p with l | j
      · exact hL0top (Curves.Local.Derivations.le_relAlgClosure _ (x_mem_frameField l))
      · exact one_mem _)
    (fun p => by
      rcases p with l | j
      · exact hL0top (residueCoordAlgClosure_le_frameFieldAlgClosure (hTD.logDerivResidue_spec i l).1)
      · exact hL0top (residueCoordAlgClosure_le_frameFieldAlgClosure (hTD.derivResidue_spec i j).1))
    E hEtop).2
  rw [← hnew] at hDt

  refine ⟨hmu, heps, hmuτ, h0, hgap, ?_, ?_, ?_, hDD', hDt, hLL, fun l => ?_, fun q => ?_, ?_, hβ, hφβ2,
    hH, ?_⟩
  · rw [← hEdef]; exact hspec.1
  · rw [← hEdef]; exact hspec.2
  · rw [← hEdef, ← hDdef]; exact hDE1
  · rw [hnew]; exact hxt (.inl l)
  · rw [hnew]; have := hxt (.inr q); simpa using this
  · have := hNN; rwa [EReal.coe_zero] at this
  · exact residual_estimates hStd hO A i R0 hR0 hη hε (fun p => (hgap p).1) _ hDD' hLL hDt hH

end

end Foliation.AllRanks.Local.TerminalTower

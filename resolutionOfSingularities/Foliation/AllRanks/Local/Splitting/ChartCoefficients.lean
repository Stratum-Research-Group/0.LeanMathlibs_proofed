import Foliation.AllRanks.Local.Splitting.BracketExpansion
import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField
import Foliation.Curves.Local.Derivations.BoundedDerivationBasis
import Foliation.Curves.Local.Derivations.ChartCoordinateDerivations
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerExistence

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def chartCoefficient (c : TowerChart F T) (θ : Derivation k Ω Ω) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : Ω :=
  θ (c.coord e) / chartNormalizer c e

theorem chartCoefficient_add (c : TowerChart F T) (θ θ' : Derivation k Ω Ω) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    chartCoefficient c (θ + θ') e = chartCoefficient c θ e + chartCoefficient c θ' e := by
  simp only [chartCoefficient, Derivation.add_apply, add_div]

theorem chartNormalizer_ne_zero (hStd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    chartNormalizer c e ≠ 0 := by
  rcases e with i | j | p
  · simpa [chartNormalizer, TowerChart.coord] using TowerChart.xp_ne_zero c hStd.2 hc.isBaseChart i
  · simp [chartNormalizer]
  · simp [chartNormalizer]

theorem derivationCoeff_eq_chartCoefficient (hStd : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (θ : Derivation k Ω Ω) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    derivationCoeff c (θ.compAlgebraMap (T.stageField F T.numBlocks)) e = chartCoefficient c θ e := by
  have hv := coe_coordInTopField (c := c) (e := e) (Curves.Local.Derivations.coord_mem_L_top hStd hT hc e)
  unfold derivationCoeff chartCoefficient chartNormalizer
  rw [Derivation.compAlgebraMap_apply]
  change (if e.isLeft then θ ((coordInTopField c e : T.stageField F T.numBlocks) : Ω) / c.coord e else θ ((coordInTopField c e : T.stageField F T.numBlocks) : Ω)) = _
  rw [hv]
  split_ifs <;> simp

theorem eq_sum_chartCoefficient_smul_basisDerivationExtension (hStd : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (h15 : MaxThickTowerDerivationStructure K F) (hT : T.IsMaximalThick F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (θ : Derivation k Ω Ω) (hθ : θ ∈ Curves.Local.Derivations.boundedDerivations k Ω) :
    θ = ∑ e, chartCoefficient c θ e • basisDerivationExtension c e := by
  have hmem : (∑ e, chartCoefficient c θ e • basisDerivationExtension c e) ∈ Curves.Local.Derivations.boundedDerivations k Ω :=
    Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT c e).1
  refine ((h15.2.2.1 T hT).1 (θ.compAlgebraMap (T.stageField F T.numBlocks))).unique ⟨hθ, fun a => rfl⟩ ⟨hmem, fun a => ?_⟩
  rw [finset_sum_derivation_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, (basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT c _).2]
  rw [derivation_eq_sum_derivationCoeff hStd h10 hT.1 hc (θ.compAlgebraMap (T.stageField F T.numBlocks)) a]
  exact Finset.sum_congr rfl fun e _ => by rw [derivationCoeff_eq_chartCoefficient hStd hT.1 hc]

theorem basisDerivationExtension_linearIndependent (hStd : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (h15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hT : T.IsMaximalThick F) {c : TowerChart F T} (hc : c.IsTowerChart) : LinearIndependent Ω (basisDerivationExtension c) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg e'
  have := congrArg (fun θ : Derivation k Ω Ω => θ (c.coord e')) hg
  simp only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, basisDerivationExtension_coord h10 h15 hB hT c hc, mul_ite,
    MulZeroClass.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Derivation.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_right (chartNormalizer_ne_zero hStd hc e')

theorem chartCoefficient_norm_le (hStd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (θ : Derivation k Ω Ω) {m : ℝ}
    (hm : ((m : ℝ) : EReal) ≤ derivationOrder θ) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    ‖chartCoefficient c θ e‖ ≤ Real.exp (-m) := by
  have hb := SplittingOperator.norm_le_of_phi hm
  have he := (Real.exp_pos (-m)).le
  rcases e with i | j | p
  · have hx := TowerChart.xp_ne_zero c hStd.2 hc.isBaseChart i
    simp only [chartCoefficient, chartNormalizer, TowerChart.coord, Sum.isLeft_inl, if_true]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hx)]
    exact hb _
  · simp only [chartCoefficient, chartNormalizer, TowerChart.coord, Sum.isLeft_inr, Bool.false_eq_true, if_false, div_one]
    exact (hb _).trans (mul_le_of_le_one_right he (hStd.2.norm_residueCoord_le_one j))
  · simp only [chartCoefficient, chartNormalizer, TowerChart.coord, Sum.isLeft_inr, Bool.false_eq_true, if_false, div_one]
    exact (hb _).trans (mul_le_of_le_one_right he (TowerChart.norm_u_lt_one c hStd.2 hc p).le)

theorem neg_eta_le_phi_basisDerivationExtension (h14 : ChartDerivationsMonomialAndBounded K F) (h15 : MaxThickTowerDerivationStructure K F) (hT : T.IsMaximalThick F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : -c.totalGap ≤ derivationOrder (basisDerivationExtension c e) := by
  rw [(h15.2.2.1 T hT).2 _ (basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT c e).1]
  have := h14.2.1 T hT.1 hT.2.1 c hc e
  have hf : (fun a : T.stageField F T.numBlocks => basisDerivationExtension c e a) = (fun h : T.stageField F T.numBlocks => ((c.basisDerivation e h : T.stageField F T.numBlocks) : Ω)) :=
    funext fun a => (basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT c e).2 a
  rw [hf]
  exact this

theorem derivationsBasisAdjointValueGt_of_chart (hStd : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (h15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hT : T.IsMaximalThick F) {c : TowerChart F T} (hc : c.IsTowerChart) (D : Derivation k Ω Ω) (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) (s : ℝ)
    (hest : ∀ e f, ‖chartCoefficient c ⁅D, basisDerivationExtension c e⁆ f‖ < Real.exp (-s)) : DerivationsBasisAdjointValueGt D s := by
  classical
  let eq := Fintype.equivFin (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
  have hbr : ∀ e, ⁅D, basisDerivationExtension c e⁆ ∈ Curves.Local.Derivations.boundedDerivations k Ω := fun e =>
    (h15.2.2.2.2.2.2.2.2 D _ hD (basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT c e).1).1
  refine ⟨_, fun i => basisDerivationExtension c (eq.symm i),
    Matrix.of fun i j => chartCoefficient c ⁅D, basisDerivationExtension c (eq.symm i)⁆ (eq.symm j), ?_, ?_, ?_, ?_⟩
  · exact (basisDerivationExtension_linearIndependent hStd h10 h15 hB hT hc).comp eq.symm eq.symm.injective
  · intro θ hθ
    rw [eq_sum_chartCoefficient_smul_basisDerivationExtension hStd h10 h15 hT hc θ hθ]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨eq e, by simp⟩)
  · intro i
    rw [eq_sum_chartCoefficient_smul_basisDerivationExtension hStd h10 h15 hT hc _ (hbr _)]
    simp only [Matrix.of_apply]
    exact (Equiv.sum_comp eq.symm (fun f => chartCoefficient c ⁅D, basisDerivationExtension c (eq.symm i)⁆ f • basisDerivationExtension c f)).symm
  · exact mgt_of_norm_lt fun i j => hest _ _

theorem derivationsBasisAdjointValueGt_of_lt_phi (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) (s : ℝ)
    (hlt : ((s : ℝ) : EReal) < derivationOrder D) : DerivationsBasisAdjointValueGt D s := by
  haveI : CharZero k := hStd.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hD8, -, h10, -, -, -, h14,
    h15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hStd
  obtain ⟨T, hT⟩ := Foliation.Curves.Local.ThickTowers.exists_isMaximalThick h15
  obtain ⟨m0, hsm, hm0⟩ : ∃ m0 : ℝ, s < m0 ∧ ((m0 : ℝ) : EReal) ≤ derivationOrder D := by
    induction hφ : derivationOrder D using EReal.rec with
    | bot => rw [hφ] at hlt; exact absurd hlt (not_lt_bot)
    | coe x => rw [hφ] at hlt; exact ⟨x, EReal.coe_lt_coe_iff.1 hlt, le_rfl⟩
    | top => exact ⟨s + 1, by linarith, le_top⟩
  set ε := (m0 - s) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨c, hc, heta, -⟩ := hD8 T hT.1 hT.2.1 ε hεpos (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ _ => ∅) (fun _ _ => ∅)
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by intro j d; simp) (by intro j d; simp) (by intro j d; simp) (by intro j d; simp)
  refine derivationsBasisAdjointValueGt_of_chart hStd h10 h15 hB hT hc D hD s fun e f => ?_
  have hph : ((m0 - ε : ℝ) : EReal) ≤ derivationOrder ⁅D, basisDerivationExtension c e⁆ := by
    calc ((m0 - ε : ℝ) : EReal) = ((m0 : ℝ) : EReal) + ((-ε : ℝ) : EReal) := by
          rw [← EReal.coe_add]; ring_nf
      _ ≤ derivationOrder D + (-c.totalGap) := by
          refine add_le_add hm0 ?_
          rw [EReal.coe_neg]
          exact EReal.neg_le_neg_iff.2 heta.le
      _ ≤ derivationOrder D + derivationOrder (basisDerivationExtension c e) := add_le_add le_rfl (neg_eta_le_phi_basisDerivationExtension h14 h15 hT hc e)
      _ ≤ derivationOrder ⁅D, basisDerivationExtension c e⁆ := (h15.2.2.2.2.2.2.2.2 D _ hD (basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT c e).1).2
  calc ‖chartCoefficient c ⁅D, basisDerivationExtension c e⁆ f‖ ≤ Real.exp (-(m0 - ε)) := chartCoefficient_norm_le hStd hc _ hph f
    _ < Real.exp (-s) := Real.exp_lt_exp.2 (by rw [hε]; linarith)

end Foliation.AllRanks.Local.Splitting

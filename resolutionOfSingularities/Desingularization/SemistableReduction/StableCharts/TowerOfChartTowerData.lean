import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ClosenessOfThetaActions
import Desingularization.SemistableReduction.StableCharts.PaddedLetters
import Desingularization.SemistableReduction.StableCharts.LetterTowerConditions
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

noncomputable def towerOfData (hM : LetterActionsAgreeWithExtensions.{u}) (hq : 0 < p ^ TH.D) (D : ChartTowerData S TH Lt) :
    TowerOverChart k Ω p K a FF ℓA Θ Θi D.baseChart where
  ρ := D.ρ
  ρ_gt := D.ρ_gt
  θ := D.θ
  Ctop := D.Ctop
  top_le := S.isDominatedBy_trans ((S.le_iff _ _).1 (D.isDominatedBy_chartIndex_of_le (Nat.zero_le 31))) D.top
  Lev := D.extendablePoints
  lev_anti := D.level_succ_subset
  lev_pt := D.isCentredPoint_of_mem_level_zero
  lev_top := D.comp_inclusion_mem_level_six_of_isDominatedBy
  mΘ := D.thetaAction
  mφ := D.familyAction
  mA := D.extraLetterAction
  m_lev := D.letterMaps_mem_level_of_mem_level_succ
  moves_apply_coordinate_eq := D.letterMaps_apply_tuple_eq_of_mem_level_one
  m_inv := D.letterMaps_not_comp_eq_self_of_mem_level_two
  mΘ_eq := (hM D).1
  mA_eq := (hM D).2
  g_mem := D.g_mem
  mφ_eq := D.phiLetterMap_comp_inclusion_apply
  D := TH.D
  ψ := TH.ψ
  ψ_mem := D.ψ_mem
  ψ_deg := TH.ψ_deg
  ψ_lead := TH.ψ_lead
  Psi := D.SatisfiesFamilyConstraint
  psi_def := D.satisfiesFamilyConstraint_of_evalAdditiveSystem_eq_zero
  Close := D.IsClose
  close_def := fun _ _ => Iff.rfl
  close_add := D.isClose_thetaAction_add hq
  close_φ := D.isClose_thetaAction_familyAction_swap
  close_k := D.isClose_thetaAction_familyAction_commutator
  close_A := D.isClose_thetaAction_extraLetterAction_comm hq

end

theorem of_letterActionsAgree_of_existsChartTowerData {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hM : LetterActionsAgreeWithExtensions.{u}) (hT : ExistsChartTowerData.{u}) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : DenseValueGroup k Ω) : ExistsLetterTower k Ω := by
  intro p _ _ _ _ _ hB K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi hTH A hA S₁ hS₁ θ₀ hθ₀
  obtain ⟨TH⟩ := hTH
  obtain ⟨S⟩ := nonempty_productChartAtlas hV hE hG
  obtain ⟨Lt⟩ := nonempty_extendedLetters hB hV.1 hG FF ℓA hLet TH.e_pos Θ Θi TH.gr
  obtain ⟨D, hDen, hSees, hθ1, hθ2⟩ :=
    hT p hB hHenselizationInProductCharts hDV K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hq : 0 < p ^ TH.D := pow_pos (Fact.out : p.Prime).pos _
  exact ⟨D.baseChart, towerOfData hM hq D, hDen, hSees, hθ1, hθ2⟩

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart

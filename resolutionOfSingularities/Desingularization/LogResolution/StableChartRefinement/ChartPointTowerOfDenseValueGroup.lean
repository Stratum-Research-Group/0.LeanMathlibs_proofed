import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CommutatorCloseness
import Desingularization.LogResolution.StableChartRefinement.PaddedLetters
import Desingularization.LogResolution.StableChartRefinement.TowerDatumPropositions
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

noncomputable def tower (hM : LetterMapsEqTowerExtensions.{u}) (hq : 0 < p ^ TH.D) (D : ChartTower S TH Lt) :
    ChartPointTower k Ω p K a FF ℓA Θ Θi D.baseChart where
  ρ := D.ρ
  ρ_gt := D.ρ_gt
  θ := D.θ
  Ctop := D.Ctop
  top_le := S.isDominatedBy_trans ((S.chartIndex_le_iff_isDominatedBy _ _).1 (D.le_index_of_le (Nat.zero_le 31))) D.top
  Lev := D.level
  lev_anti := D.level_succ_subset
  lev_pt := D.isPoint_of_mem_level_zero
  lev_top := D.comp_inclusion_mem_level_six
  mΘ := D.thetaAction
  mφ := D.familyAction
  mA := D.extraLetterAction
  m_lev := D.letterMaps_mem_level_of_mem_level_succ
  moves_apply_generator_eq := D.letterMaps_apply_tuple_eq_of_mem_level_one
  m_inv := D.letterMaps_not_comp_self_of_mem_level_two
  mΘ_eq := (hM D).1
  mA_eq := (hM D).2
  g_mem := D.g_mem
  mφ_eq := D.familyAction_apply_eq_of_isCentredPoint
  D := TH.D
  ψ := TH.ψ
  ψ_mem := D.ψ_mem
  ψ_deg := TH.ψ_deg
  ψ_lead := TH.ψ_lead
  Psi := D.ExtendsSatisfyingConstraint
  psi_def := D.extendsSatisfyingConstraint_of_additiveSystemValue_eq_zero
  Close := D.IsClose
  close_def := fun _ _ => Iff.rfl
  close_add := D.close_shiftAction_add hq
  close_φ := D.isClose_thetaAction_familyAction_comm
  close_k := D.isClose_familyAction_thetaAction_commutator
  close_A := D.close_shiftAction_comm hq

end

theorem existsChartPointTower_of_henselization_valueGroupDense {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hM : LetterMapsEqTowerExtensions.{u}) (hT : ExistsTowerDatumAdaptedToAffine.{u}) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : ValueGroupDense k Ω) : ExistsChartPointTower k Ω := by
  intro κg p _ _ _ _ _ hB K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi hTH A hA S₁ hS₁ θ₀ hθ₀
  obtain ⟨TH⟩ := hTH
  obtain ⟨S⟩ := nonempty_setup hV hE hF hG
  obtain ⟨Lt⟩ := nonempty_extendedLetters hB hV hG FF ℓA hLet TH.e_pos Θ Θi TH.gr TH.grΘ
  obtain ⟨D, hDen, hSees, hθ1, hθ2⟩ :=
    hT p hB hHenselizationInProductCharts hDV K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hq : 0 < p ^ TH.D := pow_pos (Fact.out : p.Prime).pos _
  exact ⟨D.baseChart, tower hM hq D, hDen, hSees, hθ1, hθ2⟩

end Desingularization.LogResolution.PushedBall.ChartPointTower

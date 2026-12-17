import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerCloseActions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometricLetterLifts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaCompatibility
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi}

noncomputable def towerOfData (hM : ThetaActionCompatible.{u}) (hq : 0 < p ^ TH.D) (D : TowerData S TH Lt) :
    PushTowerOverChart k Ω p K a FF ℓA Θ Θi D.baseChart where
  ρ := D.ρ
  ρ_gt := D.ρ_gt
  θ := D.θ
  Ctop := D.Ctop
  top_le := S.isRefinedBy_trans ((S.le_iff _ _).1 (D.chartIndex_mono (Nat.zero_le 31))) D.top
  Lev := D.levelSet
  lev_anti := D.levelSet_succ_subset
  lev_pt := D.isCentredPoint_of_mem_levelSet_zero
  lev_top := D.comp_inclusion_mem_levelSet_six
  mΘ := D.thetaAction
  mφ := D.familyAction
  mA := D.axisAction
  m_lev := D.thetaAction_familyAction_axisAction_mem_levelSet
  acts_apply_param_eq := D.thetaAction_familyAction_axisAction_apply_eq
  m_inv := D.thetaAction_familyAction_not_cancel
  mΘ_eq := (hM D).1
  mA_eq := (hM D).2
  g_mem := D.g_mem
  mφ_eq := D.familyAction_apply_eq_of_localHenselization
  D := TH.D
  ψ := TH.ψ
  ψ_mem := D.ψ_mem
  ψ_deg := TH.ψ_deg
  ψ_lead := TH.ψ_lead
  Psi := D.ExtendsWithPsiConstraint
  psi_def := D.extendsWithPsiConstraint_of_additiveSystemValue_eq_zero
  Close := D.IsClose
  close_def := fun _ _ => Iff.rfl
  close_add := D.isClose_thetaAction_thetaAction_add hq
  close_φ := D.isClose_thetaAction_familyAction_comm
  close_k := D.isClose_thetaAction_familyAction_commutator
  close_A := D.isClose_thetaAction_axisAction_comm hq

end

theorem existsPushTowerOverChart_of_henselization_of_denseValue {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hM : ThetaActionCompatible.{u}) (hT : ExistsTowerData.{u}) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hMemLocalHenselizationEventually : MemLocalHenselizationEventually k Ω) (hDV : DenseValueGroupOfPositiveCorank k Ω) :
    ExistsPushTowerOverChart k Ω := by
  intro p _ _ _ _ _ hB K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi hTH A hA S₁ hS₁ θ₀ hθ₀
  obtain ⟨TH⟩ := hTH
  obtain ⟨S⟩ := nonempty_setup hV hE hG
  obtain ⟨Lt⟩ := nonempty_adjoinedLetters hB hV.1 hG FF ℓA hLet TH.e_pos Θ Θi TH.gr
  obtain ⟨D, hDen, hSees, hθ1, hθ2⟩ :=
    hT p hB hDiv hMemLocalHenselizationEventually hDV K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hq : 0 < p ^ TH.D := pow_pos (Fact.out : p.Prime).pos _
  exact ⟨D.baseChart, towerOfData hM hq D, hDen, hSees, hθ1, hθ2⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart

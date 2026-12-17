import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftedDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DynamicsHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace IdentityPoint

theorem isInUnitBall_val {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) :
    IsInUnitBall (normValuation Ω) S C'.x S.val := by
  refine ⟨fun f => ?_, fun i f _ => ?_⟩
  · simp
  · simp only [Subalgebra.coe_val, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (C'.valIndep.1 i))

theorem level_subset_of_le {a' b' : ℕ} (h : b' ≤ a') : X.Lev a' ⊆ X.Lev b' := by
  induction a', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem isRestrictionOfPoint_of_extendsToPointAgreeing {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {P₁ : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (h : BallPointExtension.ExtendsToPointAgreeing X S π P₁) : BallPointExtension.IsRestrictionOfPoint X P₁ := by
  obtain ⟨π₂, h1, h2, -⟩ := h
  exact ⟨BallPointExtension.productChartRing_firstChart_le_secondChart X, π₂, h1, h2⟩

theorem isOnBall_identityPoint {Z : LaterGaussExtension Y} {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) :
    BallPointExtension.IsOnBall Z C' S (identityPoint Z) S.val :=
  ⟨isInUnitBall_val C' S, fun f z h => by simpa [identityPoint] using h, fun i f h => by simp [identityPoint, h],
    fun i z h => by simp [identityPoint, h]⟩

theorem mem_level_one_of_isRestrictionOfPoint {P₁ : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (h : BallPointExtension.IsRestrictionOfPoint X P₁) : P₁ ∈ X.Lev 1 := by
  obtain ⟨h, π, hπ, rfl⟩ := h
  exact level_subset_of_le (by norm_num) (X.lev_top h π hπ)

end IdentityPoint

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IdentityPoint in
theorem pushMapsBallInto_of_chartRingMapsIntoHenselization (hQ : BallPointExtension.BallPointsExtendAndPreserveNorms (X := X) (Y := Y)) (hT : BallPointExtension.BallPointsActionExtends (X := X) (Y := Y))
    (hS : ChartRingMapsIntoHenselization (X := X) (Y := Y)) (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hB : ShiftedDynamicsMapsInto (X := X) (Y := Y)) :
    PushMapsBallInto (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hj D H₀ hc
  obtain ⟨H3, e3⟩ := hS Z j hj D H₀ hc
  obtain ⟨H4, e4⟩ := hA Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hB Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5, fun c ϑ C' S hG hn Q hQ => ?_⟩
  have L1 := e1 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])
  have T2 := e2 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])
  have S3 := e3 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])
  have A4 := e4 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])) S3
  have hPushBall := e5 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])) S3
  have hΘ : D.Θ = theta Z true := hc.2.1
  obtain ⟨lcsm, -, -, -, -, -, -, -⟩ := SpecializedDynamics.dynamicsHypotheses_properties hc hj c hG.1.1
  have hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨π, hπ, q1, qa, qv⟩ := hQ
  obtain ⟨qE, qn⟩ := L1 Q π ⟨hπ, q1, qa, qv⟩
  have qR := isRestrictionOfPoint_of_extendsToPointAgreeing qE
  have PQ := A4 Q π hπ q1 qa qv qR
  have PR : BallPointExtension.IsRestrictionOfPoint X (D.Θ (specializedParam Z j c Q) Q).1 := by rw [hΘ]; exact T2 Q π ⟨hπ, q1, qa, qv⟩ qE qn
  obtain ⟨iE, iN⟩ := L1 _ _ (isOnBall_identityPoint C' S)
  have iR := isRestrictionOfPoint_of_extendsToPointAgreeing iE
  have P0 := A4 (identityPoint Z) S.val (isInUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
    (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) iR
  have P0R : BallPointExtension.IsRestrictionOfPoint X (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 := by
    rw [hΘ]; exact T2 _ _ (isOnBall_identityPoint C' S) iE iN
  have hs : ∀ i, ‖specializedParam Z j c (identityPoint Z) i‖₊ ≤ X.ρ := (hsm _).1 (lcsm _ (by simp [identityPoint, allVars]) (by simp [identityPoint, allVars]))
  have P0a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 f = a i := by
    intro i f hf
    rw [hΘ]
    show X.mΘ true (specializedParam Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
    rw [((X.map_apply_eq_of_eq_param _ (mem_level_one_of_isRestrictionOfPoint iR) i f hf).1 true _ hs)]
    simpa [identityPoint] using hf
  exact hPushBall π hπ _ _ PQ P0 PR P0R P0a

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IdentityPoint in
theorem pushMapsBallOnto_of_chartRingMapsIntoHenselization (hQ : BallPointExtension.BallPointsExtendAndPreserveNorms (X := X) (Y := Y)) (hT : BallPointExtension.BallPointsActionExtends (X := X) (Y := Y))
    (hS : ChartRingMapsIntoHenselization (X := X) (Y := Y)) (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hAi : InverseDynamicsMapsIntoBall (X := X) (Y := Y))
    (hB : ShiftedDynamicsMapsOnto (X := X) (Y := Y)) : PushMapsBallOnto (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hj D H₀ hc
  obtain ⟨H3, e3⟩ := hS Z j hj D H₀ hc
  obtain ⟨H4, e4⟩ := hA Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hAi Z j hj D H₀ hc
  obtain ⟨H6, e6⟩ := hB Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6, fun c ϑ C' S hG hn Q'' hQ'' => ?_⟩
  have L1 := e1 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])
  have T2 := e2 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])
  have S3 := e3 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])
  have A4 := e4 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])) S3
  have A5 := e5 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])) S3
  have B6 := e6 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, or_true, true_or])) S3
  have hL : D.Lev = level Z := hc.1
  have hΘ : D.Θ = theta Z true := hc.2.1
  obtain ⟨lcsm, -, -, thi2, -, -, -, -⟩ := SpecializedDynamics.dynamicsHypotheses_properties hc hj c hG.1.1
  have hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨iE, iN⟩ := L1 _ _ (isOnBall_identityPoint C' S)
  have iR := isRestrictionOfPoint_of_extendsToPointAgreeing iE
  have P0 := A4 (identityPoint Z) S.val (isInUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
    (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) iR
  have P0R : BallPointExtension.IsRestrictionOfPoint X (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 := by
    rw [hΘ]; exact T2 _ _ (isOnBall_identityPoint C' S) iE iN
  have hs : ∀ i, ‖specializedParam Z j c (identityPoint Z) i‖₊ ≤ X.ρ := (hsm _).1 (lcsm _ (by simp [identityPoint, allVars]) (by simp [identityPoint, allVars]))
  have P0a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 f = a i := by
    intro i f hf
    rw [hΘ]
    show X.mΘ true (specializedParam Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
    rw [((X.map_apply_eq_of_eq_param _ (mem_level_one_of_isRestrictionOfPoint iR) i f hf).1 true _ hs)]
    simpa [identityPoint] using hf
  obtain ⟨π, hπ, P, hP, hPR, hPe⟩ := B6 _ P0 P0R P0a Q'' hQ''
  have hQ := A5 π hπ P hP hPR
  obtain ⟨ρ, hρ⟩ := id hQ
  obtain ⟨-, qn⟩ := L1 _ ρ hρ
  have h2 : (D.Θi (specializedParam Z j c P) P).2 = P.2 := thi2 _ _
  have hP2 : P ∈ D.Lev 2 := by
    rw [hL]
    obtain ⟨h, π₂, hπ₂, he⟩ := hPR
    refine ⟨level_subset_of_le (by norm_num) (he ▸ X.lev_top h π₂ hπ₂), fun i => ?_⟩
    rw [← h2]; exact qn i
  have hl : specializedParam Z j c P ∈ D.small := lcsm P (by rw [← h2]; exact qn 0) (by rw [← h2]; simpa [allVars] using qn j.succ)
  refine ⟨_, hQ, ?_⟩
  rw [SpecializedDynamics.specializedParam_thetaInv hc hj c, D.Θ_Θi _ hl _ hP2]
  exact hPe

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

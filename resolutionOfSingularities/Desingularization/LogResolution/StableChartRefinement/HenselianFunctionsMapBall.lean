import Desingularization.LogResolution.StableChartRefinement.ShiftedDynamics
import Desingularization.LogResolution.StableChartRefinement.SpecializedParameterTranslation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace IdentityBallPoint

theorem isInUnitBall_val {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) :
    IsInUnitBall (normValuation Ω) S C'.x S.val := by
  refine ⟨⟨0, one_pos, fun f => ?_⟩, fun i f _ => ?_⟩
  · simp
  · simp only [Subalgebra.coe_val, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (C'.valIndep.1 i))

theorem pointLevel_subset_of_le {a' b' : ℕ} (h : b' ≤ a') : X.Lev a' ⊆ X.Lev b' := by
  induction a', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem isRestrictionSecondChart_of_extendsToSecondChart {S : Subalgebra k Ω} {π : S →ₐ[k] Ω} {P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω}
    (h : SecondChartExtension.ExtendsToSecondChart X S π P₁) : SecondChartExtension.IsRestrictionSecondChart X P₁ := by
  obtain ⟨π₂, h1, h2, -⟩ := h
  exact ⟨SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X, π₂, h1, h2⟩

theorem isBallPoint_identityPoint_val {Z : GaussExtension Y} {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) :
    SecondChartExtension.IsBallPoint Z C' S (identityPoint Z) S.val :=
  ⟨isInUnitBall_val C' S, fun f z h => by simpa [identityPoint] using h, fun i f h => by simp [identityPoint, h],
    fun i z h => by simp [identityPoint, h]⟩

theorem mem_pointLevel_one_of_isRestrictionSecondChart {P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω} (h : SecondChartExtension.IsRestrictionSecondChart X P₁) : P₁ ∈ X.Lev 1 := by
  obtain ⟨h, π, hπ, rfl⟩ := h
  exact pointLevel_subset_of_le (by norm_num) (X.lev_top h π hπ)

end IdentityBallPoint

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.IdentityBallPoint in
theorem mapsBallInto_of_henselianFunctionsMapIntoSubalgebra (hQ : SecondChartExtension.BallPointsExtend (X := X) (Y := Y)) (hT : SecondChartExtension.ThetaBallPointsExtend (X := X) (Y := Y))
    (hS : HenselianFunctionsMapIntoSubalgebra (X := X) (Y := Y)) (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hB : ShiftedDynamicsMapsInto (X := X) (Y := Y)) :
    MapsBallInto (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hj D H₀ hc
  obtain ⟨H3, e3⟩ := hS Z j hj D H₀ hc
  obtain ⟨H4, e4⟩ := hA Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hB Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5, fun c ϑ C' S hG hn Q hQ => ?_⟩
  have L1 := e1 c ϑ C' S hG fun h hh => hn h (by simp [hh])
  have T2 := e2 c ϑ C' S hG fun h hh => hn h (by simp [hh])
  have S3 := e3 c ϑ C' S hG fun h hh => hn h (by simp [hh])
  have A4 := e4 c ϑ C' S hG (fun h hh => hn h (by simp [hh])) S3
  have hShiftBound := e5 c ϑ C' S hG (fun h hh => hn h (by simp [hh])) S3
  have hΘ : D.Θ = thetaMap Z true := hc.2.1
  obtain ⟨lcsm, -, -, -, -, -, -, -⟩ := SpecializedTranslation.specializedParameter_mem_small_and_translate_snd_eq hc hj c
  have hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨π, hπ, q1, qa, qv⟩ := hQ
  obtain ⟨qE, qn⟩ := L1 Q π ⟨hπ, q1, qa, qv⟩
  have qR := isRestrictionSecondChart_of_extendsToSecondChart qE
  have PQ := A4 Q π hπ q1 qa qv qR
  have PR : SecondChartExtension.IsRestrictionSecondChart X (D.Θ (specializedParameter Z j c Q) Q).1 := by
    rw [hΘ]; exact T2 Q π ⟨hπ, q1, qa, qv⟩ qE qn
  obtain ⟨iE, iN⟩ := L1 _ _ (isBallPoint_identityPoint_val C' S)
  have iR := isRestrictionSecondChart_of_extendsToSecondChart iE
  have P0 := A4 (identityPoint Z) S.val (isInUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
    (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) iR
  have P0R : SecondChartExtension.IsRestrictionSecondChart X (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)).1 := by
    rw [hΘ]; exact T2 _ _ (isBallPoint_identityPoint_val C' S) iE iN
  have hs : ∀ i, ‖specializedParameter Z j c (identityPoint Z) i‖₊ ≤ X.ρ :=
    (hsm _).1 (lcsm _ (by simp [identityPoint, allGaussVars]) (by simp [identityPoint, allGaussVars]))
  have P0a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i →
      (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)).1 f = a i := by
    intro i f hf
    rw [hΘ]
    show X.mΘ true (specializedParameter Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
    rw [((X.moves_apply_eq_of_mem_pointLevel_one _ (mem_pointLevel_one_of_isRestrictionSecondChart iR) i f hf).1 true _ hs)]
    simpa [identityPoint] using hf
  exact hShiftBound π hπ _ _ PQ P0 PR P0R P0a

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.IdentityBallPoint in
set_option maxHeartbeats 600000 in
theorem mapsBallOnto_of_henselianFunctionsMapIntoSubalgebra (hQ : SecondChartExtension.BallPointsExtend (X := X) (Y := Y)) (hT : SecondChartExtension.ThetaBallPointsExtend (X := X) (Y := Y))
    (hS : HenselianFunctionsMapIntoSubalgebra (X := X) (Y := Y)) (hA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hAi : InverseDynamicsMapsIntoBall (X := X) (Y := Y))
    (hB : ShiftedDynamicsSurjects (X := X) (Y := Y)) : MapsBallOnto (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hj D H₀ hc
  obtain ⟨H3, e3⟩ := hS Z j hj D H₀ hc
  obtain ⟨H4, e4⟩ := hA Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hAi Z j hj D H₀ hc
  obtain ⟨H6, e6⟩ := hB Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6, fun c ϑ C' S hG hn Q'' hQ'' => ?_⟩
  have L1 := e1 c ϑ C' S hG fun h hh => hn h (by simp [hh])
  have T2 := e2 c ϑ C' S hG fun h hh => hn h (by simp [hh])
  have S3 := e3 c ϑ C' S hG fun h hh => hn h (by simp [hh])
  have A4 := e4 c ϑ C' S hG (fun h hh => hn h (by simp [hh])) S3
  have A5 := e5 c ϑ C' S hG (fun h hh => hn h (by simp [hh])) S3
  have B6 := e6 c ϑ C' S hG (fun h hh => hn h (Finset.mem_union_right _ hh)) S3
  have hL : D.Lev = levelSet Z := hc.1
  have hΘ : D.Θ = thetaMap Z true := hc.2.1
  obtain ⟨lcsm, -, -, thi2, -, -, -, -⟩ := SpecializedTranslation.specializedParameter_mem_small_and_translate_snd_eq hc hj c
  have hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨iE, iN⟩ := L1 _ _ (isBallPoint_identityPoint_val C' S)
  have iR := isRestrictionSecondChart_of_extendsToSecondChart iE
  have P0 := A4 (identityPoint Z) S.val (isInUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
    (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) iR
  have P0R : SecondChartExtension.IsRestrictionSecondChart X (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)).1 := by
    rw [hΘ]; exact T2 _ _ (isBallPoint_identityPoint_val C' S) iE iN
  have hs : ∀ i, ‖specializedParameter Z j c (identityPoint Z) i‖₊ ≤ X.ρ :=
    (hsm _).1 (lcsm _ (by simp [identityPoint, allGaussVars]) (by simp [identityPoint, allGaussVars]))
  have P0a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i →
      (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)).1 f = a i := by
    intro i f hf
    rw [hΘ]
    show X.mΘ true (specializedParameter Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
    rw [((X.moves_apply_eq_of_mem_pointLevel_one _ (mem_pointLevel_one_of_isRestrictionSecondChart iR) i f hf).1 true _ hs)]
    simpa [identityPoint] using hf
  obtain ⟨π, hπ, P, hP, hPR, hPe⟩ := B6 _ P0 P0R P0a Q'' hQ''
  have hQ := A5 π hπ P hP hPR
  obtain ⟨ρ, hρ⟩ := id hQ
  obtain ⟨-, qn⟩ := L1 _ ρ hρ
  have h2 : (D.Θi (specializedParameter Z j c P) P).2 = P.2 := thi2 _ _
  have hP2 : P ∈ D.Lev 2 := by
    rw [hL]
    obtain ⟨h, π₂, hπ₂, he⟩ := hPR
    refine ⟨pointLevel_subset_of_le (by norm_num) (he ▸ X.lev_top h π₂ hπ₂), fun i => ?_⟩
    rw [← h2]; exact qn i
  have hl : specializedParameter Z j c P ∈ D.small :=
    lcsm P (by rw [← h2]; exact qn 0) (by rw [← h2]; simpa [allGaussVars] using qn j.succ)
  refine ⟨_, hQ, ?_⟩
  rw [SpecializedTranslation.specializedParameter_translateInv hc hj c, D.Θ_Θi _ hl _ hP2]
  exact hPe

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

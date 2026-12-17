import Desingularization.SemistableReduction.StableCharts.ThetaGaussBallMaps
import Desingularization.SemistableReduction.StableCharts.SpecializedParameterTranslation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

namespace IdentityPoint

theorem inUnitBall_val {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) :
    InUnitBall (normValuation Ω) S C'.x S.val := by
  refine ⟨fun f => ?_, fun i f _ => ?_⟩
  · simp
  · simp only [Subalgebra.coe_val, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (C'.valIndep.1 i))

theorem pointLevel_subset_of_le {a' b' : ℕ} (h : b' ≤ a') : X.Lev a' ⊆ X.Lev b' := by
  induction a', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem isRestrictionOfPoint_of_isRestrictionOfCompatiblePoint {S : Subalgebra k Ω} {π : S →ₐ[k] Ω} {P₁ : productChartRing X.C₁ a →ₐ[k] Ω}
    (h : BallPointLevels.IsRestrictionOfCompatiblePoint X S π P₁) : BallPointLevels.IsRestrictionOfPoint X P₁ := by
  obtain ⟨π₂, h1, h2, -⟩ := h
  exact ⟨BallPointLevels.firstChart_productChartRing_le_secondChart X, π₂, h1, h2⟩

theorem isOnBall_identityPoint_val {Z : LaterGaussExtension Y} {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) :
    BallPointLevels.IsOnBall Z C' S (identityPoint Z) S.val :=
  ⟨inUnitBall_val C' S, fun f z h => by simpa [identityPoint] using h, fun i f h => by simp [identityPoint, h],
    fun i z h => by simp [identityPoint, h]⟩

theorem mem_pointLevel_one_of_isRestrictionOfPoint {P₁ : productChartRing X.C₁ a →ₐ[k] Ω} (h : BallPointLevels.IsRestrictionOfPoint X P₁) : P₁ ∈ X.Lev 1 := by
  obtain ⟨h, π, hπ, rfl⟩ := h
  exact pointLevel_subset_of_le (by norm_num) (X.lev_top h π hπ)

end IdentityPoint

open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints.IdentityPoint in
theorem genericShiftMapsInto_of_thetaMapsIntoHenselization (hQ : BallPointLevels.BallPointExtendsWithNorms (X := X) (Y := Y)) (hT : BallPointLevels.ThetaOfBallPointExtends (X := X) (Y := Y))
    (hS : ThetaMapsIntoHenselization (X := X) (Y := Y)) (hA : ThetaCommutesWithPoint (X := X) (Y := Y)) (hB : ThetaMapsIntoGaussBall (X := X) (Y := Y)) :
    GenericShiftMapsInto (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hj D H₀ hc
  obtain ⟨H3, e3⟩ := hS Z j hj D H₀ hc
  obtain ⟨H4, e4⟩ := hA Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hB Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5, fun c ϑ C' S hG hn Q hQ => ?_⟩
  have L1 := e1 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])
  have T2 := e2 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])
  have S3 := e3 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])
  have A4 := e4 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])) S3
  have hShiftBound := e5 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])) S3
  have hΘ : D.Θ = actParameter Z true := hc.2.1
  obtain ⟨lcsm, -, -, -, -, -, -, -⟩ := SpecializedParameterTranslation.specializedParam_mem_small_and_translate_snd_eq hc hj c
  have hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨π, hπ, q1, qa, qv⟩ := hQ
  obtain ⟨qE, qn⟩ := L1 Q π ⟨hπ, q1, qa, qv⟩
  have qR := isRestrictionOfPoint_of_isRestrictionOfCompatiblePoint qE
  have PQ := A4 Q π hπ q1 qa qv qR
  have PR : BallPointLevels.IsRestrictionOfPoint X (D.Θ (specializedParam Z j c Q) Q).1 := by rw [hΘ]; exact T2 Q π ⟨hπ, q1, qa, qv⟩ qE qn
  obtain ⟨iE, iN⟩ := L1 _ _ (isOnBall_identityPoint_val C' S)
  have iR := isRestrictionOfPoint_of_isRestrictionOfCompatiblePoint iE
  have P0 := A4 (identityPoint Z) S.val (inUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
    (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) iR
  have P0R : BallPointLevels.IsRestrictionOfPoint X (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 := by
    rw [hΘ]; exact T2 _ _ (isOnBall_identityPoint_val C' S) iE iN
  have hs : ∀ i, ‖specializedParam Z j c (identityPoint Z) i‖₊ ≤ X.ρ :=
    (hsm _).1 (lcsm _ (by simp [identityPoint, parameterAndGaussVariables]) (by simp [identityPoint, parameterAndGaussVariables]))
  have P0a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 f = a i := by
    intro i f hf
    rw [hΘ]
    show X.mΘ true (specializedParam Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
    rw [((X.moves_apply_coordinate_eq _ (mem_pointLevel_one_of_isRestrictionOfPoint iR) i f hf).1 true _ hs)]
    simpa [identityPoint] using hf
  exact hShiftBound π hπ _ _ PQ P0 PR P0R P0a

set_option maxHeartbeats 800000 in
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints.IdentityPoint in
theorem genericShiftMapsOnto_of_thetaMapsIntoHenselization (hQ : BallPointLevels.BallPointExtendsWithNorms (X := X) (Y := Y)) (hT : BallPointLevels.ThetaOfBallPointExtends (X := X) (Y := Y))
    (hS : ThetaMapsIntoHenselization (X := X) (Y := Y)) (hA : ThetaCommutesWithPoint (X := X) (Y := Y)) (hAi : ThetaInvMapsToBall (X := X) (Y := Y))
    (hB : ThetaMapsOntoGaussBall (X := X) (Y := Y)) : GenericShiftMapsOnto (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨H1, e1⟩ := hQ Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hT Z j hj D H₀ hc
  obtain ⟨H3, e3⟩ := hS Z j hj D H₀ hc
  obtain ⟨H4, e4⟩ := hA Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hAi Z j hj D H₀ hc
  obtain ⟨H6, e6⟩ := hB Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6, fun c ϑ C' S hG hn Q'' hQ'' => ?_⟩
  have L1 := e1 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])
  have T2 := e2 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])
  have S3 := e3 c ϑ C' S hG fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])
  have A4 := e4 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])) S3
  have A5 := e5 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])) S3
  have B6 := e6 c ϑ C' S hG (fun h hh => hn h (by simp only [Finset.mem_union, hh, true_or, or_true])) S3
  have hL : D.Lev = levelSet Z := hc.1
  have hΘ : D.Θ = actParameter Z true := hc.2.1
  obtain ⟨lcsm, -, -, thi2, -, -, -, -⟩ := SpecializedParameterTranslation.specializedParam_mem_small_and_translate_snd_eq hc hj c
  have hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨iE, iN⟩ := L1 _ _ (isOnBall_identityPoint_val C' S)
  have iR := isRestrictionOfPoint_of_isRestrictionOfCompatiblePoint iE
  have P0 := A4 (identityPoint Z) S.val (inUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
    (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) iR
  have P0R : BallPointLevels.IsRestrictionOfPoint X (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 := by
    rw [hΘ]; exact T2 _ _ (isOnBall_identityPoint_val C' S) iE iN
  have hs : ∀ i, ‖specializedParam Z j c (identityPoint Z) i‖₊ ≤ X.ρ :=
    (hsm _).1 (lcsm _ (by simp [identityPoint, parameterAndGaussVariables]) (by simp [identityPoint, parameterAndGaussVariables]))
  have P0a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)).1 f = a i := by
    intro i f hf
    rw [hΘ]
    show X.mΘ true (specializedParam Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
    rw [((X.moves_apply_coordinate_eq _ (mem_pointLevel_one_of_isRestrictionOfPoint iR) i f hf).1 true _ hs)]
    simpa [identityPoint] using hf
  obtain ⟨π, hπ, P, hP, hPR, hPe⟩ := B6 _ P0 P0R P0a Q'' hQ''
  have hQ := A5 π hπ P hP hPR
  obtain ⟨ρ, hρ⟩ := id hQ
  obtain ⟨-, qn⟩ := L1 _ ρ hρ
  have h2 : (D.Θi (specializedParam Z j c P) P).2 = P.2 := thi2 _ _
  have hP2 : P ∈ D.Lev 2 := by
    rw [hL]
    obtain ⟨h, π₂, hπ₂, he⟩ := hPR
    refine ⟨pointLevel_subset_of_le (by norm_num) (he ▸ X.lev_top h π₂ hπ₂), fun i => ?_⟩
    rw [← h2]; exact qn i
  have hl : specializedParam Z j c P ∈ D.small :=
    lcsm P (by rw [← h2]; exact qn 0) (by rw [← h2]; simpa [parameterAndGaussVariables] using qn j.succ)
  refine ⟨_, hQ, ?_⟩
  rw [SpecializedParameterTranslation.specializedParam_translateInv hc hj c, D.Θ_Θi _ hl _ hP2]
  exact hPe

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

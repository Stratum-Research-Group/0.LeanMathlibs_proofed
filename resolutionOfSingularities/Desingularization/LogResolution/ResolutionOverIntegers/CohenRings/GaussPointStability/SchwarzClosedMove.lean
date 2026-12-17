import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PullToExtensionNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem seminorm_le_one_of_isChartLift {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P : UntiltPoint V k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    ∀ a ∈ c.A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1 := fun a ha => by
  simpa using hL.1 a ha

theorem untiltIdealNorm_boundaryIdeal_eq_pullToExtension {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (P : UntiltPoint V k K' t) :
    untiltIdealNorm X'.F.X X'.F.π P = untiltIdealNorm X'.F.X (pullToExtension F₀.X F₀.π) P := by
  unfold untiltIdealNorm
  congr 1
  ext x
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [← X'.piEq R hR], rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [X'.piEq R hR], rfl⟩

variable [FaithfulSMul k K]

theorem untiltIdealNorm_boundaryIdeal_eq_prod_pow (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) [FaithfulSMul k K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}
    (X' : FrameOverBase F₀ l K') (c : ZariskiChart p F₀.π F₀.X) {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ)
    (hP : P ∈ untiltTube X'.F X'.F.X) :
    untiltIdealNorm X'.F.X X'.F.π P = V.v (∏ i, τ i ^ c.C.α i) := by
  rw [untiltIdealNorm_boundaryIdeal_eq_pullToExtension]
  have hA := seminorm_le_one_of_isChartLift hL
  have hval : P.seminorm (algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) = V.v (∏ i, τ i ^ c.C.α i) := by
    rw [seminorm_algebraMap_eq_untiltNorm_of_isChartLift hL _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm, untiltNorm_boundaryMonomial_eq_valuation V c.C hL.2.1
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hL.2.1)]
  rw [← hval]
  have hS : ({((∏ i, c.xA i ^ c.C.α i : c.A) : K)} : Set K) ⊆ c.A := by
    rintro _ rfl
    exact (∏ i, c.xA i ^ c.C.α i : c.A).2
  apply le_antisymm
  · exact untiltIdealNorm_pullToExtension_le hB hVr F₀.var c.sub hS c.pi X'.F.X hA (seminorm_nonneg P _) (by rintro _ rfl; exact le_rfl)
  · obtain ⟨R₁, hR₁X, hR₁⟩ := hP.2.2.1
    obtain ⟨-, R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB K K' F₀ l X' R₁ hR₁X
    exact seminorm_le_untiltIdealNorm_pullToExtension hB hVr F₀.var F₀.idl c.sub c.pi hA hR₁X hR₁ hR₀ hd rfl

end

section
variable (k : Type u) [CommRing k]

theorem closedMoveIdealNormLe_of_chartAxioms [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) : ClosedMoveIdealNormLe k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC _ F₀ N? l X' hBase N J hN hJ P Q hmove
  subst hN
  obtain ⟨hP, hQ, hball, -⟩ := hmove
  obtain ⟨c, j, j', τ, τ', hChartLiftP, hLQ, hSameChart, hdV⟩ := hball
  simp only [Bool.false_eq_true, if_false] at hdV
  obtain ⟨S₀, -, hS₀A, -, hgen⟩ := hJ c.A c.chart c.sub
  have hr0 := untiltIdealNorm_nonneg X'.F.X X'.F.π P
  have hr1 : untiltIdealNorm X'.F.X X'.F.π P < 1 := hP.2.2.2
  have hN1 : 1 ≤ N := hBase.1
  have hdR : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) ≤ untiltIdealNorm X'.F.X X'.F.π P ^ N := by
    have := NNReal.coe_le_coe.2 hdV
    rwa [Real.coe_toNNReal _ (pow_nonneg hr0 N)] at this
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := by
    have : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := lt_of_le_of_lt hdR (pow_lt_one₀ hr0 hr1 (by omega))
    exact_mod_cast this
  obtain ⟨R₁, hR₁X, hR₁⟩ := hP.2.2.1
  obtain ⟨-, R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB K K' F₀.toEquivariantBoundaryVariety l X' R₁ hR₁X
  have hM0 : 0 ≤ max (untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P) (untiltIdealNorm X'.F.X X'.F.π P ^ N) :=
    le_max_of_le_right (pow_nonneg hr0 N)
  apply untiltIdealNorm_pullToExtension_le hB hVr F₀.var c.sub hS₀A hgen X'.F.X (seminorm_le_one_of_isChartLift hLQ) hM0
  intro h hh
  obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (c.fch.ι ⟨h, hS₀A hh⟩)
  have hQs := seminorm_algebraMap_eq_untiltNorm_of_isChartLift hLQ ⟨h, hS₀A hh⟩ s₁ hs₁
  have hPs := seminorm_algebraMap_eq_untiltNorm_of_isChartLift hChartLiftP ⟨h, hS₀A hh⟩ s₁ hs₁
  have hcs := untiltNorm_le_max_chartDistance V hAC c.C hChartLiftP.2.1 hLQ.2.1 hSameChart hd1 s₁
  have hcs' : (untiltNorm V (j' (c.C.definingEquation p)) (j' s₁) : ℝ) ≤
      max (untiltNorm V (j (c.C.definingEquation p)) (j s₁) : ℝ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) := by exact_mod_cast hcs
  have hle := seminorm_le_untiltIdealNorm_pullToExtension hB hVr F₀.var hJ c.sub hgen (seminorm_le_one_of_isChartLift hChartLiftP) hR₁X hR₁ hR₀ hd hh
  rw [hQs]
  refine hcs'.trans (max_le_max ?_ hdR)
  rw [← hPs]
  exact hle

theorem closedMoveSymm_of_chartAxioms [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) : ClosedMoveSymm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC _ F₀ N? l X' hBase N hN P Q hmove
  subst hN
  obtain ⟨hP, hQ, hball, hv⟩ := hmove
  obtain ⟨c, j, j', τ, τ', hChartLiftP, hLQ, hSameChart, hdV⟩ := hball
  simp only [Bool.false_eq_true, if_false] at hdV
  have hr0 := untiltIdealNorm_nonneg X'.F.X X'.F.π P
  have hr1 : untiltIdealNorm X'.F.X X'.F.π P < 1 := hP.2.2.2
  have hN1 : 1 ≤ N := hBase.1
  have hdR : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) ≤ untiltIdealNorm X'.F.X X'.F.π P ^ N := by
    have := NNReal.coe_le_coe.2 hdV
    rwa [Real.coe_toNNReal _ (pow_nonneg hr0 N)] at this
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := by
    have : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := lt_of_le_of_lt hdR (pow_lt_one₀ hr0 hr1 (by omega))
    exact_mod_cast this
  have hπ : untiltIdealNorm X'.F.X X'.F.π Q = untiltIdealNorm X'.F.X X'.F.π P := by
    rw [untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' c hLQ hQ, untiltIdealNorm_boundaryIdeal_eq_prod_pow hB hVr X' c hChartLiftP hP, valuation_boundaryMonomial_eq_of_chartDistance_lt_one V c.C hChartLiftP.2.1 hLQ.2.1 hd1]
  have hsym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j' j = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC c.C j j' j' τ τ' τ' hChartLiftP.2.1 hLQ.2.1 hLQ.2.1
      hSameChart hSameChart hd1 hd1).1
  refine ⟨hQ, hP, ⟨c, j', j, τ', τ, hLQ, hChartLiftP, ClosedMoveSupremum.isNear_symm_of_isLift hChartLiftP.2.1 hLQ.2.1 hSameChart, ?_⟩, ?_⟩
  · simp only [Bool.false_eq_true, if_false]
    rw [hsym, hπ]
    exact hdV
  · intro i
    obtain ⟨vb, cc, h1, h2, h3⟩ := hv i
    simp only [Bool.false_eq_true, if_false] at h3
    obtain ⟨w, hw, hw1⟩ := ClosedOpenMoves.exists_mul_eq_one_of_valuation_eq_one V h3
    refine ⟨vb * cc, w, h2, ?_, ?_⟩
    · rw [mul_assoc, hw, mul_one]
      exact h1
    · simp only [Bool.false_eq_true, if_false]
      exact hw1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma

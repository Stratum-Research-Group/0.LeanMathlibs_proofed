import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

namespace BallSeminorm
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_isInductionLevel (hB : FrobeniusLiftBase Λ p κ red s t φ) (hS : ExistsInitialLevel Λ p κ red s t φ) (hO : ExistsNextFrameWithOrderBound Λ p κ red s t φ)
    (hD : ExistsDivisorAtNextLevel Λ p κ red s t φ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S) :
    ∀ j, j ≤ c → ∃ (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)),
      IsInductionLevel fd XT j H ym xm C := by
  intro j
  induction j with
  | zero => intro _; exact hS hB S c fd XT
  | succ j ih =>
    intro hj
    obtain ⟨H, ym, xm, C, hst⟩ := ih (Nat.le_of_succ_le hj)
    have hjc : j < c := hj
    obtain ⟨C', hC'C, hC', Hp, ia, it, Tp, htor, hhyp, JJ, hJJ, hsnc, hord⟩ :=
      hO hB S c fd XT j hjc H ym xm C hst
    obtain ⟨H', ym', xm', hst'⟩ :=
      hD hB S c fd XT j hjc H ym xm C hst C' hC'C hC' Hp Tp htor hhyp JJ hJJ hsnc hord
    exact ⟨H', ym', xm', C', hst'⟩

theorem hasSncStructureContainingLifts_sub (hB : FrobeniusLiftBase Λ p κ red s t φ) (hDs : TowerSncStructureDescends Λ p κ red s t φ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (XT : BlowupTorsorTower S)
    (C : Set (LocalSeminorm Λ S.K)) (hC : S.IsNhd C) (c : ℕ) (hc : HasSncStructureContainingLifts XT C c) : ∀ k, k ≤ c → HasSncStructureContainingLifts XT C (c - k) := by
  intro k
  induction k with
  | zero => intro _; simpa using hc
  | succ k ih =>
    intro hk
    have h1 := ih (Nat.le_of_succ_le hk)
    have he : c - k = (c - (k + 1)) + 1 := by omega
    rw [he] at h1
    exact hDs hB S XT C (c - (k + 1)) hC h1

theorem idealNorm_lt_one_of_mem_normSphere {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t} {w₀ : LocalSeminorm Λ S.K} (h : w₀ ∈ S.F.normSphere) : idealNorm S.F.X S.F.π w₀ < 1 := by
  rw [h.2]
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by norm_num)

end BallSeminorm

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm in
theorem existsNextFrameWithOrderBound_of_lowerBound_of_order (hLow : PullbackFormIdealLowerBound Λ p κ red s t φ) (hOrd : ExistsNextFrameWithOrder Λ p κ red s t φ) : ExistsNextFrameWithOrderBound Λ p κ red s t φ := by
  intro hB S c fd XT j hj H ym xm C hst
  obtain ⟨hI1, hI2, hI3, C', hC'C, hC', M', hpts⟩ := hLow hB S c fd XT j hj H ym xm C hst
  have htr : Algebra.trdeg Λ H.K = S.N := hst.2.1
  have hsnc : ∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R := hst.2.2.1
  have hqp : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections H.F) := hst.2.2.2.1
  have hr : 4 * (S.N + m + e + 2) + 1 ≤ S.radiusExponent := le_rfl
  obtain ⟨Hp, ia, it, Tp, htor, hhyp, JJ, hJJ, hsncp, hord⟩ :=
    hOrd hB j H S.N S.radiusExponent M' htr hr hqp hsnc _ hI1 hI2 hI3
      {wH | ∃ w₀ ∈ C', ∃ w' ∈ XT.lifts j w₀, wH.R ∈ H.F.X ∧ PointOverResidue xm.η xm.ρ wH w'}
      (by
        rintro wH ⟨w₀, hw₀, w', hw', hR, hov⟩
        refine ⟨(hpts w₀ hw₀ w' hw' wH hR hov).2, ?_⟩
        rw [(hpts w₀ hw₀ w' hw' wH hR hov).1]
        exact idealNorm_lt_one_of_mem_normSphere (hC'.1 hw₀))
  refine ⟨C', hC'C, hC', Hp, ia, it, Tp, htor, hhyp, JJ, hJJ, hsncp, ?_⟩
  intro w₀ hw₀ w' hw' wH hR hov wHp hRp hres hrad
  refine hord wH ⟨w₀, hw₀, w', hw', hR, hov⟩ wHp hRp hres ?_
  rw [(hpts w₀ hw₀ w' hw' wH hR hov).1]
  exact hrad

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm in
theorem exists_sncModelStructure_tubeIsNhd (hT : ExistsBlowupTorsorTower Λ p κ red s t φ) (hF : ExistsLocalDefiningForms Λ p κ red s t φ) (hS : ExistsInitialLevel Λ p κ red s t φ)
    (hLow : PullbackFormIdealLowerBound Λ p κ red s t φ) (hOrd : ExistsNextFrameWithOrder Λ p κ red s t φ) (hD : ExistsDivisorAtNextLevel Λ p κ red s t φ)
    (hE : TowerDescendsAtFullLevel Λ p κ red s t φ) (hDs : TowerSncStructureDescends Λ p κ red s t φ) (hP : ExistsSncStructureNearOfBlowupTube Λ p κ red s t φ)
    (hB : FrobeniusLiftBase Λ p κ red s t φ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : ∃ σ : SncModelStructure S.F, σ.TubeIsNhd {S.w} := by
  obtain ⟨XT⟩ := hT hB S
  obtain ⟨c, ⟨fd⟩⟩ := hF hB S
  obtain ⟨H, ym, xm, C, hst⟩ :=
    exists_isInductionLevel hB hS (existsNextFrameWithOrderBound_of_lowerBound_of_order Λ p κ red s t φ hLow hOrd) hD S c fd XT c le_rfl
  have hC : S.IsNhd C := hst.1
  have h0 := hasSncStructureContainingLifts_sub hB hDs S XT C hC c (hE hB S c fd XT H ym xm C hst) c le_rfl
  rw [Nat.sub_self] at h0
  exact hP hB S XT C hC h0

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm in
theorem existsSncStructureNearOfClosedEmbedding_of_tower (hT : ExistsBlowupTorsorTower Λ p κ red s t φ) (hF : ExistsLocalDefiningForms Λ p κ red s t φ) (hS : ExistsInitialLevel Λ p κ red s t φ)
    (hLow : PullbackFormIdealLowerBound Λ p κ red s t φ) (hOrd : ExistsNextFrameWithOrder Λ p κ red s t φ) (hD : ExistsDivisorAtNextLevel Λ p κ red s t φ)
    (hE : TowerDescendsAtFullLevel Λ p κ red s t φ) (hDs : TowerSncStructureDescends Λ p κ red s t φ) (hP : ExistsSncStructureNearOfBlowupTube Λ p κ red s t φ) :
    ExistsSncStructureNearOfClosedEmbedding Λ p κ red s t φ := by
  intro hB K KY _ _ _ _ _ _ F FY hpY hsc1Y hqp hamb emb w hw wY hover hσ
  obtain ⟨σY, hnear⟩ := hσ
  obtain ⟨N, sY, hamb'⟩ := hamb
  let S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t :=
    ⟨K, KY, F.toEquivariantBoundaryVariety, FY, F.pe, F.algebraMap_mem_boundaryIdeal, hpY, hsc1Y, hqp, emb, w, hw, wY, hover, N, sY, hamb', σY, hnear⟩
  exact exists_sncModelStructure_tubeIsNhd Λ p κ red s t φ hT hF hS hLow hOrd hD hE hDs hP hB S

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

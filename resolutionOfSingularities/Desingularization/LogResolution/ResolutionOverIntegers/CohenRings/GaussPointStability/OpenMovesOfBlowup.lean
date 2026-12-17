import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallPointLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SameGeometricCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint

universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization.eval_ne_zero_of_isUnit (hCy : UntiltFieldIsValued V) {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    {A : Subalgebra k K'} {G : K' → MvPowerSeries (Fin n) (WittVector p O)} {Q : UntiltPoint V k K' tB}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G Q ψ)
    {b : K'} (hb : b ∈ A) {w k₁ : MvPowerSeries (Fin n) (WittVector p O)} (hw : IsUnit w)
    (hGb : G b = w + distinguishedPowerSeries π₀ h * k₁) : Q.η ⟨b, hQ.2.1 hb⟩ ≠ 0 := by
  haveI : IsDomain (UntiltRing V Q.ξ) := (hCy Q.ξ Q.dist).2.1
  rw [hQ.2.2 b hb (hQ.2.1 hb), hGb, map_add, map_mul]
  have h0 : Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ (distinguishedPowerSeries π₀ h) * ψ k₁) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.2
    rw [← hQ.1]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [map_add, h0, add_zero]
  exact (((hw.map ψ).map (Ideal.Quotient.mk _)).map (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ))).ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization.correspondsToBallPoint_localizationAt (hCy : UntiltFieldIsValued V) {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    {A : Subalgebra k K'} {𝔭 : Ideal A} (h𝔭 : 𝔭.IsPrime)
    {κA : A →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})}
    {G : K' → MvPowerSeries (Fin n) (WittVector p O)}
    (hG : ∀ x (hx : x ∈ A), Ideal.Quotient.mk _ (G x) = κA ⟨x, hx⟩)
    (hU : ∀ b : A, b ∉ 𝔭 → ∃ w k₁, IsUnit w ∧ G b = w + distinguishedPowerSeries π₀ h * k₁)
    (ι : localizationAt A 𝔭 →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}))
    (hι : ∀ (r : localizationAt A 𝔭) (a b : A), b ∉ 𝔭 → (r : K') * b = a → ι r * κA b = κA a)
    {Q : UntiltPoint V k K' tB} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G Q ψ) : CorrespondsToBallPoint (localizationAt A 𝔭) ι Q ψ := by
  haveI : IsDomain (UntiltRing V Q.ξ) := (hCy Q.ξ Q.dist).2.1
  have hne : ∀ b : A, b ∉ 𝔭 → Q.η ⟨b, hQ.2.1 b.2⟩ ≠ 0 := fun b hb => by
    obtain ⟨w, k₁, hw, e⟩ := hU b hb
    exact eval_ne_zero_of_isUnit hCy hQ b.2 hw e
  have hbU : ∀ b : A, b ∉ 𝔭 → IsUnitIn Q.R b := fun b hb => by
    by_contra hn
    exact hne b hb ((Q.ker ⟨b, hQ.2.1 b.2⟩).2 hn)
  have hRQ : localizationAt A 𝔭 ≤ Q.R := by
    intro f hf
    obtain ⟨u, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff h𝔭).1 hf
    rw [div_eq_mul_inv]; exact mul_mem (hQ.2.1 u.2) (hbU b hb).2.2
  refine ⟨hQ.1, hRQ, fun r g hg hrQ => ?_⟩
  obtain ⟨u, b, hb, e⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff h𝔭).1 r.2
  have hb0 : (b : K') ≠ 0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb
  have erb : (r : K') * b = u := by rw [e, div_mul_cancel₀ _ hb0]
  have h1 := hι r u b hb erb
  have hGb : Ideal.Quotient.mk _ (G b) = κA b := hG b b.2
  have hGu : Ideal.Quotient.mk _ (G u) = κA u := hG u u.2
  rw [← hg, ← hGb, ← hGu, ← map_mul, Ideal.Quotient.eq] at h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 h1
  have h2 : ψ g * ψ (G b) - ψ (G u) ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)} :=
    Ideal.mem_span_singleton.2 ⟨ψ t, by rw [← map_mul, ← map_sub, ht, map_mul]⟩
  have h3 := algebraMap_untiltRing_mk_eq_zero_of_mem_span (V := V) (Q := Q) hQ.1 h2
  rw [map_sub, map_mul, map_sub, map_mul, ← hQ.2.2 b b.2 (hQ.2.1 b.2), ← hQ.2.2 u u.2 (hQ.2.1 u.2),
    sub_eq_zero] at h3
  have h4 : Q.η ⟨r, hrQ⟩ * Q.η ⟨b, hQ.2.1 b.2⟩ = Q.η ⟨u, hQ.2.1 u.2⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext erb
  rw [← h4] at h3
  exact (mul_right_cancel₀ (hne b hb) h3).symm
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization.openMovesEqUnitBallPointsOfBlowup (k : Type u) [CommRing k] [IsLocalRing k] (hMB : OpenMovesEqUnitBallPoints k) (hNP : ExistsPosNormOfCenter k) : OpenMovesEqUnitBallPointsOfBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hb J P R hJ hPt hR hcR hconst
  obtain ⟨A, 𝔭, h𝔭, rfl, n, π₀, h, κA, G, hπ, hG, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    exists_localization_correspondsToBallPoint_of_moves hMB hNP hFrobeniusLiftBase hAC hCy X' hb hJ hPt hR hcR hconst
  have hU : ∀ b : A, b ∉ 𝔭 → ∃ w k₁, IsUnit w ∧ G b = w + distinguishedPowerSeries π₀ h * k₁ := fun b hb => by
    have hUb := NormalizedBlowupLocalization.isUnitIn_localizationAt (p := 𝔭) hb
    have hPb := hcR.2 b hUb.1
    have hP1 : P.seminorm b = 1 := le_antisymm hPb.1 (not_lt.1 fun hlt => hPb.2.1 hlt hUb)
    have e := seminorm_eq_untiltNorm_of_eval_eq hCy (hcP.2.1 b.2) (hcP.2.2 b b.2 (hcP.2.1 b.2)) hcP.1
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, hP1] at e
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V n π₀ h (G b) hπ (by exact_mod_cast e.symm)
  letI : Algebra A (localizationAt A 𝔭) := (Subalgebra.inclusion (le_localizationAt A 𝔭)).toRingHom.toAlgebra
  haveI : IsLocalization 𝔭.primeCompl (localizationAt A 𝔭) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩⟩
    · have u := NormalizedBlowupLocalization.isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff h𝔭).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K') * b = a
      rw [e, div_mul_cancel₀ _ (NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val hab :)]
  have hκU : ∀ y : 𝔭.primeCompl, IsUnit (κA y) := fun y => by
    obtain ⟨w, k₁, hw, e⟩ := hU y y.2
    have hGy : Ideal.Quotient.mk _ (G ((y : A) : K')) = κA y := hG _ (y : A).2
    rw [← hGy, e, map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, add_zero]
    exact hw.map _
  have hι : ∀ (r : localizationAt A 𝔭) (a b : A), b ∉ 𝔭 → (r : K') * b = a →
      IsLocalization.lift (S := localizationAt A 𝔭) hκU r * κA b = κA a := by
    intro r a b hb e
    have e' : r * algebraMap A (localizationAt A 𝔭) b = algebraMap A (localizationAt A 𝔭) a := Subtype.ext e
    rw [← IsLocalization.lift_eq (S := localizationAt A 𝔭) hκU b, ← IsLocalization.lift_eq (S := localizationAt A 𝔭) hκU a, ← map_mul, e']
  refine ⟨n, π₀, h, IsLocalization.lift (S := localizationAt A 𝔭) hκU, hπ, ⟨ψ₀, hψ₀, correspondsToBallPoint_localizationAt hCy h𝔭 hG hU _ hι hcP⟩,
    fun Q hQ => ?_, fun ε ψ hψ => ?_⟩
  · obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hQ
    exact ⟨ε, ψ, hψ, correspondsToBallPoint_localizationAt hCy h𝔭 hG hU _ hι hQc⟩
  · obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
    exact ⟨Q, hQB, correspondsToBallPoint_localizationAt hCy h𝔭 hG hU _ hι hQc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization

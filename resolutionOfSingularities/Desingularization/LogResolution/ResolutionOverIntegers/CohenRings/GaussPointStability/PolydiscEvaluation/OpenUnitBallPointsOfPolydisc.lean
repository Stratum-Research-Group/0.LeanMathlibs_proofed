import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UntiltNormTeichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.isOpenUnitBallPoint_comp_scaledEmbedding (V : PerfectCompleteValuation p O) (n₀ l : ℕ) (ρ : O) {ε' : Fin (n₀ + l) → O}
    {ψ' : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (h : IsOpenUnitBallPoint V ε' ψ') : IsOpenUnitBallPoint V (fun i => ρ * ε' (Fin.castAdd l i)) (ψ'.comp (scaledEmbedding n₀ l ρ)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one ρ)) (h.1 _)
  · rw [AlgHom.comp_apply, scaledEmbedding_X, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, h.2,
      ← map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.ballRadius_mul_lt (V : PerfectCompleteValuation p O) {n₀ : ℕ} {ρ : O} (hρ : ρ ≠ 0) (ε : Fin n₀ → O) (h : ∀ i, V.v (ε i) < 1) :
    ballRadius V (fun i => ρ * ε i) < V.v ρ := by
  have hpos : 0 < V.v ρ := pos_iff_ne_zero.2 (fun h0 => hρ (V.eq_zero _ h0))
  unfold Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius
  rw [Finset.sup_lt_iff (by simpa using hpos)]
  intro i _
  rw [map_mul]
  exact mul_lt_of_lt_one_right hpos (h i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.exists_isOpenUnitBallPoint_of_polydiscPoint (V : PerfectCompleteValuation p O) (hac : MonicPolynomialsHaveRoots V) {n₀ l : ℕ} {ρ : O} (q : PolydiscPoint p O n₀ l)
    (hq : IsOpenUnitBallPoint V q.1 q.2.1) (hr : ballRadius V q.1 < V.v ρ) (hγ : ∀ j, V.v ((q.2.2 j : O) - 1) < 1)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    ∃ (ε' : Fin (n₀ + l) → O) (ψ' : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) →ₐ[WittVector p O]
      WittVector p O), IsOpenUnitBallPoint V ε' ψ' ∧ (∀ g, ψ' (scaledEmbedding n₀ l ρ g) = q.2.1 g) ∧
      ∀ j, Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (q.2.2 j : O)) =
        Ideal.Quotient.mk (Ideal.span {ξ}) (ψ' (1 + MvPowerSeries.X (Fin.natAdd n₀ j))) := by
  have hi : ∀ i, V.v (q.1 i) < V.v ρ := fun i =>
    lt_of_le_of_lt (Finset.le_sup (f := fun i => V.v (q.1 i)) (Finset.mem_univ i)) hr
  have hd : ∀ i, ∃ e : O, V.v e < 1 ∧ q.1 i = ρ * e := by
    intro i
    obtain ⟨e, he⟩ := V.dvd_of_le (q.1 i) ρ (hi i).le
    refine ⟨e, ?_, he⟩
    have h1 := hi i
    rw [he, map_mul] at h1
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (by positivity)
  choose eB heB heBq using hd
  have hx := fun j => exists_mk_teichmuller_eq_one_add_teichmuller V hξ hac _ (hγ j)
  choose x hx1 hx2 using hx
  let ε' : Fin (n₀ + l) → O := Fin.append eB x
  have hε' : ∀ i, V.v (ε' i) < 1 := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [ε', Fin.append_left] using heB i
    | right j => simpa [ε', Fin.append_right] using hx1 j
  obtain ⟨ψ', hψ'⟩ := ChartDistanceProperties.existsBallPoint V (n₀ + l) ε' hε'
  have hb := isOpenUnitBallPoint_comp_scaledEmbedding V n₀ l ρ hψ'
  have heq : (fun i => ρ * ε' (Fin.castAdd l i)) = q.1 := by
    funext i
    simp [ε', Fin.append_left, heBq]
  rw [heq] at hb
  have hu := ChartDistanceProperties.ballPointUnique V n₀ q.1 _ _ hb hq
  refine ⟨ε', ψ', hψ', fun g => by rw [← hu]; rfl, fun j => ?_⟩
  rw [hx2 j, map_add ψ', map_one ψ', hψ'.2]
  simp [ε', Fin.append_right]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.exists_units_mk_teichmuller_eq_of_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) (hac : MonicPolynomialsHaveRoots V) {n₀ l : ℕ} {ε' : Fin (n₀ + l) → O}
    {ψ' : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hb : IsOpenUnitBallPoint V ε' ψ') {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    ∃ γ : Fin l → Oˣ, (∀ j, V.v ((γ j : O) - 1) < 1) ∧
      ∀ j, Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (γ j : O)) =
        Ideal.Quotient.mk (Ideal.span {ξ}) (ψ' (1 + MvPowerSeries.X (Fin.natAdd n₀ j))) := by
  have h := fun j => exists_unit_mk_teichmuller_eq_one_add_teichmuller V hξ hac (ε' (Fin.natAdd n₀ j)) (hb.1 _)
  choose γ h1 h2 using h
  exact ⟨γ, h1, fun j => by rw [h2 j, map_add ψ', map_one ψ', hb.2]⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { MvPowerSeries.constantCoeff with commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.isOpenUnitBallPoint_constantCoeffAlgHom (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom (p := p) (O := O) n) :=
  ⟨fun i => by simp, fun i => by simp [constantCoeffAlgHom]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding

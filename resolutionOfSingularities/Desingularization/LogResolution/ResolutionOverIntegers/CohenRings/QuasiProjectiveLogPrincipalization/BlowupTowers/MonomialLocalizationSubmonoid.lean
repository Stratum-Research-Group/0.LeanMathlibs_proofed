import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UnitMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToroidalChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToricChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions 
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.monomial (x : Fin n → K) (α : Fin n → ℕ) : K := ∏ i, x i ^ α i

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses (R : Subalgebra k K) (π : IdealSheaf k K) (xs : Finset (Fin n)) (x : Fin n → K) (T : K) (α : Fin n → ℕ)
    (r₀ : ℕ) (w₁ : K) : Prop where
  hπ : π R = spanIn R {monomial x α}
  hxR : ∀ i ∈ xs, x i ∈ R
  hα1 : ∀ i ∈ xs, 1 ≤ α i
  hα0 : ∀ i, i ∉ xs → α i = 0
  hw : IsUnitIn R w₁
  pow_mul_eq_monomial : T ^ r₀ * w₁ = monomial x α
  hr : 0 < r₀
  hnorm : ∀ y : K, IsIntegral R y → y ∈ R

variable {R : Subalgebra k K} {π : IdealSheaf k K} {xs : Finset (Fin n)} {x : Fin n → K} {T : K} {α : Fin n → ℕ}
  {r₀ : ℕ} {w₁ : K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.monomial_mem (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) : monomial x α ∈ R :=
  R.prod_mem (fun i _ => by
    by_cases hi : i ∈ xs
    · exact R.pow_mem (H.hxR i hi) _
    · rw [H.hα0 i hi, pow_zero]; exact R.one_mem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.boundaryIdeal_subset (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) : π R ⊆ R := by
  rw [H.hπ]; intro f hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  exact R.mul_mem c.2 H.monomial_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.monomial_ne_zero (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    monomial x α ≠ 0 := by
  intro h0
  obtain ⟨a₀, ha₀, hrad⟩ := exists_one_le_radicalIn_eq_unitMonomial C hQ
  have hm : unitMonomial C.e a₀ ∈ radicalIn R {unitMonomial C.e a₀} :=
    ⟨unitMonomial_mem_of_nonneg C hQ (fun i => le_trans zero_le_one (ha₀ i)), 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at hm
  obtain ⟨-, m, hm⟩ := hm
  have hsp : spanIn R (π R) ⊆ {0} := by
    rw [H.hπ, h0]
    intro f hf
    have hf' : f ∈ Submodule.span R (Submodule.span R ({0} : Set K) : Set K) := hf
    rw [Submodule.span_eq, Submodule.span_singleton_eq_bot.2 rfl] at hf'
    exact (Submodule.mem_bot R).1 hf'
  have := hsp hm
  exact pow_ne_zero m (Units.ne_zero _) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.coord_ne_zero (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (hxa : monomial x α ≠ 0) : ∀ i ∈ xs, x i ≠ 0 := by
  intro i hi h0
  apply hxa
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (by have := H.hα1 i hi; omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.torsorCoord_ne_zero (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (hxa : monomial x α ≠ 0) : T ≠ 0 := by
  intro h0; apply hxa; rw [← H.pow_mul_eq_monomial, h0, zero_pow (by have := H.hr; omega), zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.torsorCoord_mem (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) : T ∈ R := by
  have hpow : T ^ r₀ ∈ R := by
    have : T ^ r₀ = monomial x α * w₁⁻¹ := by rw [← H.pow_mul_eq_monomial]; have := H.hw.2.1; field_simp
    rw [this]; exact R.mul_mem H.monomial_mem H.hw.2.2
  apply H.hnorm
  exact IsIntegral.of_pow H.hr (by
    have : IsIntegral R (algebraMap R K ⟨_, hpow⟩) := isIntegral_algebraMap
    exact this)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.monomialLocalizationSubmonoid (R : Subalgebra k K) (xa : K) : Submonoid K where
  carrier := {y | ∃ N : ℕ, xa ^ N * y ∈ R}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have : xa ^ (N + M) * (a * b) = (xa ^ N * a) * (xa ^ M * b) := by ring
    rw [this]; exact R.mul_mem hN hM

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.mem_monomialLocalizationSubmonoid_of_mem {xa y : K} (hy : y ∈ R) : y ∈ monomialLocalizationSubmonoid R xa := ⟨0, by simpa using hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.coord_inv_mem_monomialLocalizationSubmonoid (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) {i : Fin n} (hi : i ∈ xs) (hxi : x i ≠ 0) :
    (x i)⁻¹ ∈ monomialLocalizationSubmonoid R (monomial x α) := by
  refine ⟨1, ?_⟩
  have hsplit : monomial x α = x i ^ α i * ∏ j ∈ Finset.univ.erase i, x j ^ α j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hpos := H.hα1 i hi
  have : monomial x α ^ 1 * (x i)⁻¹ = x i ^ (α i - 1) * ∏ j ∈ Finset.univ.erase i, x j ^ α j := by
    rw [pow_one, hsplit]
    have : x i ^ α i = x i ^ (α i - 1) * x i := by rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp
  rw [this]
  refine R.mul_mem (R.pow_mem (H.hxR i hi) _) (R.prod_mem (fun j _ => ?_))
  by_cases hj : j ∈ xs
  · exact R.pow_mem (H.hxR j hj) _
  · rw [H.hα0 j hj, pow_zero]; exact R.one_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.torsorCoord_inv_mem_monomialLocalizationSubmonoid (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (hT : T ≠ 0) : T⁻¹ ∈ monomialLocalizationSubmonoid R (monomial x α) := by
  refine ⟨1, ?_⟩
  have : monomial x α ^ 1 * T⁻¹ = T ^ (r₀ - 1) * w₁ := by
    rw [pow_one, ← H.pow_mul_eq_monomial]
    have : T ^ r₀ = T ^ (r₀ - 1) * T := by rw [← pow_succ]; congr 1; have := H.hr; omega
    rw [this]; field_simp
  rw [this]; exact R.mul_mem (R.pow_mem H.torsorCoord_mem _) H.hw.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.zpow_mem_monomialLocalizationSubmonoid {xa y : K} (hy : y ∈ monomialLocalizationSubmonoid R xa) (hy' : y⁻¹ ∈ monomialLocalizationSubmonoid R xa) (z : ℤ) : y ^ z ∈ monomialLocalizationSubmonoid R xa := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact Submonoid.pow_mem _ hy m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact Submonoid.pow_mem _ hy' m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.laurentMonomial_mem_monomialLocalizationSubmonoid (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : laurentMonomial x T e ∈ monomialLocalizationSubmonoid R (monomial x α) := by
  unfold laurentMonomial
  refine Submonoid.mul_mem _ (Submonoid.prod_mem _ (fun i _ => ?_)) ?_
  · by_cases hi : i ∈ xs
    · exact zpow_mem_monomialLocalizationSubmonoid (mem_monomialLocalizationSubmonoid_of_mem (H.hxR i hi)) (H.coord_inv_mem_monomialLocalizationSubmonoid hi (hx i hi)) _
    · rw [he i hi, zpow_zero]; exact Submonoid.one_mem _
  · exact zpow_mem_monomialLocalizationSubmonoid (mem_monomialLocalizationSubmonoid_of_mem H.torsorCoord_mem) (H.torsorCoord_inv_mem_monomialLocalizationSubmonoid hT) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.laurentMonomial_mem_boundaryMonoid (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (hx : ∀ i ∈ xs, x i ≠ 0) (hT : T ≠ 0)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) (hR : laurentMonomial x T e ∈ R) : laurentMonomial x T e ∈ boundaryMonoid π R := by
  refine ⟨hR, laurentMonomial_ne_zero hx hT he, fun f hf => ⟨H.boundaryIdeal_subset hf, ?_⟩⟩
  rw [H.hπ] at hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  obtain ⟨N, hN⟩ := H.laurentMonomial_mem_monomialLocalizationSubmonoid hx hT (isInLogLattice_neg he)
  refine ⟨N, ?_⟩
  have hne := laurentMonomial_ne_zero hx hT he
  have heq : (c • monomial x α) ^ N = ((c : K) ^ N * (monomial x α ^ N * laurentMonomial x T (-e))) * laurentMonomial x T e := by
    rw [laurentMonomial_neg hx hT he, Submonoid.smul_def, smul_eq_mul, mul_pow]; field_simp
  rw [heq]
  exact Submodule.smul_mem _ (⟨_, R.mul_mem (R.pow_mem c.2 N) hN⟩ : R) (Submodule.subset_span rfl)

end
end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

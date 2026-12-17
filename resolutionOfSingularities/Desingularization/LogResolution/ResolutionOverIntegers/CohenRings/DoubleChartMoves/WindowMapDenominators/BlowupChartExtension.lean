import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BoundaryDenominatorFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

universe u

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.blowupChart (T : Subalgebra k L) {r : ℕ} (f : Fin (r + 1) → T) : Subalgebra k L :=
  Algebra.adjoin k ((T : Set L) ∪ Set.range fun i => (f i : L) / (f 0 : L))

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.exists_ringHom_normalization_blowupChart_extend (Vp : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (T : Subalgebra k L) (hT : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k T) (hfrac : ∀ x : L, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b)
    (ι0 : T →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}))
    {r : ℕ} (f : Fin (r + 1) → T) (a0 : O) (hπ : Vp.v π₀ < 1) (ha0 : a0 ≠ 0) (hf0 : (f 0 : L) ≠ 0)
    (hb : ∀ ε ψ (g : Fin (r + 1) → MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint Vp ε ψ →
      (∀ i, Ideal.Quotient.mk _ (g i) = ι0 (f i)) →
      untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (g 0)) = Vp.v a0 ∧ ∀ i, untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (g i)) ≤ Vp.v a0) :
    ∃ κ : ↥(normalization (blowupChart T f)) →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}),
      ∀ (t : T) (ht : (t : L) ∈ normalization (blowupChart T f)), κ ⟨t, ht⟩ = ι0 t := by
  have : IsFractionRing T L := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, ha, b, hb', -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb'⟩, rfl⟩)
  have : IsIntegrallyClosed T :=
    (isIntegrallyClosed_iff L).mpr (fun {x} hx => ⟨⟨x, hT x hx⟩, rfl⟩)
  have hf0' : f 0 ≠ 0 := fun h0 => hf0 (by rw [h0]; rfl)
  obtain ⟨κ', hκ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.normalizedBlowupChartLiftsToQuotient Vp n T π₀ h ι0 r f a0 hπ ha0 hf0' hb
  let e : FractionRing T ≃ₐ[T] L := FractionRing.algEquiv T L
  let Bsub := Algebra.adjoin T (Set.range fun i => algebraMap T (FractionRing T) (f i) /
    algebraMap T (FractionRing T) (f 0))
  let IC := integralClosure Bsub (FractionRing T)
  have he : ∀ t : T, e.symm (t : L) = algebraMap T (FractionRing T) t := by
    intro t
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    rfl
  have hB : ∀ y ∈ blowupChart T f, e.symm y ∈ Bsub := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · rw [show x = ((⟨x, hx⟩ : T) : L) from rfl, he]
        exact Subalgebra.algebraMap_mem _ _
      · have hq : e.symm ((f i : L) / (f 0 : L)) = algebraMap T (FractionRing T) (f i) /
            algebraMap T (FractionRing T) (f 0) := by
          rw [map_div₀, he, he]
        rw [hq]
        exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c =>
      rw [show algebraMap k L c = ((algebraMap k T c : T) : L) from rfl, he]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  let φ : ↥(blowupChart T f) →+* Bsub :=
    ((e.symm : L →+* FractionRing T).comp (blowupChart T f).val.toRingHom).codRestrict Bsub.toSubsemiring
      (fun y => hB y.1 y.2)
  have hIC : ∀ y ∈ normalization (blowupChart T f), e.symm y ∈ IC := by
    intro y hy
    rw [IntegralClosureLocalization.mem_normalization_iff] at hy
    exact IsIntegral.map_of_comp_eq φ (e.symm : L →+* FractionRing T) (by ext; rfl) hy
  let g0 : ↥(normalization (blowupChart T f)) →+* IC :=
    ((e.symm : L →+* FractionRing T).comp (normalization (blowupChart T f)).val.toRingHom).codRestrict
      IC.toSubsemiring (fun y => hIC y.1 y.2)
  refine ⟨κ'.comp g0, fun t ht => ?_⟩
  have hmem : algebraMap T (FractionRing T) t ∈ IC := by rw [← he]; exact hIC _ ht
  have key := hκ' t hmem
  simp only [RingHom.comp_apply]
  convert key using 2
  exact Subtype.ext (he t)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables

import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

def CohenChartExists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (p : Ideal B) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p) →
    ∃ (n : ℕ) (x : Fin n → Localization.AtPrime p)
      (ι : Localization.AtPrime p →ₐ[k] MvPowerSeries (Fin n) k),
      Function.Injective ι ∧ (∀ i, ι (x i) = MvPowerSeries.X i) ∧
      Ideal.span (Set.range x) = maximalIdeal (Localization.AtPrime p)

def IzumiExtensionExists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (p : Ideal B) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p) →
    ∀ (n : ℕ) (x : Fin n → Localization.AtPrime p)
      (ι : Localization.AtPrime p →ₐ[k] MvPowerSeries (Fin n) k),
      Function.Injective ι → (∀ i, ι (x i) = MvPowerSeries.X i) →
      Ideal.span (Set.range x) = maximalIdeal (Localization.AtPrime p) →
    ∀ μ : AddValuation L (WithTop ℤ), Statement.CompleteModels.IsDivisorial k μ → IsCentredAt μ p →
    ∃ μh : AddValuation (CodimOne.PowerSeries.FormalMeromorphic k (Fin n)) (WithTop ℤ),
      (∀ f : MvPowerSeries (Fin n) k, 0 ≤ μh (algebraMap _ (CodimOne.PowerSeries.FormalMeromorphic k (Fin n)) f)) ∧
      (∀ f ∈ maximalIdeal (MvPowerSeries (Fin n) k), 0 < μh (algebraMap _ (CodimOne.PowerSeries.FormalMeromorphic k (Fin n)) f)) ∧
      ∀ b : B, μh (algebraMap _ (CodimOne.PowerSeries.FormalMeromorphic k (Fin n)) (ι (algebraMap B (Localization.AtPrime p) b))) =
        μ (algebraMap B L b)

end Foliation.AllRanks.Local.GoodLocus

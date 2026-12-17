import LargeCharacteristic.Descent.GenericProjection
import LargeCharacteristic.Excellent.Descent.GenericWeightedProjection

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

include k p in

theorem exists_weightedProjection [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) (hA : IsRegularRing D.A) (z : Ideal B) [z.IsPrime]
    (hz : D.P ≤ z) :
    ∃ (f : ℕ) (F : WeightedProjection (Completion (Localization.AtPrime z)))
      (σ : Fin F.n ≃ Fin D.e ⊕ Fin f) (uz : Fin f → Completion (Localization.AtPrime z)),
      (∀ s, F.φ (MvPowerSeries.X s) = Sum.elim (fun j => toCompletion z (D.Y j)) uz (σ s)) ∧
      (∀ s, F.w s = Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => 0) (σ s)) ∧
      (∃ hm : F.m = D.m, ∀ i : Fin D.m, F.x (Fin.cast hm.symm i) = toCompletion z (D.x i)) ∧
      IsReductionProjection (Completion (Localization.AtPrime z)) F.φ := by
  exact genericProjection_exists D k (p := p) hP hA z hz

end GenericData

end Descent

end LargeCharacteristic.Excellent

end

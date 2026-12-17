import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.Descent.GenericWeightedProjection

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

abbrev toCompletion (z : Ideal B) [z.IsPrime] : B →+* Completion (Localization.AtPrime z) :=
  (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
    (algebraMap B (Localization.AtPrime z))

theorem exists_weightedProjection (hB : Algebra.FiniteType k B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) {ι : Type u} {b : ι → D.A} (hb : IsPBasis p b) (z : Ideal B) [z.IsPrime]
    (hz : D.P ≤ z)
    (hzE : EFTLocal k d (Localization.AtPrime z)) :
    ∃ (f : ℕ) (F : WeightedProjection (Completion (Localization.AtPrime z)))
      (σ : Fin F.n ≃ Fin D.e ⊕ Fin f) (uz : Fin f → Completion (Localization.AtPrime z)),
      (∀ s, F.φ (MvPowerSeries.X s) = Sum.elim (fun j => toCompletion z (D.Y j)) uz (σ s)) ∧
      (∀ s, F.w s = Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => 0) (σ s)) ∧
      (∃ hm : F.m = D.m, ∀ i : Fin D.m, F.x (Fin.cast hm.symm i) = toCompletion z (D.x i)) ∧
      IsReductionProjection (Completion (Localization.AtPrime z)) F.φ := by
  exact genericProjection_exists D k hP hb z hz

end GenericData

end Descent

end LargeCharacteristic

end

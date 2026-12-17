import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def ExistsFlatLocalBoundaryMap (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α β : Fin r → ℤ) (T : ToricAdicChart p A Q e α β), ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  ∃ (z : Ideal T.S) (_ : z.IsPrime), ((p : T.S) ∈ z ∧ T.T.uniformizerCharacter ∈ z) ∧ ∃ φ : R →+* LocalizationQuotient z T.T.boundaryEquation, IsLocalHom φ ∧ φ.Flat ∧
    ∀ (a : A) (ha : (a : K) ∈ R) (s : T.S), T.O.ι a = Ideal.Quotient.mk _ s →
      φ ⟨a, ha⟩ = Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

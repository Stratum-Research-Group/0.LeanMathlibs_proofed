import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def boundaryTube {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K) :
    Set (LocalSeminorm k K) :=
  F.tube {R | R ∈ O ∧ (1 : K) ∉ pullback F.X F.π R}

def ExistsIdealOfLocalRootsOfMaxNorm (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K)
    (G : LocalSeminorm k K → ℝ), IsOpenSubspace O F.X → (∀ w ∈ boundaryTube F O, 0 < G w) →
    (∀ R ∈ O, (1 : K) ∉ pullback F.X F.π R → ∃ Ach, IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ O ∧
      ∃ (d : ℕ) (T : Finset K), 0 < d ∧ (∀ f ∈ T, f ∈ Ach) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ boundaryTube F (spec Ach), G w ^ d = ⨆ f ∈ T, w.v f) →
    ∃ (d : ℕ) (J : IdealSheaf k K), 0 < d ∧ IsCoherentIdeal O J ∧ IsCosupportedIn O J (pullback F.X F.π) ∧
      ∀ w ∈ boundaryTube F O, G w ^ d = idealNorm O J w

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

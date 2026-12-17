import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure UntiltPoint (V : PerfectCompleteValuation p O) (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} (t : Fin m → Λ) where
  ξ : WittVector p O
  dist : IsDistinguished V ξ
  R : Subalgebra Λ K
  η : R →+* UntiltField V ξ
  ker : ∀ x : R, η x = 0 ↔ ¬ IsUnitIn R (x : K)
  adm : ∀ i, untiltFieldNorm V ξ (η (algebraMap Λ R (t i))) < 1
  bdd : ∀ c : Λ, untiltFieldNorm V ξ (η (algebraMap Λ R c)) ≤ 1

variable {V : PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}

open Classical in
noncomputable def UntiltPoint.seminorm (P : UntiltPoint V Λ K t) (f : K) : ℝ :=
  if h : f ∈ P.R then (untiltFieldNorm V P.ξ (P.η ⟨f, h⟩) : ℝ) else 0

def UntiltPoint.LiesOver (P : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K) : Prop := w.R = P.R ∧ ∀ f, w.v f = P.seminorm f
end

def UntiltPointHasSeminorm (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K]
  [FaithfulSMul Λ K] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
  UntiltFieldIsValued V → ∀ P : UntiltPoint V Λ K t, ∃ w : LocalSeminorm Λ K, P.LiesOver w

def SeminormPointLiftsToUntiltPoint (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] :
    Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → ∀ (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), F.p = p →
  ∀ w ∈ F.tube F.X, w.v (p : K) < 1 → (∀ i, w.v (algebraMap Λ K (t i)) < 1) → ∃ P : UntiltPoint V Λ K t, P.LiesOver w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

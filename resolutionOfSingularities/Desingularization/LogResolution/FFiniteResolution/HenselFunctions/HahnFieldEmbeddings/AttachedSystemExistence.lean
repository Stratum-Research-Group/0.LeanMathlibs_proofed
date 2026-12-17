import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GradedPointClass
import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.AbsorbingWords Desingularization.AbsorbingWords.GaussPointIsometries
universe u u' v w x y

def ExistsAttachedSystem : Prop :=
  ∀ (k : Type u) (g : Type u') (K : Type w) (κ : Type v) [Field k] [Field g] [Field K] [Field κ]
    [Algebra k g] [Algebra g K] [Algebra k K] [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.EssFiniteType g K] (p : ℕ) [Fact p.Prime] [CharP k p] (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{v} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{w} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ), (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (n : ℕ) (t : Fin n → K), (∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) →
    ∀ (I : Type x) (N : ℕ) (E : I → Type y) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N),
    (∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1) →
    ∃ S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n,
      (∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q), (S.xi (pointClass v Q hQ h)).1 = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
      (∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q), (S.L (S.xi (pointClass v Q hQ h)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q) ∧
      (∀ σ, σ ∈ S.Gp ↔ ((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
      (∀ (σ : isometriesFixingResidue k κ ι₀.fieldRange) (z : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖z‖ ≤ 1 →
        S.res σ (z.coeff 0) = (((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z).coeff 0) ∧
      (∀ (i : I) (b : Bool) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q) (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ j, ‖a' j‖ ≤ 1) →
        S.IsLegal (pointClass v Q hQ h) (fun j => (a' j).coeff 0) →
        ∃ (Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h' : HasResidueMap ι₀ Q'), (T i).IsTransformedEmbedding b a' Q Q' ∧
          S.mv (i, b) (fun j => (a' j).coeff 0) (pointClass v Q hQ h) = pointClass v Q' hQ' h') ∧
      S.ConnectedNilpotent

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh]

variable {mm : ℕ}

def liftIdealNorms (V : PerfectCompleteValuation p O) (tt : Fin mm → Λ) {jj' : ℕ} (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (w : LocalSeminorm Λ K) : Set ℝ :=
  {t | ∃ (P : UntiltPoint V Λ K tt) (Ph : UntiltPoint V Λ Kh tt) (wh : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph ∧ P.LiesOver w ∧ Ph.LiesOver wh ∧
    wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') ∧ t = idealNorm Fh.X J wh}

def HasLocalMaxForm (V : PerfectCompleteValuation p O) (tt : Fin mm → Λ) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K)
    (J : IdealSheaf Λ Kh) : Prop :=
  ∀ R₀ ∈ O', (1 : K) ∉ pullback F.X F.π R₀ → ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R₀ ∈ spec A ∧ spec A ⊆ O' ∧
    ∃ T : Finset K, (∀ f ∈ T, f ∈ A) ∧ IsCosupportedIn (spec A) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
      ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A), 0 < (⨆ f ∈ T, w.v f) ∧ liftIdealNorms V tt Fh O' J w = {⨆ f ∈ T, w.v f}

noncomputable def descendedNorm (V : PerfectCompleteValuation p O) (tt : Fin mm → Λ) {jj' : ℕ} (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh)
    (w : LocalSeminorm Λ K) : ℝ := sSup (liftIdealNorms V tt Fh O' J w)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap

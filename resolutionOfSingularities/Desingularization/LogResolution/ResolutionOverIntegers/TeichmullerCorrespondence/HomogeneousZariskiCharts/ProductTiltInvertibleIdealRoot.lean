import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

def HasLocalRetractions {Λ K Kh : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] {jj n : ℕ}
    (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh n) (ι : K →ₐ[Λ] Kh) : Prop :=
  ∀ (zc : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) F.X) (R₀ : Subalgebra Λ K), IsHomogeneousZariskiChart F zc → R₀ ∈ spec zc.A →
    ∃ (h : K) (P : Subalgebra Λ Kh) (ρ : P →ₐ[Λ] adjoinInverse zc.A h),
      h ∈ zc.A ∧ h ≠ 0 ∧ R₀ ∈ spec (adjoinInverse zc.A h) ∧ IsNormalAffineChart P ∧
      spec P = {R | R ∈ Fh.X ∧ ∀ a ∈ adjoinInverse zc.A h, ι a ∈ R} ∧
      ∀ (a : adjoinInverse zc.A h) (ha : ι (a : K) ∈ P), ρ ⟨ι (a : K), ha⟩ = a

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {j : ℕ}
  {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t j}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.exists_index_residueMap_coordinate_div_mem (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {R : Subalgebra Λ H.K} (hR : R ∈ H.F.X) :
    ∃ a, ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R := by
  obtain ⟨RY, _, hle, hloc, c, hc⟩ := exists_standardChart_of_mem ym hR
  refine ⟨c, fun i => ?_⟩
  exact ⟨⟨_, hle (hc i)⟩, rfl, (hloc _ (hc i)).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.isHomogeneous_mul {G : TorusGrading Λ H.K j} {x y : H.K} (hx : IsHomogeneous G x) (hy : IsHomogeneous G y) : IsHomogeneous G (x * y) := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨l', hl'⟩ := hy
  exact ⟨l + l', G.mul _ _ _ _ hl hl'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.pow_mem_piece_zero {G : TorusGrading Λ H.K j} {x : H.K} (hx : x ∈ G.pc 0) : ∀ n : ℕ, x ^ n ∈ G.pc 0
  | 0 => by rw [pow_zero]; exact G.one
  | n + 1 => by rw [pow_succ]; simpa using G.mul _ _ _ _ (pow_mem_piece_zero hx n) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.isUnitIn_mul {R : Subalgebra Λ H.K} {x y : H.K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.isUnitIn_one (R : Subalgebra Λ H.K) : IsUnitIn R (1 : H.K) :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.le_of_mem_spec {A R : Subalgebra Λ H.K} (hR : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := hR
  exact fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.exists_isHomogeneous_denominator_of_mem_piece_zero (hG : GradingProperties Λ) {A R : Subalgebra Λ H.K} (hA : H.F.G.IsHomogeneous A) (hR : R ∈ spec A) {x : H.K}
    (hxR : x ∈ R) (hx0 : x ∈ H.F.G.pc 0) : ∃ h ∈ A, IsHomogeneous H.F.G h ∧ IsUnitIn R h ∧ h * x ∈ A := by
  obtain ⟨h, hA', hh, hu, hm⟩ := hG.denom (S := {1}) (x := x) hA hR
    (by rintro f rfl; exact ⟨0, H.F.G.one⟩) ⟨0, hx0⟩
    (Submodule.mem_span_singleton.2 ⟨⟨x, hxR⟩, by simp [Algebra.smul_def]⟩)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
  refine ⟨h, hA', hh, hu, ?_⟩
  rw [← hr]
  simpa [Algebra.smul_def] using r.2

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.homogeneousSections (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (d : ℕ) (P : MvPolynomial (Fin (S.N + 1)) Λ) (A : Subalgebra Λ H.K) : Set H.K :=
  {f | f ∈ A ∧ IsHomogeneous H.F.G f ∧ ∀ R' ∈ spec A, f ∈ pullbackFormIdeal ym d P R'}

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal

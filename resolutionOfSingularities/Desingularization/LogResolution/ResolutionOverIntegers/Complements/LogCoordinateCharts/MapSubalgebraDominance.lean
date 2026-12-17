import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackBoundaryTorusCoord
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable {Λ : Type u} [CommRing Λ]

theorem formIdeal_mono {KY : Type u} [Field KY] [Algebra Λ KY] {N : ℕ} {s : Fin (N + 1) → KY} {d : ℕ}
    {P : MvPolynomial (Fin (N + 1)) Λ} {R R' : Subalgebra Λ KY} (h : R ≤ R') :
    formIdeal s d P R ⊆ formIdeal s d P R' := by
  unfold formIdeal
  exact RadiusTorsor.spanIn_mono h (fun g ⟨a, ha, hg⟩ => ⟨a, fun b => h (ha b), hg⟩)

section
variable {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

theorem comap_eq_mapSubalgebra_symm (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L') : R.comap (e : L →ₐ[Λ] L') = mapSubalgebra e.symm R := by
  ext x
  rw [mem_mapSubalgebra_iff, AlgEquiv.symm_symm]
  rfl

theorem isLocalSubalgebra_mapSubalgebra (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} (h : IsLocalSubalgebra R) : IsLocalSubalgebra (mapSubalgebra e R) := by
  intro x hx
  rcases h (e.symm x) ((mem_mapSubalgebra_iff e).1 hx) with h1 | h1
  · left
    rwa [isUnitIn_mapSubalgebra_iff]
  · right
    rw [isUnitIn_mapSubalgebra_iff]
    simpa using h1

theorem dominates_mapSubalgebra (e : L ≃ₐ[Λ] L') {R S' : Subalgebra Λ L} (h : Dominates S' R) :
    Dominates (mapSubalgebra e S') (mapSubalgebra e R) := by
  refine ⟨mapSubalgebra_mono e h.1, ?_⟩
  rw [nonUnitsIn_mapSubalgebra, nonUnitsIn_mapSubalgebra]
  exact Set.image_mono h.2

theorem mapSubalgebra_trans {L'' : Type u} [Field L''] [Algebra Λ L''] (e : L ≃ₐ[Λ] L') (e' : L' ≃ₐ[Λ] L'')
    (R : Subalgebra Λ L) :
    mapSubalgebra e' (mapSubalgebra e R) = mapSubalgebra (e.trans e') R := by
  ext x
  rw [mem_mapSubalgebra_iff, mem_mapSubalgebra_iff, mem_mapSubalgebra_iff]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport

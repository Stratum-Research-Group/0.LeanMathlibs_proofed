import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k] {K KY : Type u} [Field K] [Algebra k K] [Field KY] [Algebra k KY]

def IsOpenInProjectiveSpace (FY : EquivariantBoundaryVariety k KY 0) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → KY), (∀ a, s a ≠ 0) ∧ IsOpenSubspace FY.X (projectiveClosure (k := k) s) ∧
    AlgebraicIndependent k (fun i : Fin N => s i.succ / s 0) ∧
    ∀ x : KY, ∃ a ∈ projectiveChart (k := k) s 0, ∃ b ∈ projectiveChart (k := k) s 0, b ≠ 0 ∧ x = a / b

structure ClosedEmbedding (F : EquivariantBoundaryVariety k K 0) (FY : EquivariantBoundaryVariety k KY 0) where
  η : Subalgebra k KY
  mem : η ∈ FY.X
  ρ : η →ₐ[k] K
  surj : Function.Surjective ρ
  ker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : KY)
  pts : ∀ R : Subalgebra k K, R ∈ F.X ↔ ∃ RY ∈ FY.X, ∃ h : RY ≤ η, R = (RY.comap η.val).map ρ
  π_eq : ∀ RY ∈ FY.X, ∀ h : RY ≤ η, F.π ((RY.comap η.val).map ρ) = ρ '' {x : η | (x : KY) ∈ FY.π RY}
  π_pre : ∀ RY ∈ FY.X, ∀ h : RY ≤ η, ∀ x : η, (x : KY) ∈ RY →
    ((x : KY) ∈ FY.π RY ↔ ρ x ∈ F.π ((RY.comap η.val).map ρ))
  off : ∀ RY ∈ FY.X, ¬ RY ≤ η → (1 : KY) ∈ FY.π RY

def ClosedEmbedding.PointOver {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0} (e : ClosedEmbedding F FY) (wY : LocalSeminorm k KY) (w : LocalSeminorm k K) : Prop :=
  ∃ h : wY.R ≤ e.η, w.R = (wY.R.comap e.η.val).map e.ρ ∧ ∀ x : e.η, (x : KY) ∈ wY.R → wY.v x = w.v (e.ρ x)
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

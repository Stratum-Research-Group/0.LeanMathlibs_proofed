import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DominantNormalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k] {K KY : Type u} [Field K] [Algebra k K] [Field KY] [Algebra k KY]

export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpace)

structure ClosedSubvarietyEmbedding (F : EquivariantBoundaryVariety k K 0) (FY : EquivariantBoundaryVariety k KY 0) where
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

def ClosedSubvarietyEmbedding.PointLiesOver {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0} (e : ClosedSubvarietyEmbedding F FY) (wY : LocalSeminorm k KY) (w : LocalSeminorm k K) : Prop :=
  ∃ h : wY.R ≤ e.η, w.R = (wY.R.comap e.η.val).map e.ρ ∧ ∀ x : e.η, (x : KY) ∈ wY.R → wY.v x = w.v (e.ρ x)

def IsHyperplaneCoordinateIdeal (p : ℕ) {m : ℕ} (t : Fin m → k) (FY : EquivariantBoundaryVariety k KY 0) (nn : IdealSheaf k KY) : Prop :=
  IsCoherentIdeal FY.X nn ∧ (∀ R ∈ FY.X, (p : KY) ∈ nn R) ∧ (∀ R ∈ FY.X, nn R ⊆ FY.π R) ∧
    ∃ (N : ℕ) (s : Fin (N + 1) → KY) (b : Fin (N + 1)), (∀ a, s a ≠ 0) ∧ IsOpenSubspace FY.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := k) s) ∧
      AlgebraicIndependent k (fun i : Fin N => s i.succ / s 0) ∧
      ∀ a, ∀ R ∈ FY.X, R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := k) s a) →
        nn R = spanIn R ({(p : KY), s b / s a} ∪ Set.range fun i => algebraMap k KY (t i))

def IsOpenBirationalProjectiveEmbedding (FY : EquivariantBoundaryVariety k KY 0) (N : ℕ) (s : Fin (N + 1) → KY) : Prop :=
  (∀ a, s a ≠ 0) ∧ IsOpenSubspace FY.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveClosure (k := k) s) ∧
    AlgebraicIndependent k (fun i : Fin N => s i.succ / s 0) ∧
    ∀ x : KY, ∃ a ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := k) s 0, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := k) s 0, b ≠ 0 ∧ x = a / b

def IsHyperplaneCoordinateIdealWith (p : ℕ) {m : ℕ} (t : Fin m → k) (FY : EquivariantBoundaryVariety k KY 0) (N : ℕ) (s : Fin (N + 1) → KY) (nn : IdealSheaf k KY) : Prop :=
  IsCoherentIdeal FY.X nn ∧ (∀ R ∈ FY.X, (p : KY) ∈ nn R) ∧ (∀ R ∈ FY.X, nn R ⊆ FY.π R) ∧
    ∃ b : Fin (N + 1), ∀ a, ∀ R ∈ FY.X, R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := k) s a) →
        nn R = spanIn R ({(p : KY), s b / s a} ∪ Set.range fun i => algebraMap k KY (t i))
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsAmbientEmbeddingNonvanishing : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X →
    ∀ w ∈ F.normSphere, ∃ (KY : Type u) (_ : Field KY) (_ : Algebra Λ KY) (_ : FaithfulSMul Λ KY) (FY : EquivariantBoundaryVariety Λ KY 0), FY.p = p ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsOpenInProjectiveSpace FY ∧
      ∃ e : ClosedSubvarietyEmbedding F.toEquivariantBoundaryVariety FY, ∃ nn : IdealSheaf Λ KY, IsHyperplaneCoordinateIdeal p t FY nn ∧
        ∀ wY ∈ FY.normSphere, e.PointLiesOver wY w → idealNorm FY.X nn wY ≠ 0

def ExistsAmbientEmbeddingSameCharts : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X →
    ∀ w ∈ F.normSphere, ∃ (KY : Type u) (_ : Field KY) (_ : Algebra Λ KY) (_ : FaithfulSMul Λ KY) (FY : EquivariantBoundaryVariety Λ KY 0), FY.p = p ∧
      ∃ (N : ℕ) (sY : Fin (N + 1) → KY), IsOpenBirationalProjectiveEmbedding FY N sY ∧
      ∃ e : ClosedSubvarietyEmbedding F.toEquivariantBoundaryVariety FY, ∃ nn : IdealSheaf Λ KY, IsHyperplaneCoordinateIdealWith p t FY N sY nn ∧
        ∀ wY ∈ FY.normSphere, e.PointLiesOver wY w → idealNorm FY.X nn wY ≠ 0

def ExistsSncStructureNearOfHyperplaneIdeal : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0), FY.p = p → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsOpenInProjectiveSpace FY →
    ∀ nn : IdealSheaf Λ KY, IsHyperplaneCoordinateIdeal p t FY nn → ∀ w ∈ FY.normSphere, idealNorm FY.X nn w ≠ 0 → ∃ σ : SncModelStructure FY, σ.TubeIsNhd {w}

def ExistsSncStructureNearOfHyperplaneIdealWith : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0), FY.p = p →
    ∀ (N : ℕ) (sY : Fin (N + 1) → KY), IsOpenBirationalProjectiveEmbedding FY N sY →
    ∀ nn : IdealSheaf Λ KY, IsHyperplaneCoordinateIdealWith p t FY N sY nn → ∀ w ∈ FY.normSphere, idealNorm FY.X nn w ≠ 0 → ∃ σ : SncModelStructure FY, σ.TubeIsNhd {w}

def ExistsSncStructureNearOfClosedEmbedding : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : InvertibleBoundaryVariety Λ K 0 p t) (FY : EquivariantBoundaryVariety Λ KY 0), FY.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FY t → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsOpenInProjectiveSpace FY →
    ∀ e : ClosedSubvarietyEmbedding F.toEquivariantBoundaryVariety FY, ∀ w ∈ F.normSphere, ∀ wY, e.PointLiesOver wY w → (∃ σ : SncModelStructure FY, σ.TubeIsNhd {wY}) →
      ∃ σ : SncModelStructure F.toEquivariantBoundaryVariety, σ.TubeIsNhd {w}
end

def NormSphereLiftsAlongClosedEmbedding (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : ClosedSubvarietyEmbedding F FY), ∀ w ∈ F.normSphere, ∃ wY ∈ FY.normSphere, e.PointLiesOver wY w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

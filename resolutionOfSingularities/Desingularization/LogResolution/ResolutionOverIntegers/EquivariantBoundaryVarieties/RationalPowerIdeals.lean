import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

structure SncModelStructure (F : EquivariantBoundaryVariety k K j) where
  W : PointSpace k K
  V : PointSpace k K
  model : F.IsBlowupModel W
  op : IsOpenSubspace V W
  ne : V.Nonempty
  inv : F.G.IsCoveredByHomogeneousCharts V
  snc : ∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R

def SncModelStructure.TubeIsNhd {F : EquivariantBoundaryVariety k K j} (σ : SncModelStructure F) (C : Set (LocalSeminorm k K)) : Prop :=
  C ⊆ F.normSphere ∧ ∃ U : Set (LocalSeminorm k K), @IsOpen _ F.topology U ∧ C ⊆ U ∧ U ∩ F.normSphere ⊆ F.tube σ.V

def SncModelStructure.IsLogBlowup {F : EquivariantBoundaryVariety k K j} (σ σ' : SncModelStructure F) : Prop :=
  ∃ m, IsCoherentIdeal σ.V m ∧ F.G.IsHomogeneousIdeal σ.V m ∧ (∀ R ∈ σ.V, IsMonomialIdealAt (pullback F.X F.π) m R) ∧ σ'.V = normalizedBlowup σ.V m

def SncModelStructure.IsLocallyMonomialNorm {F : EquivariantBoundaryVariety k K j} (σ : SncModelStructure F) (J : IdealSheaf k K) : Prop :=
  ∀ R ∈ σ.V, ∃ B, IsNormalAffineChart B ∧ R ∈ spec B ∧ spec B ⊆ σ.V ∧ ∃ m ∈ B, (∀ R' ∈ spec B, m ∈ boundaryMonoid (pullback F.X F.π) R') ∧
    ∃ n : ℕ, 0 < n ∧ ∀ w ∈ F.tube (spec B), idealNorm F.X J w ^ n = w.v m

structure RationalPowerIdeal (F : EquivariantBoundaryVariety k K j) where
  J : IdealSheaf k K
  D : ℕ
  pos : 0 < D
  q : F.IsAdmissibleIdeal F.X J

structure RationalPowerRatio (F : EquivariantBoundaryVariety k K j) where
  num : RationalPowerIdeal F
  den : RationalPowerIdeal F

def SncModelStructure.IsMonomialAfterLogBlowup {F : EquivariantBoundaryVariety k K j} (σ : SncModelStructure F) (J : IdealSheaf k K) : Prop :=
  σ.IsLocallyMonomialNorm J ∨ ∃ σ', σ.IsLogBlowup σ' ∧ σ'.IsLocallyMonomialNorm J

end

variable (k : Type u) [CommRing k]

def PrincipalOfNormPowEqMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W A J R
  (m : K) (D : ℕ), F.IsBlowupModel W → IsOpenSubspace A W → R ∈ A → IsCoherentIdeal A J → IsCosupportedIn A J (pullback F.X F.π) → m ∈ R → m ≠ 0 →
  0 < D → (∀ w ∈ F.tube {R}, idealNorm A J w ^ D = w.v m) →
  (∀ T : Set K, T.Finite → J R = spanIn R T → ∃ g ∈ T, IsUnitIn R (g ^ D / m)) ∧
  ∀ g ∈ J R, IsUnitIn R (g ^ D / m) → J R = spanIn R {g}

def DominatesAfterLogBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (σ : SncModelStructure F) J,
  F.IsAdmissibleIdeal F.X J → σ.IsMonomialAfterLogBlowup J → ∃ σ' : SncModelStructure F, (σ' = σ ∨ σ.IsLogBlowup σ') ∧ (∀ R ∈ σ'.V, IsPrincipalAt (pullback F.X J) R) ∧
    ∃ I, F.IsAdmissibleIdeal F.X I ∧ IsOpenSubspace σ'.V (normalizedBlowup F.X I) ∧ IsOpenSubspace σ'.V (normalizedBlowup F.X (idealMul I J))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

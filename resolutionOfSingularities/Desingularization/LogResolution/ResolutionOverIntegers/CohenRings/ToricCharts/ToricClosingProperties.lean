import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

def LogRegularLocusHomogeneous (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
  BoundaryContainsParameters F t → ∀ W, F.IsBlowupModel W → (∀ R ∈ W, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) →
    F.G.IsCoveredByHomogeneousCharts {R ∈ W | IsLogRegular (pullback F.X F.π) R}

def LogRegularLocusOpen (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
  BoundaryContainsParameters F t → ∀ W, F.IsBlowupModel W →
    ((∀ R ∈ W, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) → IsOpenSubspace {R ∈ W | IsLogRegular (pullback F.X F.π) R} W) ∧
    ((∀ R ∈ W, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) → F.G.IsCoveredByHomogeneousCharts {R ∈ W | IsLogRegular (pullback F.X F.π) R}) ∧
    IsOpenSubspace {R ∈ W | IsSncAt (pullback F.X F.π) R} W

def ToricResolutionOfPrincipalBoundary (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
  BoundaryContainsParameters F t → ∀ W V,
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X F.π) R) →
  ∃ m, IsCoherentIdeal V m ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) ∧ (∀ R' ∈ normalizedBlowup V m, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R') ∧
    (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → R ∈ normalizedBlowup V m) ∧ (F.G.IsCoveredByHomogeneousCharts V → F.G.IsHomogeneousIdeal V m)

def ExistsNormalizedBlowupCompEq (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
  BoundaryContainsParameters F t → ∀ W V m m',
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsSncAt (pullback F.X F.π) R) → IsCoherentIdeal V m → (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) →
  IsCoherentIdeal (normalizedBlowup V m) m' → (∀ R ∈ normalizedBlowup V m, IsMonomialIdealAt (pullback F.X F.π) m' R) →
  ∃ m'', IsCoherentIdeal V m'' ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m'' R) ∧ normalizedBlowup V m'' = normalizedBlowup (normalizedBlowup V m) m' ∧
    (F.G.IsCoveredByHomogeneousCharts V → F.G.IsHomogeneousIdeal V m → F.G.IsHomogeneousIdeal (normalizedBlowup V m) m' → F.G.IsHomogeneousIdeal V m'')

def ExistsSncLogResolution (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
  BoundaryContainsParameters F t → ∀ W V m,
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsSncAt (pullback F.X F.π) R) → IsCoherentIdeal V m → (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) →
  ∃ m', IsCoherentIdeal V m' ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m' R) ∧
    (∀ R' ∈ normalizedBlowup V m', IsSncAt (pullback F.X F.π) R' ∧ IsPrincipalAt (pullback V m) R') ∧
    ((∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R) → ∀ R' ∈ normalizedBlowup V m', IsPrincipalAt (pullback F.X F.π) R') ∧
    (∀ R ∈ V, IsPrincipalAt m R → IsPrincipalAt (pullback F.X F.π) R → R ∈ normalizedBlowup V m') ∧
    (F.G.IsCoveredByHomogeneousCharts V → F.G.IsHomogeneousIdeal V m → F.G.IsHomogeneousIdeal V m')

def LogRegularPrincipalOfNormalizedBlowup (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j),
  BoundaryContainsParameters F t → ∀ W V m,
  F.IsBlowupModel W → IsOpenSubspace V W → (∀ R ∈ V, IsLogRegularPrincipal (pullback F.X F.π) R) → IsCoherentIdeal V m →
  (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) → ∀ R' ∈ normalizedBlowup V m, IsLogRegularPrincipal (pullback F.X F.π) R'

def RadiusTorsorIsLogRegular (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀
  (W V' : PointSpace Λ K) (N D : IdealSheaf Λ K) (r : ℕ), RadiusTorsorHypotheses F W V' N D r →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
  (∀ R ∈ V', IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X F.π) R) →
  ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, IsLogRegular (pullToExtension V' (pullback F.X F.π)) R'

def ExistsRadiusTorsorFrame (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀
  (W V' : PointSpace Λ K) (N D : IdealSheaf Λ K) (r : ℕ), F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r →
  IsCoherentIdeal V' N → IsCoherentIdeal V' D → F.G.IsHomogeneousIdeal V' N → F.G.IsHomogeneousIdeal V' D → (∀ R ∈ V', N R ⊆ D R) →
  (∀ R ∈ V', (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, N R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, D R = spanIn R {m}) →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (T : K'),
  Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
  ∃ F' : EquivariantBoundaryVariety Λ K' (j + 1), F'.X = radiusTorsorOfIdeals F.G V' N D r T ∧ (∀ R' ∈ F'.X, F'.π R' = pullToExtension V' (pullback F.X F.π) R') ∧
    F'.p = F.p ∧
    (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) ∧ T ∈ F'.G.pc (Fin.snoc 0 1) ∧
    (∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ →
      (∀ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r)) ∧
      ∀ f : K, algebraMap K K' f ∈ radiusTorsorChart A m₁ m₂ r T ↔ f ∈ A) ∧
    (∀ w' : LocalSeminorm Λ K', w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm Λ K, w'.RestrictsTo w ∧ w ∈ F.tube V' ∧
      w'.v T ^ r * idealNorm V' D w = idealNorm V' N w) ∧
    ((∀ R ∈ V', IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X F.π) R) → ∀ R' ∈ F'.X, IsLogRegular F'.π R')

def LogRegularOfCube (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀ (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∀ J, F.IsAdmissibleIdeal F.X J →
  ∀ R ∈ normalizedBlowup F.X J, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R →
  ∀ R' ∈ normalizedBlowup (cube F.X F.π c₀ μ) (pullToExtension F.X J), Dominates (comapBase R') R →
    IsLogRegular (pullback (cube F.X F.π c₀ μ) (pullToExtension F.X F.π)) R'

def ExistsCubeFrame (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀ (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ →
  ∃ F' : EquivariantBoundaryVariety Λ K' (j + 1), F'.X = cube F.X F.π c₀ μ ∧ (∀ R' ∈ F'.X, F'.π R' = pullToExtension F.X F.π R') ∧ F'.p = F.p ∧
    (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) ∧ μ ∈ F'.G.pc (Fin.snoc 0 1) ∧
    (∀ w' : LocalSeminorm Λ K', w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm Λ K, w'.RestrictsTo w ∧ w ∈ F.tube F.X ∧
      idealNorm F.X (idealPow F.π c₀) w ≤ w'.v μ ∧ w'.v μ ≤ 1) ∧
    (∀ w' : LocalSeminorm Λ K', ∀ w : LocalSeminorm Λ K, w'.RestrictsTo w → (w' ∈ F'.normSphere ↔ w ∈ F.normSphere ∧ w' ∈ F'.tube F'.X)) ∧
    (∀ R' ∈ F'.X, μ ∈ boundaryMonoid F'.π R') ∧
    (∀ J, F.IsAdmissibleIdeal F.X J → F'.IsAdmissibleIdeal F'.X (pullToExtension F.X J) ∧
      normalizedBlowup F'.X (pullToExtension F.X J) = cube (normalizedBlowup F.X J) (pullback F.X F.π) c₀ μ ∧
      ∀ R ∈ normalizedBlowup F.X J, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R →
        ∀ R' ∈ normalizedBlowup F'.X (pullToExtension F.X J), Dominates (comapBase R') R → IsLogRegular (pullback F'.X F'.π) R')

def LogRegularPrincipalLocusOpen (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀ W,
  F.IsBlowupModel W → IsOpenSubspace {R ∈ W | IsLogRegularPrincipal (pullback F.X F.π) R} W

def SncLocusOpen (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t → ∀ W,
  F.IsBlowupModel W → IsOpenSubspace {R ∈ W | IsSncAt (pullback F.X F.π) R} W ∧ IsOpenSubspace {R ∈ W | IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R} W

def SeenMonomiallyTransOfContainsParameters (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ (s t₁ J : IdealSheaf Λ K), F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X t₁ → F.IsAdmissibleIdeal F.X J →
      ∀ w ∈ F.normSphere, IsSeenMonomiallyAt F t₁ s w → IsSeenMonomiallyAt F s J w → IsSeenMonomiallyAt F t₁ J w

structure ToricClosingProperties (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop where
  goodInv : LogRegularLocusHomogeneous Λ t
  goodOpen : LogRegularLocusOpen Λ t
  exists_monomial_admissibleIdeal : ToricResolutionOfPrincipalBoundary Λ t
  logComp : ExistsNormalizedBlowupCompEq Λ t
  isLogBlowupTransOfGoodOverBase : IsLogBlowupTransOfGoodOverBase Λ t
  exists_snc_logResolution : ExistsSncLogResolution Λ t
  isLogRegularPrincipal_normalizedBlowup : LogRegularPrincipalOfNormalizedBlowup Λ t
  existsMinimalMonomialExpansion : ExistsMinimalMonomialExpansion Λ t
  existsPersistentMinimalExpansion : ExistsPersistentMinimalExpansion Λ t
  minimalExpansionPersists : MinimalExpansionPersists Λ t
  radiusTorsorOfIdeals_isLogRegular : RadiusTorsorIsLogRegular Λ t
  radiusTorsorI : ExistsRadiusTorsorFrame Λ t
  isLogRegular_cube : LogRegularOfCube Λ t
  existsCubeFrame : ExistsCubeFrame Λ t
  goodPOpen : LogRegularPrincipalLocusOpen Λ t
  sncOpen : SncLocusOpen Λ t
  sncNbhd : ExistsBasicOpenIsSncAt Λ t
  psTransGen : SeenMonomiallyTransOfContainsParameters Λ t

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

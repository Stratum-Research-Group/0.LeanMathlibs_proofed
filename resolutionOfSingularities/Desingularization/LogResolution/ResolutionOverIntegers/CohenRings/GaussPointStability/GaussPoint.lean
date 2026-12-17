import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def IsGaussPoint {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (w g : LocalSeminorm Λ K') : Prop :=
  g.R = ⊤ ∧ ∀ R ∈ X'.F.X, w.IsCentredAt R → ∀ f ∈ R,
    g.v f = sSup {r | ∃ P Q : UntiltPoint V Λ K' t, P.LiesOver w ∧ IsMove (some N) X' P Q true ∧ r = Q.seminorm f}

open Classical in
noncomputable def gaussPoint {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (w : LocalSeminorm Λ K') :
    LocalSeminorm Λ K' :=
  if h : ∃ g, IsGaussPoint V t N X' w g then h.choose else w

def gaussClass {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (w : LocalSeminorm Λ K') : Set (LocalSeminorm Λ K') :=
  {w' | w' ∈ X'.F.normSphere ∧ gaussPoint V t N X' w' = gaussPoint V t N X' w}

noncomputable def supIdealNormOverClosedMoves {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (J : IdealSheaf Λ K')
    (w : LocalSeminorm Λ K') : ℝ :=
  sSup {r | ∃ P Q : UntiltPoint V Λ K' t, P.LiesOver w ∧ IsMove (some N) X' P Q false ∧ r = untiltIdealNorm X'.F.X J Q}

def IsStableAdmissibleIdeal {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (J : IdealSheaf Λ K') : Prop :=
  X'.F.IsAdmissibleIdeal X'.F.X J ∧ IsStableOn V t N? X' X'.F.X X'.F.X J
end

variable (Λ : Type u) [CommRing Λ]

def GaussPointExistsUnique [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, (∃ g, IsGaussPoint V t N X' w g) ∧
    (∀ g g', IsGaussPoint V t N X' w g → IsGaussPoint V t N X' w g' → g = g') ∧
    (w ∈ X'.F.normSphere → gaussPoint V t N X' w ∈ X'.F.normSphere) ∧ gaussPoint V t N X' w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X

def GaussPointIsHomogeneousValuation [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, (∀ f : K', f ≠ 0 → (gaussPoint V t N X' w).v f ≠ 0) ∧
    ∀ (s : Finset (Fin l → ℤ)) (f : (Fin l → ℤ) → K'), (∀ d ∈ s, f d ∈ X'.F.G.pc d) →
      ∀ d ∈ s, (gaussPoint V t N X' w).v (f d) ≤ (gaussPoint V t N X' w).v (∑ d' ∈ s, f d')

def GaussPointIdempotentAndOpenMoveInvariant [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, gaussPoint V t N X' (gaussPoint V t N X' w) = gaussPoint V t N X' w ∧
    ∀ w', IsSeminormMove V t (some N) X' w w' true → gaussPoint V t N X' w' = gaussPoint V t N X' w

def GaussPointRestrictsToBase [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ (XB : FrameOverBase F₀.toEquivariantBoundaryVariety 0 K) (w' : LocalSeminorm Λ K') (w : LocalSeminorm Λ K), TubeCoveredByUntiltPoints V t XB.F → w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X → w'.RestrictsTo w →
    w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube XB.F XB.F.X →
    (gaussPoint V t N X' w').RestrictsTo (gaussPoint V t N XB w)

def GaussPointPreservesMonomialNorms [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ (W U : PointSpace Λ K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U → IsEquivariant V t (some N) X' U →
    ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F U, ∀ R ∈ U, w.IsCentredAt R →
      (∀ f ∈ R, (gaussPoint V t N X' w).v f ≤ 1) ∧ (∀ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, (gaussPoint V t N X' w).v m = w.v m) ∧
      ∀ J, IsStableOn V t (some N) X' W U J → idealNorm W J (gaussPoint V t N X' w) = idealNorm W J w

def ExistsStableIdealOfSupIdealNorm [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety 0 K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ J : IdealSheaf Λ K', X'.F.IsAdmissibleIdeal X'.F.X J → ∃ (Jst : IdealSheaf Λ K') (D : ℕ), 0 < D ∧ IsStableAdmissibleIdeal V t (some N) X' Jst ∧
    ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, idealNorm X'.F.X Jst w = supIdealNormOverClosedMoves V t N X' J w ^ D ∧ supIdealNormOverClosedMoves V t N X' J w = idealNorm X'.F.X J (gaussPoint V t N X' w)

def PrincipalAtCenterOfStableIdeal [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety 0 K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ (J Jst : IdealSheaf Λ K') (D : ℕ), X'.F.IsAdmissibleIdeal X'.F.X J → 0 < D → IsStableAdmissibleIdeal V t (some N) X' Jst →
    (∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, idealNorm X'.F.X Jst w = supIdealNormOverClosedMoves V t N X' J w ^ D) →
    ∀ (W : PointSpace Λ K') (w : LocalSeminorm Λ K') (ξ : Subalgebra Λ K'), X'.F.IsBlowupModel W → ξ ∈ W → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X →
      (gaussPoint V t N X' w).IsCentredAt ξ → ∀ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) ξ, ∀ n : ℕ, 0 < n →
      (∀ w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F {ξ}, idealNorm X'.F.X Jst w' ^ n = w'.v m) → IsPrincipalAt (pullback X'.F.X J) ξ

def LevelClassesCompact [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
  (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  Cardinal.mk Λ < Cardinal.mk (ResClasses V) →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety 0 K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  (∀ w ∈ X'.F.normSphere, gaussClass V t N X' w = {w' | w' ∈ X'.F.normSphere ∧ ∀ J, IsStableAdmissibleIdeal V t (some N) X' J → idealNorm X'.F.X J w' = idealNorm X'.F.X J w} ∧
      @IsCompact _ X'.F.topology (gaussClass V t N X' w)) ∧
    ∀ C : Set (LocalSeminorm Λ K'), @IsCompact _ X'.F.topology C → C ⊆ X'.F.normSphere → @IsCompact _ X'.F.topology (⋃ w ∈ C, gaussClass V t N X' w)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

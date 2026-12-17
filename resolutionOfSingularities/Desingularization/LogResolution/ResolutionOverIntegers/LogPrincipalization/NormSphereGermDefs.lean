import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.CubePatching.UniformizationGerms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] (F : EquivariantBoundaryVariety Λ K 0)

def NormSphere : Type u := {w : LocalSeminorm Λ K // w ∈ F.normSphere}

@[reducible] noncomputable def NormSphere.topology : TopologicalSpace (NormSphere F) := TopologicalSpace.induced Subtype.val F.topology

structure RationalIdeal where
  J : IdealSheaf Λ K
  D : ℕ
  hJ : F.IsAdmissibleIdeal F.X J
  hD : 1 ≤ D

variable {F}

noncomputable def logNorm (a : RationalIdeal F) (w : NormSphere F) : ℝ := Real.log (idealNorm F.X a.J w.1) / a.D

def StableModel (F : EquivariantBoundaryVariety Λ K 0) : Type u := {I : IdealSheaf Λ K // F.IsAdmissibleIdeal F.X I}

def logRegularLocus (F : EquivariantBoundaryVariety Λ K 0) (I : IdealSheaf Λ K) : PointSpace Λ K := {R | R ∈ normalizedBlowup F.X I ∧ IsLogRegular (pullback F.X F.π) R}

def IsMonomiallyBoundedAt (s : StableModel F) (J : IdealSheaf Λ K) (w : NormSphere F) : Prop :=
  ∃ R ∈ logRegularLocus F s.1, w.1.IsCentredAt R ∧ ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R ∧
    pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.1.v m ≤ idealNorm F.X J w.1
end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

def NormSphereGermAxioms (F : EquivariantBoundaryVariety Λ K 0) : Prop :=
  (@CompactSpace (NormSphere F) (NormSphere.topology F)) ∧ (@T2Space (NormSphere F) (NormSphere.topology F)) ∧
  (∀ a : RationalIdeal F, @Continuous _ _ (NormSphere.topology F) _ (logNorm a)) ∧
  (∀ (s : StableModel F) w, IsMonomiallyBoundedAt s (fun R => (R : Set K)) w → IsMonomiallyBoundedAt s s.1 w ∧ IsMonomiallyBoundedAt s F.π w) ∧
  (∀ (s t : StableModel F) J w, F.IsAdmissibleIdeal F.X J → IsMonomiallyBoundedAt t s.1 w → IsMonomiallyBoundedAt s J w → IsMonomiallyBoundedAt t J w) ∧
  (∀ (s : StableModel F) (a b : IdealSheaf Λ K) w, F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → (IsMonomiallyBoundedAt s (idealMul a b) w ↔ IsMonomiallyBoundedAt s a w ∧ IsMonomiallyBoundedAt s b w)) ∧
  (∀ (s : StableModel F) (a b : IdealSheaf Λ K) w, F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → IsMonomiallyBoundedAt s a w → IsMonomiallyBoundedAt s b w → IsMonomiallyBoundedAt s (idealAdd a b) w) ∧
  (∀ (s : StableModel F) (a : IdealSheaf Λ K) (n : ℕ) w, F.IsAdmissibleIdeal F.X a → 0 < n → (IsMonomiallyBoundedAt s (idealPow a n) w ↔ IsMonomiallyBoundedAt s a w)) ∧
  (∀ (s : StableModel F) (a b J J' : RationalIdeal F) (w : NormSphere F), IsMonomiallyBoundedAt s a.J w → IsMonomiallyBoundedAt s b.J w →
    (∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') → IsMonomiallyBoundedAt s J.J w → IsMonomiallyBoundedAt s J'.J w)
end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

def ExistsSncPrincipalizingModel (F : EquivariantBoundaryVariety Λ K 0) : Prop :=
  ∀ (s : StableModel F) (J : IdealSheaf Λ K), F.IsAdmissibleIdeal F.X J → (∀ w : NormSphere F, IsMonomiallyBoundedAt s J w) →
    ∃ J', F.IsAdmissibleIdeal F.X J' ∧ ∀ R ∈ normalizedBlowup F.X J',
      ((1 : K) ∉ pullback F.X F.π R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧ IsPrincipalAt (pullback F.X J) R

def StableModelGoodNearStructure (F : EquivariantBoundaryVariety Λ K 0) : Prop :=
  ∀ w : NormSphere F, (∃ σ : SncModelStructure F, σ.TubeIsNhd {w.1}) →
    ∃ (s : StableModel F) (U : Set (NormSphere F)), @IsOpen _ (NormSphere.topology F) U ∧ w ∈ U ∧ ∀ w' ∈ U, IsMonomiallyBoundedAt s (fun R => (R : Set K)) w'
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

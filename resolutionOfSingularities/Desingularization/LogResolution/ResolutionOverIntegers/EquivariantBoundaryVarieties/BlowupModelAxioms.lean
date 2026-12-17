import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
def idealAdd (I J : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R (I R ∪ J R)
end
variable (k : Type u) [CommRing k]
def NormalizedBlowupIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (W : PointSpace k K) J, ∀ S ∈ normalizedBlowup W J,
  ∀ x : K, IsIntegral S x → x ∈ S
def OpenSubsetIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (V W : PointSpace k K),
  IsNormalVariety W → IsOpenSubspace V W → V.Nonempty → IsNormalVariety V
def InvariantInter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (G : TorusGrading k K j) (V V' : PointSpace k K),
  G.IsCoveredByHomogeneousCharts V → G.IsCoveredByHomogeneousCharts V' → G.IsCoveredByHomogeneousCharts (V ∩ V')
def BaseIsModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j), F.IsBlowupModel F.X
def BoundaryPowSubset : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) J,
  F.IsAdmissibleIdeal F.X J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.X, idealPow F.π M R ⊆ J R
def ExistsPosNormOfCenter : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) J,
  F.IsAdmissibleIdeal F.X J → ∀ w ∈ F.tube F.X, ∀ R ∈ F.X, w.IsCentredAt R → ∃ f ∈ J R, 0 < w.v f
def PullbackIsAdmissibleIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V J,
  F.IsBlowupModel W → IsOpenSubspace V W → F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal V (pullback F.X J)
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

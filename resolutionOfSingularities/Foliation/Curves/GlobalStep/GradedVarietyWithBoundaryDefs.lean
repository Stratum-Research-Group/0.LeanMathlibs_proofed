import Foliation.Compat.Algebra.TubeTopologyProperties

open scoped BigOperators
namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure GradedVarietyWithBoundary (k K : Type u) [Field k] [Field K] [Algebra k K] (j : ℕ) where
  space : Model k K
  grading : TorusGrading k K j
  π : IdealSheaf k K
  isVariety : IsNormalVariety space
  grading_isCoveredByInvariantCharts : grading.IsCoveredByInvariantCharts space
  isCoherentIdeal_boundaryIdeal : IsCoherentIdeal space π
  πinv : grading.IsInvariantIdeal space π

def GradedVarietyWithBoundary.tube {j} (F : GradedVarietyWithBoundary k K j) (A : Model k K) : Set (SeminormPoint k K) :=
  {w | w.R ∈ F.space ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ A, w.HasCenter R}
def GradedVarietyWithBoundary.normalizedTubePoints {j} (F : GradedVarietyWithBoundary k K j) : Set (SeminormPoint k K) :=
  {w | w ∈ F.tube F.space ∧ idealNorm F.space F.π w = Real.exp (-1)}

@[reducible] noncomputable def GradedVarietyWithBoundary.normTopology {j} (F : GradedVarietyWithBoundary k K j) : TopologicalSpace (SeminormPoint k K) :=
  ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.space J ∧ IsCosupportedIn F.space J F.π},
    TopologicalSpace.induced (idealNorm F.space J.1) inferInstance
def GradedVarietyWithBoundary.IsAdmissibleIdeal {j} (F : GradedVarietyWithBoundary k K j) (W : Model k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ F.grading.IsInvariantIdeal W J ∧ IsCosupportedIn W J (pullback F.space F.π)
def GradedVarietyWithBoundary.IsModel {j} (F : GradedVarietyWithBoundary k K j) (W : Model k K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.space J ∧ W = normalizedBlowup F.space J

def trivialGrading : TorusGrading k K 0 where
  pc := fun _ => ⊤
  one := Submodule.mem_top
  mul := fun _ _ _ _ _ _ => Submodule.mem_top
  inv := fun _ _ _ => Submodule.mem_top
  indep := by
    intro i
    have : (⨆ (j : Fin 0 → ℤ) (_ : j ≠ i), (⊤ : Submodule k K)) = ⊥ := by
      simp [Subsingleton.elim _ i]
    rw [this]; exact disjoint_bot_right
  frac := fun x => ⟨x, by simp, 1, by simp, one_ne_zero, by simp⟩

theorem trivialGrading_inv (A : Subalgebra k K) : (trivialGrading : TorusGrading k K 0).IsInvariant A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem (0 : Fin 0 → ℤ) (Submodule.mem_inf.2 ⟨Submodule.mem_top, hx⟩)

theorem trivialGrading_isCoveredByInvariantCharts {W : Model k K} (hW : IsNormalVariety W) : (trivialGrading : TorusGrading k K 0).IsCoveredByInvariantCharts W := by
  intro R hR
  obtain ⟨⟨s, -, -, hc, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  refine ⟨A, hc A hA, trivialGrading_inv A, hRA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

theorem trivialGrading_isInvariantIdeal {V : Model k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) : (trivialGrading : TorusGrading k K 0).IsInvariantIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  exact ⟨S, hSA, fun _ _ => ⟨0, Submodule.mem_top⟩, hS⟩

def GradedVarietyWithBoundary.ofVariety (W : Model k K) (hW : IsNormalVariety W) (π : IdealSheaf k K) (hπ : IsCoherentIdeal W π) : GradedVarietyWithBoundary k K 0 where
  space := W
  grading := trivialGrading
  π := π
  isVariety := hW
  grading_isCoveredByInvariantCharts := trivialGrading_isCoveredByInvariantCharts hW
  isCoherentIdeal_boundaryIdeal := hπ
  πinv := trivialGrading_isInvariantIdeal hπ

end

variable (k : Type u) [Field k]

def NormalizedBlowupIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) (W : Model k K) J,
  IsNormalVariety W → F.grading.IsCoveredByInvariantCharts W → IsCoherentIdeal W J → F.grading.IsInvariantIdeal W J →
  IsNormalVariety (normalizedBlowup W J) ∧ F.grading.IsCoveredByInvariantCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : SeminormPoint k K, (∃ R ∈ W, w.HasCenter R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.HasCenter R'
def NormalizedTubePointsCompact : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j),
  @IsCompact _ F.normTopology F.normalizedTubePoints ∧ (∀ w ∈ F.normalizedTubePoints, ∀ w' ∈ F.normalizedTubePoints, @Inseparable _ F.normTopology w w' → w = w') ∧
  ∀ W V, F.IsModel W → IsOpenSubspace V W →
    @IsClosed _ (F.normTopology.induced (Subtype.val : F.normalizedTubePoints → SeminormPoint k K)) (Subtype.val ⁻¹' F.tube V)
def IntegralClosureEqOfNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) W A I J,
  F.IsModel W → IsOpenSubspace A W → IsCoherentIdeal A I → IsCoherentIdeal A J →
  (∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) → (∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J
def IsOpenInNormalizedBlowupOfNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) W A J₁ J₂ c,
  F.IsModel W → F.IsAdmissibleIdeal W J₁ → F.IsAdmissibleIdeal W J₂ → F.IsAdmissibleIdeal W c → (∀ R ∈ W, mulIdeal J₂ c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J₁ R)) →
  IsOpenSubspace A (normalizedBlowup W J₂) → (∀ R ∈ A, IsPrincipalAt (pullback W c) R) →
  (∀ w ∈ F.tube A, idealNorm W J₁ w = idealNorm W (mulIdeal J₂ c) w) → IsOpenSubspace A (normalizedBlowup W J₁)

def BlowupOfBlowupIsBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) J J',
  F.IsAdmissibleIdeal F.space J → F.IsAdmissibleIdeal (normalizedBlowup F.space J) J' → ∃ (J'' : IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.space J'' ∧
    normalizedBlowup F.space J'' = normalizedBlowup (normalizedBlowup F.space J) J' ∧
    ∀ w ∈ F.tube F.space, idealNorm F.space J'' w = idealNorm F.space J w ^ d * idealNorm (normalizedBlowup F.space J) J' w
def AdmissibleIdealExtendsByClosure : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) W V J,
  F.IsModel W → IsOpenSubspace V W → V.Nonempty → F.grading.IsCoveredByInvariantCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (extendByClosure V J) ∧ ∀ R ∈ V, extendByClosure V J R = J R

def IsModelSelf : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j), F.IsModel F.space

def ExistsPowBoundaryIdealLe : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) J,
  F.IsAdmissibleIdeal F.space J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.space, powIdeal F.π M R ⊆ J R

def ExistsMemIdealValuationPos : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) J,
  F.IsAdmissibleIdeal F.space J → ∀ w ∈ F.tube F.space, ∀ R ∈ F.space, w.HasCenter R → ∃ f ∈ J R, 0 < w.v f

def PullbackIsAdmissible : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : GradedVarietyWithBoundary k K j) W V J,
  F.IsModel W → IsOpenSubspace V W → F.IsAdmissibleIdeal F.space J → F.IsAdmissibleIdeal V (pullback F.space J)

def TubePointsSeparatedByIdealNorms : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W V : Model k K} {w w' : SeminormPoint k K},
  F.IsModel W → IsOpenSubspace V W → w ∈ F.tube V → w' ∈ F.tube V → idealNorm F.space F.π w < 1 →
  (∀ J, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.space F.π) → idealNorm V J w = idealNorm V J w') → w = w'

def IsCompactCentredOnChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W : Model k K} {A},
  F.IsModel W → IsAffineChart A → spec A ⊆ W → @IsCompact _ F.normTopology (F.normalizedTubePoints ∩ F.tube (spec A))

structure NormTopologyProperties : Prop where
  continuousOn_idealNorm : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W : Model k K} {J}, F.IsModel W → IsCoherentIdeal W J →
    @ContinuousOn _ _ F.normTopology _ (idealNorm W J) F.normalizedTubePoints
  continuousOn_idealNorm_inter_tube : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W V : Model k K} {J}, F.IsModel W →
    IsOpenSubspace V W → IsCoherentIdeal V J → @ContinuousOn _ _ F.normTopology _ (idealNorm V J) (F.normalizedTubePoints ∩ F.tube V)
  continuousOn_apply_of_mem_chart : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W : Model k K} {A} {f : K}, F.IsModel W →
    IsAffineChart A → spec A ⊆ W → f ∈ A → @ContinuousOn _ _ F.normTopology _ (fun w => w.v f) (F.normalizedTubePoints ∩ F.tube (spec A))
  isCompact_inter_tube : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W V : Model k K}, F.IsModel W → IsOpenSubspace V W →
    @IsCompact _ F.normTopology (F.normalizedTubePoints ∩ F.tube V)
  normalizedTubePointsCompact : NormalizedTubePointsCompact k

structure ModelProperties : Prop where
  isVariety_and_modif_of_isModel : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W}, F.IsModel W → IsNormalVariety W ∧ F.grading.IsCoveredByInvariantCharts W ∧
    IsProperBirational W F.space ∧ F.IsAdmissibleIdeal W (pullback F.space F.π) ∧ F.tube W = F.tube F.space ∧
    ∀ R, (R ∈ W ∧ (1 : K) ∈ pullback F.space F.π R) ↔ (R ∈ F.space ∧ (1 : K) ∈ F.π R)
  isModel_self : ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : GradedVarietyWithBoundary k K j), F.IsModel F.space ∧ F.IsAdmissibleIdeal F.space F.π
  isModel_normalizedBlowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W J}, F.IsModel W → F.IsAdmissibleIdeal W J → F.IsModel (normalizedBlowup W J)
  existsUnique_center : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W w}, F.IsModel W → w ∈ F.tube F.space →
    ∃! R, R ∈ W ∧ w.HasCenter R

  exists_tube_point_center : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W R}, F.IsModel W → R ∈ W →
    (∃ w ∈ F.tube F.space, w.R = ⊤ ∧ w.HasCenter R) ∧ ((1 : K) ∉ pullback F.space F.π R → ∃ w ∈ F.normalizedTubePoints, w.R = ⊤ ∧ w.HasCenter R)
  idealNorm_pos : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W V J w}, F.IsModel W → IsOpenSubspace V W → IsCoherentIdeal V J →
    IsCosupportedIn V J (pullback F.space F.π) → w ∈ F.tube V → 0 < idealNorm V J w
  isAdmissibleIdeal_idealOps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W V I J}, F.IsModel W → IsOpenSubspace V W → F.IsAdmissibleIdeal V I →
    F.IsAdmissibleIdeal V J → F.IsAdmissibleIdeal V (mulIdeal I J) ∧ F.IsAdmissibleIdeal V (addIdeal I J) ∧ (∀ n, F.IsAdmissibleIdeal V (powIdeal I n)) ∧ F.IsAdmissibleIdeal V (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I) ∧
      F.IsAdmissibleIdeal V (radicalIdeal I)
  exists_common_modif : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : GradedVarietyWithBoundary k K j} {W W'}, F.IsModel W → F.IsModel W' →
    ∃ W'', F.IsModel W'' ∧ IsProperBirational W'' W ∧ IsProperBirational W'' W'
  pullbackIsAdmissible : PullbackIsAdmissible k
  existsPowBoundaryIdealLe : ExistsPowBoundaryIdealLe k
  admissibleIdealExtendsByClosure : AdmissibleIdealExtendsByClosure k
  blowupOfBlowupIsBlowup : BlowupOfBlowupIsBlowup k
end Foliation.Curves.GlobalStep

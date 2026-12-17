import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SpanInRadicalIn
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hL.var.pt h hR⟩

theorem isPoint_of_mem (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt h hR
  exact ⟨A, hA, hRA⟩

theorem isPoint_of_mem_normalizedBlowup (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) : IsPoint R :=
  isPoint_of_mem hL (hL.normalizedBlowup.var h hJ).1 hR

theorem isIntegral_mono (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem normalization_le_of_le (hL : CommutativeAlgebraHypotheses k) {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (isIntegral_mono hL h hz)

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro z hz
  unfold GlobalPresentations.normalization
  apply Algebra.subset_adjoin
  show IsIntegral A z
  exact isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A))

theorem normalization_mono (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B := by
  unfold GlobalPresentations.normalization
  exact Algebra.adjoin_mono fun z hz => isIntegral_mono hL h hz

theorem isUnitIn_support_of_apply_pos {w : SeminormPoint k K} {f : K} (hf : f ∈ w.R) (h : 0 < w.v f) : IsUnitIn w.R f := by
  by_contra hn
  have := (w.supp f hf).2 hn
  linarith

theorem apply_le_one_of_hasCenter {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hf : f ∈ R) : w.v f ≤ 1 :=
  (hc.2 f hf).1

variable {j : ℕ}

theorem idealNorm_pos_exists_generator_eq (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.HasCenterOn R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = spanIn R T) :
    0 < idealNorm F.X J w ∧ (∃ g ∈ T, idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (isOpenIn_self hL F.var) hJ.1 hJ.2.2 hw, hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem pullback_boundaryIdeal_eq_span_of_dominates (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) :
    pullback F.X F.π S = spanIn S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_mono le_rfl (spanIn_mono hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_mono le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

theorem mem_monomials_pullback_iff (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) {m : K} :
    m ∈ monomials (pullback F.X F.π) S ↔ m ∈ S ∧ m ≠ 0 ∧ p ∈ radicalIn S {m} := by
  have hπ := pullback_boundaryIdeal_eq_span_of_dominates hL hR₁ hp hS hd
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 (by rw [hπ]; exact subset_spanIn S {p} rfl)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, subset_radicalIn_of_eq_spanIn_singleton hπ h3⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff

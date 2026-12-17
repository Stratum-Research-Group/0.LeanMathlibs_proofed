import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SpanInRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hL : AlgebraicLemmas vk) {W : ModelSpace vk K} (h : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hL.var.pt h hR⟩

theorem isPoint_of_mem_of_isSeparatedVariety (hL : AlgebraicLemmas vk) {W : ModelSpace vk K} (h : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt h hR
  exact ⟨A, hA, hRA⟩

theorem isPoint_of_mem_normalizedBlowup (hL : AlgebraicLemmas vk) {W : ModelSpace vk K} (h : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J)
    {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup W J) : IsPoint R :=
  isPoint_of_mem_of_isSeparatedVariety hL (hL.normalizedBlowup_properties.var h hJ).1 hR

theorem isIntegral_of_le (hL : AlgebraicLemmas vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem normalization_le_of_isNormal (hL : AlgebraicLemmas vk) {A R : Subalgebra vk.integer K} (hR : IsNormal R) (h : A ≤ R) : GlobalPrincipalization.normalization A ≤ R := by
  unfold GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (isIntegral_of_le hL h hz)

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro z hz
  unfold GlobalPrincipalization.normalization
  apply Algebra.subset_adjoin
  show IsIntegral A z
  exact isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A))

theorem normalization_mono (hL : AlgebraicLemmas vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) : GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization B := by
  unfold GlobalPrincipalization.normalization
  exact Algebra.adjoin_mono fun z hz => isIntegral_of_le hL h hz

theorem isUnitIn_support_of_toFun_pos {w : SeminormPoint vk K} {f : K} (hf : f ∈ w.R) (h : 0 < w.v f) : IsUnitIn w.R f := by
  by_contra hn
  have := (w.supp f hf).2 hn
  linarith

theorem toFun_le_one_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {f : K} (hf : f ∈ R) : w.v f ≤ 1 :=
  (hc.2 f hf).1

variable {j : ℕ}

theorem idealNorm_eq_max_toFun_of_span_eq (hL : AlgebraicLemmas vk) {F : EquivariantVarietyWithBoundary vk K j} {J : IdealSheaf vk K} (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint vk K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) (hc : w.HasCenter R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = span R T) :
    0 < idealNorm F.X J w ∧ (∃ g ∈ T, idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (isOpenIn_self hL F.var) hJ.1 hJ.2.2 hw, hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem pullback_eq_span_of_dominates (hL : AlgebraicLemmas vk) {F : EquivariantVarietyWithBoundary vk K j} {R₁ : Subalgebra vk.integer K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = span R₁ {p}) {S : Subalgebra vk.integer K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) :
    pullback F.X F.π S = span S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_subset_spanIn le_rfl (spanIn_subset_spanIn hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_subset_spanIn le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

theorem mem_monomials_pullback_iff_mem_radical (hL : AlgebraicLemmas vk) {F : EquivariantVarietyWithBoundary vk K j} {R₁ : Subalgebra vk.integer K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = span R₁ {p}) {S : Subalgebra vk.integer K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) {m : K} :
    m ∈ monomials (pullback F.X F.π) S ↔ m ∈ S ∧ m ≠ 0 ∧ p ∈ radical S {m} := by
  have hπ := pullback_eq_span_of_dominates hL hR₁ hp hS hd
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 (by rw [hπ]; exact subset_spanIn S {p} rfl)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, subset_rad_of_eq_spanIn_singleton hπ h3⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff

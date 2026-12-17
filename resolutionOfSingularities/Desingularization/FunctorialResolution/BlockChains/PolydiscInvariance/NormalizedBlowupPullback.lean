import Desingularization.SemistableReduction.PolydiscInvariance.NormalizedBlowupPullback
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isOpenSubspace_self (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hL.var.pt h hR⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt h hR
  exact ⟨A, hA, hRA⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem_normalizedBlowup (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup W J) : IsPoint R :=
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isPoint_of_mem hL (hL.normalizedBlowupChartDescription.var h hJ).1 hR

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isIntegral_of_le (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.normalization_le_of_isNormal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : Desingularization.LogRegularModels.normalization A ≤ R := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isIntegral_of_le hL h hz)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.normalization_mono (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A B : Subalgebra k K} (h : A ≤ B) : Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B := by
  unfold Desingularization.LogRegularModels.normalization
  exact Algebra.adjoin_mono fun z hz => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isIntegral_of_le hL h hz

variable {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.idealNorm_pos_and_attained_of_eq_spanIn (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.HasCenter R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = Desingularization.LogRegularModels.spanIn R T) :
    0 < Desingularization.LogRegularModels.idealNorm F.X J w ∧ (∃ g ∈ T, Desingularization.LogRegularModels.idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ Desingularization.LogRegularModels.idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.isOpenSubspace_self hL F.var) hJ.1 hJ.2.2 hw,
    hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.pullback_boundaryIdeal_eq_spanIn_singleton (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = Desingularization.LogRegularModels.spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₁) :
    Desingularization.LogRegularModels.pullback F.X F.π S = Desingularization.LogRegularModels.spanIn S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_subset_spanIn le_rfl (spanIn_subset_spanIn hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_subset_spanIn le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_monomials_pullback_iff (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = Desingularization.LogRegularModels.spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₁) {m : K} :
    m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) S ↔ m ∈ S ∧ m ≠ 0 ∧ p ∈ Desingularization.LogRegularModels.radical S {m} := by
  have hπ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.pullback_boundaryIdeal_eq_spanIn_singleton hL hR₁ hp hS hd
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 (by rw [hπ]; exact subset_spanIn S {p} rfl)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, subset_radical_of_eq_spanIn_singleton hπ h3⟩

end
end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall

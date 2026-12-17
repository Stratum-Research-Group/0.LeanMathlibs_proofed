import Desingularization.SemistableReduction.CubeCharts.SpanInNormalization
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isOpenSubspace_self (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hL.var.pt h hR⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isPoint_of_mem (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt h hR
  exact ⟨A, hA, hRA⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isPoint_of_mem_normalizedBlowup (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup W J) : IsPoint R :=
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isPoint_of_mem hL (hL.normalizedBlowupChartDescription.var h hJ).1 hR

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isIntegral_of_le (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.normalization_le (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : Desingularization.LogRegularModels.normalization A ≤ R := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isIntegral_of_le hL h hz)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.normalization_mono (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A B : Subalgebra k K} (h : A ≤ B) : Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B := by
  unfold Desingularization.LogRegularModels.normalization
  exact Algebra.adjoin_mono fun z hz => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isIntegral_of_le hL h hz

variable {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.idealNorm_eq_max_of_spanIn_eq (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.HasCenter R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = Desingularization.LogRegularModels.spanIn R T) :
    0 < Desingularization.LogRegularModels.idealNorm F.X J w ∧ (∃ g ∈ T, Desingularization.LogRegularModels.idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ Desingularization.LogRegularModels.idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isOpenSubspace_self hL F.var) hJ.1 hJ.2.2 hw, hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.pullback_eq_spanIn_singleton_of_dominates (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = Desingularization.LogRegularModels.spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₁) :
    Desingularization.LogRegularModels.pullback F.X F.π S = Desingularization.LogRegularModels.spanIn S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_subset_spanIn le_rfl (spanIn_subset_spanIn hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_subset_spanIn le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

end
end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.exists_generators_of_dominates_isModelCenter (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (hpp : GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F) {t W : Desingularization.LogRegularModels.IdealSheaf k K} (hW : F.IsAdmissibleIdeal F.X W)
    {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {x y : Subalgebra k K} (hx : IsCenterOnNormalizedBlowup F W w x) (hy : IsCenterOnNormalizedBlowup F t w y)
    (hxy : Desingularization.LogRegularModels.Dominates x y) :
    ∃ (R₁ : Subalgebra k K) (p s : K) (T : Set K), R₁ ∈ F.X ∧ Desingularization.LogRegularModels.Dominates y R₁ ∧ F.π R₁ = Desingularization.LogRegularModels.spanIn R₁ {p} ∧
      p ∈ R₁ ∧ Desingularization.LogRegularModels.IsUnitIn w.R p ∧ T.Finite ∧ T ⊆ R₁ ∧ s ∈ T ∧ W R₁ = Desingularization.LogRegularModels.spanIn R₁ T ∧ T ⊆ Desingularization.LogRegularModels.spanIn x {s} ∧
      x ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart y T s) ∧ Desingularization.LogRegularModels.idealNorm F.X W w = w.v s ∧ Desingularization.LogRegularModels.IsUnitIn w.R s := by
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hy.1
  have hdx : Desingularization.LogRegularModels.Dominates x R₁ := dominates_trans hxy hd
  have hcy : w.HasCenter R₁ := hasCenter_of_dominates hy.2 hd
  obtain ⟨p, hp⟩ := hpp R₁ hR₁
  have hpR : p ∈ R₁ :=
    (hL.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isOpenSubspace_self hL F.var) F.idl hR₁).1 (by rw [hp]; exact subset_spanIn _ _ rfl)
  have hpU : Desingularization.LogRegularModels.IsUnitIn w.R p := by
    obtain ⟨hpos, ⟨g, hg, hgv⟩, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.idealNorm_eq_max_of_spanIn_eq hL (hL.model.self F).2 hw hR₁ hcy (Set.finite_singleton p)
      (Set.singleton_nonempty p) (by simpa using hpR) hp
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact isUnitIn_of_toFun_pos (hcy.1 hpR) (hgv ▸ hpos)
  obtain ⟨hWsub, -, T, hT, -, hWEqSpanIn⟩ := hL.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isOpenSubspace_self hL F.var) hW.1 hR₁
  have hTR : T ⊆ R₁ := fun z hz => hWsub (by rw [hWEqSpanIn]; exact subset_spanIn _ _ hz)
  obtain ⟨s, hsT, hs0, hxs⟩ := (hL.normalizedBlowupChartDescription.at_pt F.var hW.1 hR₁ hWEqSpanIn).1 ⟨hx.1, hdx.1⟩
  have hbx : normalizedBlowupChart R₁ T s ≤ x := (hL.base.spec_iff.1 hxs).2.1
  have hTs : T ⊆ Desingularization.LogRegularModels.spanIn x {s} := by
    intro z hz
    rw [mem_spanIn_singleton]
    exact ⟨z / s, hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))),
      (div_mul_cancel₀ z hs0).symm⟩
  have hxPt : IsPoint x := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isPoint_of_mem_normalizedBlowup hL F.var hW.1 hx.1
  have hxy' : x ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart y T s) := by
    refine hL.base.mid hxs (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.normalization_mono hL (Algebra.adjoin_mono
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 hd.1)))) ?_
    refine _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.normalization_le hL (hL.base.pt hxPt).2.1 ?_
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hxy.1 hz
    · exact hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hcx := hx.2
  have hsx : s ∈ w.R := hcy.1 (hTR hsT)
  obtain ⟨hpos, ⟨g, hg, hgv⟩, hle⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.idealNorm_eq_max_of_spanIn_eq hL hW hw hR₁ hcy hT ⟨s, hsT⟩ hTR hWEqSpanIn
  have hsle : w.v s ≤ Desingularization.LogRegularModels.idealNorm F.X W w := hle s (by rw [hWEqSpanIn]; exact subset_spanIn _ _ hsT)
  have hgle : w.v g ≤ w.v s := by
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hTs hg)
    rw [w.mul a (hcx.1 ha) s hsx]
    have := toFun_le_one_of_hasCenter hcx ha
    have := w.nonneg s
    have := w.nonneg a
    nlinarith
  have hnorm : Desingularization.LogRegularModels.idealNorm F.X W w = w.v s := le_antisymm (by rw [hgv]; exact hgle) hsle
  exact ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, hT, hTR, hsT, hWEqSpanIn, hTs, hxy', hnorm,
    isUnitIn_of_toFun_pos hsx (hnorm ▸ hpos)⟩

end Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling

import Desingularization.SemistableReduction.CubeCharts.StableModelCenterOfAdjoin
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

variable (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k)
include C

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.isStable_principalIdeal_prod (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.unitIdeal := by
      funext R
      simp [principalIdeal, spanIn_singleton_one]
    rw [this]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_isStable_isModelCenter_mem_spec_adjoin_div (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hCC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hNormalizeLocalRingTrans : NormalizeLocalRingTrans k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {R₀ y₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space) (hwR₀ : w.HasCenter R₀)
    (bI : Desingularization.LogRegularModels.IdealSheaf k A.K) (g : A.K) (hb : A.IsStable bI)
    (hbg : ∀ S, IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R₀ → y₀ ≤ S → Desingularization.LogRegularModels.pullback A.space bI S = Desingularization.LogRegularModels.spanIn S {g})
    {β : Type} (aI : β → Desingularization.LogRegularModels.IdealSheaf k A.K) (f : β → A.K) (ha : ∀ b, A.IsStable (aI b))
    (haf : ∀ b S, IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R₀ → Desingularization.LogRegularModels.pullback A.space (aI b) S = Desingularization.LogRegularModels.spanIn S {f b})
    (hv : ∀ b, w.v (f b) ≤ w.v g) :
    ∀ (L : List β) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (y : Subalgebra k A.K) (S₀ : Set A.K), A.IsStable s → IsCenterOnNormalizedBlowup A.F s w y → y₀ ≤ y →
      y ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k S₀)) →
      ∃ (s' : Desingularization.LogRegularModels.IdealSheaf k A.K) (R' : Subalgebra k A.K), A.IsStable s' ∧ IsCenterOnNormalizedBlowup A.F s' w R' ∧ y₀ ≤ R' ∧
        R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (S₀ ∪ {x | ∃ b ∈ L, x = f b / g}))) := by
  intro L
  induction L with
  | nil =>
    intro s y S₀ hs hcn hle hy
    refine ⟨s, y, hs, hcn, hle, ?_⟩
    simpa using hy
  | cons b L ih =>
    intro s y S₀ hs hcn hle hy
    have hs1 : A.IsStable (mulIdeal s (addIdeal (aI b) bI)) :=
      ((C.see.st A).2.2 _ _ hs ((C.see.st A).2.2 _ _ (ha b) hb).2.1).1
    obtain ⟨y1, hcn1, -⟩ := C.cn.ex hs1.1 hw
    have hyloc : IsLocalSubalgebra y := hL.valuation_point.cen_loc hcn.2
    obtain ⟨R₀', hR₀', hd', hc'⟩ := exists_dominates_hasCenter_of_mem_normalizedBlowup hcn.1 hcn.2
    have hR := hL.valuation_point.cen_uniq A.F.var hR₀' hR₀ hc' hwR₀
    subst hR
    have h2 := hCC.2 A s (aI b) bI w y y1 (f b) g hs.1 (ha b).1 hb.1 hw hcn hcn1
      (haf b y hyloc hd') (hbg y hyloc hd' hle) (hv b)
    have h3 := hNormalizeLocalRingTrans S₀ {f b / g} y y1 hy h2
    have hle1 : y ≤ y1 := fun x hx => subset_of_mem_spec_normalization_adjoin hL.base h2 (Or.inl hx)
    obtain ⟨s', R', hs', hcn', hle', hR'⟩ := ih _ y1 _ hs1 hcn1 (hle.trans hle1) h3
    refine ⟨s', R', hs', hcn', hle', ?_⟩
    have e : S₀ ∪ {f b / g} ∪ {x | ∃ b ∈ L, x = f b / g} = S₀ ∪ {x | ∃ b' ∈ b :: L, x = f b' / g} := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨b', hb', rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, Or.inl rfl, h⟩
        · exact Or.inr ⟨b', Or.inr hb', rfl⟩
      · rintro (h | ⟨b', (rfl | hb'), rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨b', hb', rfl⟩
    rw [← e]
    exact hR'
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel

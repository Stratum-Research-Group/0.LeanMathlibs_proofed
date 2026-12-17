import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.SpanInPowers
import Desingularization.SemistableReduction.CubeCharts.LocalRingNormalizationProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem exists_dominates_hasCenter_of_mem_normalizedBlowup {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup W J) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hw : w.HasCenter S) : ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates S R₀ ∧ w.HasCenter R₀ := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd, hasCenter_of_dominates hw hd⟩

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun a ha =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  ((hB.spec_iff.1 h).2).1

theorem subset_of_mem_spec_normalization_adjoin (hB : SubalgebraSpectrumProperties k) {S : Set K} {R : Subalgebra k K}
    (h : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k S))) : S ⊆ R := fun x hx =>
  le_of_mem_spec hB h (le_normalization _ (Algebra.subset_adjoin hx))

theorem pullback_eq_spanIn_pullback_of_le (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (J : Desingularization.LogRegularModels.IdealSheaf k K) {R₀ S S' : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hS' : IsLocalSubalgebra S') (hd : Desingularization.LogRegularModels.Dominates S R₀) (hd' : Desingularization.LogRegularModels.Dominates S' R₀) (hle : S ≤ S') :
    Desingularization.LogRegularModels.pullback W J S' = Desingularization.LogRegularModels.spanIn S' (Desingularization.LogRegularModels.pullback W J S) := by
  rw [hI.pull_at hW hR₀ hS' hd', hI.pull_at hW hR₀ hS hd, spanIn_spanIn_of_le hle]

theorem pullback_principalIdeal (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (f : K) {R₀ S : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₀) : Desingularization.LogRegularModels.pullback W (principalIdeal f) S = Desingularization.LogRegularModels.spanIn S {f} := by
  rw [hI.pull_at hW hR₀ hS hd]
  exact spanIn_spanIn_of_le hd.1 {f}

theorem mulIdeal_principalIdeal (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact spanIn_mul_spanIn_singleton R f g

theorem spanIn_singleton_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  simp

variable (C : NormCalculus k)
include C

theorem isStable_principalIdeal_prod (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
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

theorem exists_isStable_isModelCenter_mem_spec_adjoin_div (hL : LocalAlgebraInputs k) (hCC : CentersOnCubesAndBlowups k) (hNormalizeLocalRingTrans : NormalizeLocalRingTrans k) (A : LocalizedFrame k) {w : A.Point}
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

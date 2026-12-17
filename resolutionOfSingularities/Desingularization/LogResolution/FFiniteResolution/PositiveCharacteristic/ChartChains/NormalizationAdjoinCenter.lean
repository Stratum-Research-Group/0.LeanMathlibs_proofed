import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CenterComap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.NormalizationAdjoinConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_dominated_hasCenter_of_mem_normalizedBlowup {W : BirationalSpace k K} {J : IdealSheaf k K} {S : Subalgebra k K} (hS : S ∈ normalizedBlowup W J) {w : SeminormPoint k K}
    (hw : w.HasCenterOn S) : ∃ R₀ ∈ W, Dominates S R₀ ∧ w.HasCenterOn R₀ := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd, hasCenter_of_dominates hw hd⟩

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun a ha =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff.1 h).2).1

theorem subset_of_mem_spec_normalization_adjoin (hB : SubalgebraSpecProperties k) {S : Set K} {R : Subalgebra k K}
    (h : R ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S))) : S ⊆ R := fun x hx =>
  le_of_mem_spec hB h (le_normalization _ (Algebra.subset_adjoin hx))

theorem pullback_eq_spanIn_pullback_of_le (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (J : IdealSheaf k K) {R₀ S S' : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hS' : IsLocalSubalgebra S') (hd : Dominates S R₀) (hd' : Dominates S' R₀) (hle : S ≤ S') :
    pullback W J S' = spanIn S' (pullback W J S) := by
  rw [hI.pull_at hW hR₀ hS' hd', hI.pull_at hW hR₀ hS hd, spanIn_spanIn_of_le hle]

theorem pullback_principalIdeal (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (f : K) {R₀ S : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) : pullback W (principalIdeal f) S = spanIn S {f} := by
  rw [hI.pull_at hW hR₀ hS hd]
  exact spanIn_spanIn_of_le hd.1 {f}

theorem mulIdeal_principalIdeal (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact spanIn_mul_spanIn_singleton R f g

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  simp

variable (C : OrderCalculus k)
include C

theorem isStable_principalIdeal_prod (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.oneIdeal := by
      funext R
      simp [principalIdeal, spanIn_singleton_one]
    rw [this]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem exists_isCenterOnModel_mem_spec_normalization_adjoin_div (hL : CommutativeAlgebraHypotheses k) (hCC : CentersOnCubesAndBlowups k) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinTrans k) (A : LocalizedFrame k) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {R₀ y₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space) (hwR₀ : w.HasCenterOn R₀)
    (bI : IdealSheaf k A.K) (g : A.K) (hb : A.IsStable bI)
    (hbg : ∀ S, IsLocalSubalgebra S → Dominates S R₀ → y₀ ≤ S → pullback A.space bI S = spanIn S {g})
    {β : Type} (aI : β → IdealSheaf k A.K) (f : β → A.K) (ha : ∀ b, A.IsStable (aI b))
    (haf : ∀ b S, IsLocalSubalgebra S → Dominates S R₀ → pullback A.space (aI b) S = spanIn S {f b})
    (hv : ∀ b, w.v (f b) ≤ w.v g) :
    ∀ (L : List β) (s : IdealSheaf k A.K) (y : Subalgebra k A.K) (S₀ : Set A.K), A.IsStable s → IsCenterOnBlowup A.F s w y → y₀ ≤ y →
      y ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S₀)) →
      ∃ (s' : IdealSheaf k A.K) (R' : Subalgebra k A.K), A.IsStable s' ∧ IsCenterOnBlowup A.F s' w R' ∧ y₀ ≤ R' ∧
        R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (S₀ ∪ {x | ∃ b ∈ L, x = f b / g}))) := by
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
    obtain ⟨R₀', hR₀', hd', hc'⟩ := exists_dominated_hasCenter_of_mem_normalizedBlowup hcn.1 hcn.2
    have hR := hL.valuation_point.cen_uniq A.F.var hR₀' hR₀ hc' hwR₀
    subst hR
    have h2 := hCC.2 A s (aI b) bI w y y1 (f b) g hs.1 (ha b).1 hb.1 hw hcn hcn1
      (haf b y hyloc hd') (hbg y hyloc hd' hle) (hv b)
    have h3 := hLocalNormAdjoin S₀ {f b / g} y y1 hy h2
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
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

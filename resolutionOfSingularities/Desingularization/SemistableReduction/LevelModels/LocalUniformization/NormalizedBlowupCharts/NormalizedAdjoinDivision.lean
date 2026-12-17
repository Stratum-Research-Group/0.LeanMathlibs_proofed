import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CenterComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationAdjoinUnionHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem exists_mem_dominates_hasCenter_of_mem {W : ModelSpace vk K} {J : IdealSheaf vk K} {S : Subalgebra vk.integer K} (hS : S ∈ normalizedBlowup W J) {w : SeminormPoint vk K}
    (hw : w.HasCenter S) : ∃ R₀ ∈ W, Dominates S R₀ ∧ w.HasCenter R₀ := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd, hasCenter_of_dominates hw hd⟩

theorem le_normalize (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun a ha =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff.1 h).2).1

theorem subset_of_mem_spec_normalize (hB : SpecLocalizationProperties vk) {S : Set K} {R : Subalgebra vk.integer K}
    (h : R ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer S))) : S ⊆ R := fun x hx =>
  le_of_mem_spec hB h (le_normalize _ (Algebra.subset_adjoin hx))

theorem pull_eq_span_pull_of_le (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) (J : IdealSheaf vk K) {R₀ S S' : Subalgebra vk.integer K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hS' : IsLocalSubalgebra S') (hd : Dominates S R₀) (hd' : Dominates S' R₀) (hle : S ≤ S') :
    pullback W J S' = span S' (pullback W J S) := by
  rw [hI.pull_at hW hR₀ hS' hd', hI.pull_at hW hR₀ hS hd, span_span_of_le hle]

theorem pull_principalIdeal (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) (f : K) {R₀ S : Subalgebra vk.integer K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) : pullback W (principalIdeal f) S = span S {f} := by
  rw [hI.pull_at hW hR₀ hS hd]
  exact span_span_of_le hd.1 {f}

theorem principalIdeal_mul (f g : K) : idealMul (principalIdeal (vk := vk) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact span_mul_span_singleton R f g

theorem span_singleton_one (R : Subalgebra vk.integer K) : span R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_span_singleton_iff]
  simp

variable (C : LogTaylorCalculus vk)
include C

theorem principalIdeal_prod_of_forall (A : LocalizedFrame vk) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStableIdeal (principalIdeal (w a))) :
    A.IsStableIdeal (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.unitIdeal := by
      funext R
      simp [principalIdeal, span_singleton_one]
    rw [this]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← principalIdeal_mul]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem exists_mem_spec_normalize_adjoin_div (hL : AlgebraicLemmas vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinUnion vk) (A : LocalizedFrame vk) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) {R₀ y₀ : Subalgebra vk.integer A.K} (hR₀ : R₀ ∈ A.variety) (hwR₀ : w.HasCenter R₀)
    (bI : IdealSheaf vk A.K) (g : A.K) (hb : A.IsStableIdeal bI)
    (hbg : ∀ S, IsLocalSubalgebra S → Dominates S R₀ → y₀ ≤ S → pullback A.variety bI S = span S {g})
    {β : Type} (aI : β → IdealSheaf vk A.K) (f : β → A.K) (ha : ∀ b, A.IsStableIdeal (aI b))
    (haf : ∀ b S, IsLocalSubalgebra S → Dominates S R₀ → pullback A.variety (aI b) S = span S {f b})
    (hv : ∀ b, w.v (f b) ≤ w.v g) :
    ∀ (L : List β) (s : IdealSheaf vk A.K) (y : Subalgebra vk.integer A.K) (S₀ : Set A.K), A.IsStableIdeal s → IsCenterOnModel A.F s w y → y₀ ≤ y →
      y ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer S₀)) →
      ∃ (s' : IdealSheaf vk A.K) (R' : Subalgebra vk.integer A.K), A.IsStableIdeal s' ∧ IsCenterOnModel A.F s' w R' ∧ y₀ ≤ R' ∧
        R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (S₀ ∪ {x | ∃ b ∈ L, x = f b / g}))) := by
  intro L
  induction L with
  | nil =>
    intro s y S₀ hs hcn hle hy
    refine ⟨s, y, hs, hcn, hle, ?_⟩
    simpa using hy
  | cons b L ih =>
    intro s y S₀ hs hcn hle hy
    have hs1 : A.IsStableIdeal (idealMul s (idealAdd (aI b) bI)) :=
      ((C.see.st A).2.2 _ _ hs ((C.see.st A).2.2 _ _ (ha b) hb).2.1).1
    obtain ⟨y1, hcn1, -⟩ := C.cn.ex hs1.1 hw
    have hyloc : IsLocalSubalgebra y := hL.valuation_point.cen_loc hcn.2
    obtain ⟨R₀', hR₀', hd', hc'⟩ := exists_mem_dominates_hasCenter_of_mem hcn.1 hcn.2
    have hR := hL.valuation_point.cen_uniq A.F.var hR₀' hR₀ hc' hwR₀
    subst hR
    have h2 := hCC.2 A s (aI b) bI w y y1 (f b) g hs.1 (ha b).1 hb.1 hw hcn hcn1
      (haf b y hyloc hd') (hbg y hyloc hd' hle) (hv b)
    have h3 := hLocalNormAdjoin S₀ {f b / g} y y1 hy h2
    have hle1 : y ≤ y1 := fun x hx => subset_of_mem_spec_normalize hL.base h2 (Or.inl hx)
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
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube

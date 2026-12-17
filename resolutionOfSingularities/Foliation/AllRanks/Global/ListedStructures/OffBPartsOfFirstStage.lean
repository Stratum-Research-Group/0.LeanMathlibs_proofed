import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.FoliationFreePatching.SeeingPresentations
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.ChartsAndPositiveParts
import Foliation.Curves.GlobalStep.MirrorStageData

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem mem_posPart_offB_of_sees {W W' V : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    (hVW' : V ⊆ W') {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) {R : Subalgebra k K}
    (hR : R ∈ V) (h1 : (1 : K) ∈ pullback W β R) : R ∈ effectiveLocus W p V := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R (hVW' hR)
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW' (hVW' hR)
  obtain ⟨e₁, he1⟩ := (hs.2 R hR).1
  obtain ⟨e₂, he2⟩ := (hs.2 R hR).2
  have u1 := Seeing.pull_generator_isUnitIn_of_one_mem_pull hW hβ hs.1.1.1 hs.1.1.2 hR₀ hRl hd h1 he1
  have u2 := Seeing.pull_generator_isUnitIn_of_one_mem_pull hW hβ hs.1.2.1.1 hs.1.2.1.2 hR₀ hRl hd h1 he2
  refine ⟨hR, e₁ / e₂, ⟨e₁, e₂, u1.2.1, u2.2.1, he1, he2, rfl⟩, ?_⟩
  rw [div_eq_mul_inv]
  exact R.mul_mem u1.1 u2.2.2

end res

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def CutLociAreOpen : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (G : FirstGluingStage ff), IsOpenSubspace G.overBOrCommon₀ G.chiNonneg₀ ∧ IsOpenSubspace G.overBOrCommon₁ G.chiNonneg₁

theorem offBBookkeeping_of_frameReducedIdealIsIdeal_cutLociAreOpen (hβI : FrameReducedIdealIsIdeal.{u}) (hop : CutLociAreOpen K F X π) : OffBBookkeeping K F X π := by
  intro hS ff G
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨hJ₀, hs₀, -⟩ := G.listedStructure₀
  obtain ⟨hJ₁, hs₁, -⟩ := G.listedStructure₁
  obtain ⟨hW₀v, hW₀m⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW (⟨G.ideal₀, hJ₀, rfl⟩ : IsFrameBlowupModel ff.model ff.β (normalizedBlowup ff.model G.ideal₀))
  obtain ⟨hW₁v, hW₁m⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW (⟨G.ideal₁, hJ₁, rfl⟩ : IsFrameBlowupModel ff.model ff.β (normalizedBlowup ff.model G.ideal₁))
  have hV₀o : IsOpenSubspace G.V₀ (normalizedBlowup ff.model G.ideal₀) := (hs₀.2.2.1.1 hs₀.1).2.1
  have hV₁o : IsOpenSubspace G.V₁ (normalizedBlowup ff.model G.ideal₁) := (hs₁.2.2.1.1 hs₁.1).2.1
  obtain ⟨ho₀, ho₁⟩ := hop hS ff G

  have t7₀ := (strongSeeingSplits k K ff.model ff.β hW hβ _ G.V₀ ⟨_, hJ₀, rfl⟩ hV₀o G.pχ G.pχm G.seeχ₀).2.2
  have t7₁ := (strongSeeingSplits k K ff.model ff.β hW hβ _ G.V₁ ⟨_, hJ₁, rfl⟩ hV₁o G.pχ G.pχm G.seeχ₁).2.2
  rw [G.χ_fn] at t7₀ t7₁
  have tχ₀ : tube ff.model ff.β G.chiNonneg₀ = {w | 0 ≤ G.χ w} := by
    show tube ff.model ff.β (effectiveLocus ff.model G.pχ G.V₀) = _
    rw [t7₀]
    exact Set.inter_eq_right.2 (fun w hw => interior_subset (G.χ_sub hw).1)
  have tχ₁ : tube ff.model ff.β G.chiNonneg₁ = {w | 0 ≤ G.χ w} := by
    show tube ff.model ff.β (effectiveLocus ff.model G.pχ G.V₁) = _
    rw [t7₁]
    exact Set.inter_eq_right.2 (fun w hw => interior_subset (G.χ_sub hw).2)

  have tc : ∀ {J : IdealSheaf k K} {Vc Vχ : Model k K}, IsFrameSupportedIdeal ff.model ff.β J → Vχ ⊆ normalizedBlowup ff.model J →
      Vc ⊆ Vχ → (∀ R ∈ Vχ, ff.IsOverResidualLocus R → R ∈ Vc) → tube ff.model ff.β Vχ = {w | 0 ≤ G.χ w} →
      tube ff.model ff.β Vc = {w | 0 ≤ G.χ w} := by
    intro J Vc Vχ hJ hχW hsub hB ht
    rw [← ht]
    apply Set.Subset.antisymm
    · rintro w ⟨R, hR, hc⟩; exact ⟨R, hsub hR, hc⟩
    · rintro w ⟨R, hR, hc⟩
      exact ⟨R, hB R hR (liesOverB_of_centre_on_bModel hW hβ hJ (hχW hR) w hc), hc⟩
  have hχ₀W : G.chiNonneg₀ ⊆ normalizedBlowup ff.model G.ideal₀ := fun R hR => hV₀o.1 hR.1
  have hχ₁W : G.chiNonneg₁ ⊆ normalizedBlowup ff.model G.ideal₁ := fun R hR => hV₁o.1 hR.1
  refine ⟨ho₀, ho₁, ?_, ?_, tχ₀, tχ₁,
    tc hJ₀ hχ₀W (fun R hR => hR.1) (fun R hR hB => ⟨hR, Or.inl hB⟩) tχ₀,
    tc hJ₁ hχ₁W (fun R hR => hR.1) (fun R hR hB => ⟨hR, Or.inl hB⟩) tχ₁⟩
  · ext R
    constructor
    · rintro ⟨⟨hχ, hB | h1⟩, hnB⟩
      · exact absurd hB hnB
      · exact ⟨hχ.1, h1, hnB⟩
    · rintro ⟨h0, h1, hnB⟩
      exact ⟨⟨mem_posPart_offB_of_sees hW hW₀v hW₀m.1 hV₀o.1 hβ G.seeχ₀.1 h0 (not_not.1 hnB), Or.inr h1⟩, hnB⟩
  · ext R
    constructor
    · rintro ⟨⟨hχ, hB | h0⟩, hnB⟩
      · exact absurd hB hnB
      · exact ⟨h0, hχ.1, hnB⟩
    · rintro ⟨h0, h1, hnB⟩
      exact ⟨⟨mem_posPart_offB_of_sees hW hW₁v hW₁m.1 hV₁o.1 hβ G.seeχ₁.1 h1 (not_not.1 hnB), Or.inr h0⟩, hnB⟩

end Foliation.AllRanks.Global.ListedStructures

import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.AllRanks.Global.FoliationFreePatching.SeeingPresentations
import Foliation.Curves.GlobalStep.GluedNeighbourhoodOfCompact
import Foliation.Curves.GlobalStep.ChartsAndPositiveParts
import Foliation.Curves.GlobalStep.BlowupSeesMinimum
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Compat.Algebra.SubalgebraSpectrum
import Foliation.Compat.Algebra.DominationAndPullback

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Gen
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨le_trans h2.1 h1.1, h2.2.trans h1.2⟩

theorem exists_dominates_of_mem_nbl {V : Model k K} {c : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup V c) :
    ∃ R₀ ∈ V, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, hR₀, hd⟩

theorem effectiveList_isEffectiveOn_subset {W : Model k K} {β : IdealSheaf k K} {V V' : Model k K} {La : EffectiveDivisorList k K}
    (h : La.IsEffectiveOn W β V) (hs : V' ⊆ V) : La.IsEffectiveOn W β V' := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  exact ⟨fun A hA hsA => h1 A hA (hsA.trans hs), fun R hR => h2 R (hs hR), fun R hR => h3 R (hs hR), h4⟩

theorem seesPresentationStrongly_of_dominates [Desingularization.PerfectBaseField k] {W : Model k K} (hW : IsNormalVariety W) {β J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {V S' : Model k K} (hV : V ⊆ normalizedBlowup W J) (hloc : ∀ R ∈ S', IsLocalSubalgebra R)
    (hdom : ∀ R ∈ S', ∃ R₀ ∈ V, Dominates R R₀) {p p' : IdealQuotientPresentation k K} (hs : SeesPresentationStrongly W β V p p') :
    SeesPresentationStrongly W β S' p p' :=
  seesPresentationStrongly_of_forall_dominates hW ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ).1 ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ).2.1.1 hV hs
    (fun R hR => ⟨hloc R hR, hdom R hR⟩)

def valuationLocalRing (w : SeminormPoint k K) : Subalgebra k K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨w.R.mul_mem ha.1 hb.1, by
    rw [w.mul a ha.1 b hb.1]; nlinarith [w.nonneg a, w.nonneg b, ha.2, hb.2]⟩
  one_mem' := ⟨w.R.one_mem, w.one.le⟩
  add_mem' := fun {a b} ha hb => ⟨w.R.add_mem ha.1 hb.1, (w.add a ha.1 b hb.1).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨w.R.zero_mem, by simpa using w.triv 0⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem v_mul_v_inv_of_isUnitIn {w : SeminormPoint k K} {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x hx.1 x⁻¹ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

theorem isLocalSubalgebra_valuationLocalRing (w : SeminormPoint k K) : IsLocalSubalgebra (valuationLocalRing w) := by
  intro x hx
  have hx1 : x ∈ w.R := hx.1
  have h1x : (1 - x) ∈ valuationLocalRing w := (valuationLocalRing w).sub_mem (valuationLocalRing w).one_mem hx
  have key : ∀ y ∈ valuationLocalRing w, w.v y = 1 → IsUnitIn (valuationLocalRing w) y := by
    intro y hy hv
    have hU : IsUnitIn w.R y := by
      by_contra hn
      have := (w.supp y hy.1).2 hn
      rw [hv] at this; exact one_ne_zero this
    have hinv := v_mul_v_inv_of_isUnitIn hU
    rw [hv, one_mul] at hinv
    exact ⟨hy, hU.2.1, hU.2.2, hinv.le⟩
  by_cases hv : w.v x = 1
  · exact Or.inl (key x hx hv)
  · right
    have hlt : w.v x < 1 := lt_of_le_of_ne hx.2 hv
    have hsum := w.add x hx1 (1 - x) h1x.1
    rw [add_sub_cancel, w.one] at hsum
    have : w.v (1 - x) = 1 := by
      rcases le_max_iff.1 hsum with h | h
      · exact absurd h (not_le.2 hlt)
      · exact le_antisymm h1x.2 h
    exact key _ h1x this

theorem dominates_valuationLocalRing_of_centre {w : SeminormPoint k K} {R : Subalgebra k K} (h : w.HasCenter R) : Dominates (valuationLocalRing w) R := by
  refine ⟨fun f hf => ⟨h.1 hf, (h.2 f hf).1⟩, fun f ⟨hf, hnu⟩ => ⟨⟨h.1 hf, (h.2 f hf).1⟩, fun hu => ?_⟩⟩
  have hlt : w.v f < 1 := (h.2 f hf).2.2 hnu
  have hinv : w.v f * w.v f⁻¹ = 1 := by
    rw [← w.mul f (h.1 hf) f⁻¹ hu.2.2.1, mul_inv_cancel₀ hu.2.1, w.one]
  nlinarith [w.nonneg f, w.nonneg f⁻¹, hu.2.2.2]

theorem centre_unique_of_isNormalVariety [Desingularization.PerfectBaseField k] {W : Model k K} (hW : IsNormalVariety W) {w : SeminormPoint k K} {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ W)
    (h2 : R₂ ∈ W) (c1 : w.HasCenter R₁) (c2 : w.HasCenter R₂) : R₁ = R₂ :=
  LogOrder.eq_of_dominates_of_mem_variety (subalgebraSpectrumProperties k) hW (isLocalSubalgebra_valuationLocalRing w) h1 h2 (dominates_valuationLocalRing_of_centre c1) (dominates_valuationLocalRing_of_centre c2)

def toEffList (La : DivisorList k K) : EffectiveDivisorList k K := ⟨La.length, La.divisor, La.order⟩

end Gen

section Frame
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Impl
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem divListOfEffList_toEffList (La : DivisorList k K) : divListOfEffList K (toEffList La) = La := rfl

theorem isLocalSubalgebra_of_isListedPiece [Desingularization.PerfectBaseField k] {ff : FrameData K F X π} (hB : ff.residualLocus.Nonempty) {V : Model k K} {La : DivisorList k K}
    (h : IsListedPiece ff V La) : ∀ R ∈ V, IsLocalSubalgebra R := by
  intro R hR
  obtain ⟨W', hW'⟩ := h.1.1
  obtain ⟨A, -, hRA, -⟩ := ((hW'.1 hB).2.1).2 R hR
  exact GluingBlowupData.isLocalSubalgebra_of_mem_spec hRA

theorem exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece {ff : FrameData K F X π} (hB : ff.residualLocus.Nonempty) {V : Model k K} {La : DivisorList k K}
    (h : IsListedPiece ff V La) : ∃ J : IdealSheaf k K, IsFrameSupportedIdeal ff.model ff.β J ∧ IsOpenSubspace V (normalizedBlowup ff.model J) := by
  obtain ⟨W', hW'⟩ := h.1.1
  obtain ⟨⟨J, hJ, rfl⟩, hop, -⟩ := hW'.1 hB
  exact ⟨J, hJ, hop⟩

end Impl

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ListedEffectiveListIsOn : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K),
    IsListedPiece ff V La → DivisorList.IsEffective V La → (toEffList La).IsEffectiveOn ff.model ff.β V

end Frame

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listedStructuresGlue_of_stages [CharZero k] (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π)
    (hβ : FrameReducedIdealIsIdeal.{u}) (hLO : ListedEffectiveListIsOn K F X π)
    (hGl : ListedPiecesGlueRelative K F X π) (hGc : AdmissibleGluingExponentsExist.{u})
    (hD5 : FirstStageExists K F X π) (hL9 : OffBBookkeeping K F X π) (hD6 : SecondStageExists K F X π RC) (hL11 : SecondStagePiecesListed K F X π RC)
    (hCh : BlowupChoiceExists K F X π RC) (hRes : ListResolutionExists K F X π RC RL) (hA3 : FinalStageExists K F X π RC RL)
    (hL13 : FinalStagePiecesListed K F X π RC RL) (hL14 : StagesCoincideOnSlabs K F X π RC RL) : ListedStructuresGlue K F X π := by
  intro hS ff Kc₀ Kc₁ W₀ V₀ W₁ V₁ La₀ La₁ hc₀ hc₁ s₀ s₁
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβI : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  have hB : ff.residualLocus.Nonempty := s₀.1
  obtain ⟨J₀, hJ₀, rfl⟩ := s₀.2.1
  obtain ⟨J₁, hJ₁, rfl⟩ := s₁.2.1
  obtain ⟨G, hGK₀, hGK₁, -, -⟩ := hD5 hS ff Kc₀ Kc₁ J₀ J₁ V₀ V₁ La₀ La₁ hc₀ hc₁ hJ₀ s₀ hJ₁ s₁
  obtain ⟨-, -, G₂, hG₂⟩ := hD6 hS ff G
  obtain ⟨S, hS'⟩ := hCh hS ff G₂
  obtain ⟨GR, hGR⟩ := hRes hS ff S
  obtain ⟨G₄, hG₄⟩ := hA3 hS ff GR
  have hA : G₄.first = G := by rw [← hG₂, ← hS', ← hGR, ← hG₄]; rfl
  subst hA
  rw [← hGK₀, ← hGK₁]

  have L11 := hL11 hS ff G₄.second
  have L13 := hL13 hS ff G₄
  have L14 := hL14 hS ff G₄
  have L9 := hL9 hS ff G₄.first

  have q2 : (2 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q5 : (5 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q6 : (6 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q7 : (7 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q8 : (8 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q26 : (26/5 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q29 : (29/5 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q36 : (36/5 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q39 : (39/5 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]

  have hV₀W : G₄.first.V₀ ⊆ normalizedBlowup ff.model G₄.first.ideal₀ := ((G₄.first.listedStructure₀.2.1.2.2.1).1 hB).2.1.1
  have hV₁W : G₄.first.V₁ ⊆ normalizedBlowup ff.model G₄.first.ideal₁ := ((G₄.first.listedStructure₁.2.1.2.2.1).1 hB).2.1.1
  obtain ⟨c₀, -, -, hSig0⟩ := L11.1.2.2.1
  have dA1 : ∀ R ∈ G₄.lowerPiece, ∃ R₀ ∈ G₄.first.V₀, Dominates R R₀ := by
    intro R hR
    have hR' : R ∈ normalizedBlowup G₄.second.first.enlargedV₀ c₀ := hSig0 ▸ hR
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_nbl hR'
    refine ⟨R₀, ?_, hd⟩
    rcases hR₀ with h | h
    · exact h.1
    · exact h.1
  have dA3 : ∀ R ∈ G₄.middlePiece, ∃ R₀ ∈ G₄.first.V₀, Dominates R R₀ := by
    intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := exists_dominates_of_mem_nbl hR
    obtain ⟨R₂, hR₂, hd₂⟩ := dA1 R₁ hR₁.1.1.1
    exact ⟨R₂, hR₂, dominates_trans hd hd₂⟩
  have dA4 : ∀ R ∈ G₄.upperPiece, ∃ R₀ ∈ G₄.first.V₁, Dominates R R₀ := by
    intro R hR
    rcases hR with hR | hR
    · have hR' : R ∈ normalizedBlowup G₄.resolution.blowupChoice.tauBlowup G₄.resolution.blowupIdeal := G₄.resolution.blowupIdeal_spec.2.2.2 ▸ hR
      obtain ⟨R₁, hR₁, hd⟩ := exists_dominates_of_mem_nbl hR'
      obtain ⟨R₂, hR₂, hd₂⟩ := exists_dominates_of_mem_nbl hR₁
      exact ⟨R₂, hR₂.1.1, dominates_trans hd hd₂⟩
    · exact ⟨R, hR.1, dominates_refl R⟩
  have lA1 := isLocalSubalgebra_of_isListedPiece hB L11.1.1
  have lA3 := isLocalSubalgebra_of_isListedPiece hB L13.2.1
  have lA4 := isLocalSubalgebra_of_isListedPiece hB L13.1.1
  have sψ1 : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β G₄.lowerPiece (G₄.first.pψ q) (G₄.first.pψm q) := fun q hq =>
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₀.1.1 hV₀W lA1 dA1 (G₄.first.seeψ₀ q hq)
  have sψ3 : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β G₄.middlePiece (G₄.first.pψ q) (G₄.first.pψm q) := fun q hq =>
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₀.1.1 hV₀W lA3 dA3 (G₄.first.seeψ₀ q hq)
  have sψ4 : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β G₄.upperPiece (G₄.first.pψ q) (G₄.first.pψm q) := fun q hq =>
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₁.1.1 hV₁W lA4 dA4 (G₄.first.seeψ₁ q hq)
  have sχ1 : SeesPresentationStrongly ff.model ff.β G₄.lowerPiece G₄.first.pχ G₄.first.pχm :=
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₀.1.1 hV₀W lA1 dA1 G₄.first.seeχ₀
  have sχ3 : SeesPresentationStrongly ff.model ff.β G₄.middlePiece G₄.first.pχ G₄.first.pχm :=
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₀.1.1 hV₀W lA3 dA3 G₄.first.seeχ₀
  have sχ4 : SeesPresentationStrongly ff.model ff.β G₄.upperPiece G₄.first.pχ G₄.first.pχm :=
    seesPresentationStrongly_of_dominates hW G₄.first.listedStructure₁.1.1 hV₁W lA4 dA4 G₄.first.seeχ₁

  have fnq : ∀ (q : ℚ) (hq : q ∈ thresholdLevels) (a : ℝ), (q : ℝ) = a →
      (G₄.first.pψ q).toFun ff.model ff.β = fun w => G₄.first.ψ w - a := by
    intro q hq a ha
    rw [G₄.first.ψ_fn q hq, ha]

  obtain ⟨Ja, hJa, hA1o⟩ := exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece hB L11.1.1
  obtain ⟨Jb, hJb, hA3o⟩ := exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece hB L13.2.1
  obtain ⟨Jc, hJc, hA4o⟩ := exists_isFrameSupportedIdeal_isOpenIn_nbl_of_isListedPiece hB L13.1.1
  have eA1 := hLO hS ff _ _ L11.1.1 L11.1.2.1
  have eA3 := hLO hS ff _ _ L13.2.1 L13.2.2.1
  have eA4 := hLO hS ff _ _ L13.1.1 L13.1.2.1

  let GD1 : ListedPiecesGluingData ff.model ff.β := ⟨G₄.first.χ, G₄.first.ψ, 5, Ja, Jb, G₄.lowerPiece, G₄.middlePiece, toEffList G₄.lowerList, toEffList G₄.middleList,
    G₄.first.pχ, G₄.first.pχm, G₄.first.pψ 5, G₄.first.pψm 5, G₄.first.pψ 6, G₄.first.pψm 6, G₄.first.pψ (26/5), G₄.first.pψm (26/5),
    G₄.first.pψ (29/5), G₄.first.pψm (29/5)⟩
  have mid1 : GD1.window = slab G₄.first.χ G₄.first.ψ 5 6 := by
    ext w
    simp only [GD1, ListedPiecesGluingData.window, slab, Set.mem_setOf_eq]
    norm_num
  have hV1 : GD1.IsValid := by
    unfold ListedPiecesGluingData.IsValid
    refine ⟨hJa, hJb, hA1o, hA3o, eA1, eA3, ?_, G₄.first.χ_fn, fnq 5 q5 _ rfl, fnq 6 q6 _ (by norm_num),
      fnq (26/5) q26 _ (by norm_num), fnq (29/5) q29 _ (by norm_num), ?_, ?_⟩
    · intro pp hpp
      simp only [GD1, ListedPiecesGluingData.presentationPairs, List.mem_cons, List.not_mem_nil, or_false] at hpp
      rcases hpp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨G₄.first.χ_N, sχ1, sχ3⟩
      · exact ⟨G₄.first.ψ_N 5 q5, sψ1 5 q5, sψ3 5 q5⟩
      · exact ⟨G₄.first.ψ_N 6 q6, sψ1 6 q6, sψ3 6 q6⟩
      · exact ⟨G₄.first.ψ_N _ q26, sψ1 _ q26, sψ3 _ q26⟩
      · exact ⟨G₄.first.ψ_N _ q29, sψ1 _ q29, sψ3 _ q29⟩
    · rw [mid1]; exact L14.1.1
    · rw [mid1]; exact L14.1.2
  obtain ⟨ch₁, hch₁⟩ := (hGc k K ff.model ff.β hW hβI GD1 hV1).1
  have hC1 := (hGc k K ff.model ff.β hW hβI GD1 hV1).2 ch₁ hch₁
  obtain ⟨Gl₁, hGl₁, hGl₁L⟩ := hGl hS ff hW hβI GD1 hV1 L11.1.1 L13.2.1 ch₁ hch₁
  have hJst₁ : IsFrameSupportedIdeal ff.model ff.β (GD1.gluingIdeal ch₁) := hC1.2.2.2.2.1
  have hWst₁ : IsNormalVariety (GD1.gluedModel ch₁) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJst₁.1).1

  have t1a : ∀ w ∈ tube ff.model ff.β G₄.lowerPiece, G₄.first.ψ w ≤ 26/5 → w ∈ tube ff.model ff.β Gl₁ := by
    intro w hw h
    obtain ⟨R, hR, hc, -⟩ := hGl₁.2.1 w hw (by show G₄.first.ψ w ≤ ((5 : ℚ) : ℝ) + 1/5; push_cast; linarith)
    exact ⟨R, hR, hc⟩
  have t1b : ∀ w ∈ tube ff.model ff.β G₄.middlePiece, 29/5 ≤ G₄.first.ψ w → w ∈ tube ff.model ff.β Gl₁ := by
    intro w hw h
    obtain ⟨R, hR, hc, -⟩ := hGl₁.2.2.1 w hw (by show ((5 : ℚ) : ℝ) + 4/5 ≤ G₄.first.ψ w; push_cast; linarith)
    exact ⟨R, hR, hc⟩
  have t1m : slab G₄.first.χ G₄.first.ψ 5 6 ⊆ tube ff.model ff.β Gl₁ := mid1 ▸ hGl₁.2.2.2.1

  let GD2 : ListedPiecesGluingData ff.model ff.β := ⟨G₄.first.χ, G₄.first.ψ, 7, GD1.gluingIdeal ch₁, Jc, Gl₁, G₄.upperPiece, GD1.gluedList ch₁, toEffList G₄.upperList,
    G₄.first.pχ, G₄.first.pχm, G₄.first.pψ 7, G₄.first.pψm 7, G₄.first.pψ 8, G₄.first.pψm 8, G₄.first.pψ (36/5), G₄.first.pψm (36/5),
    G₄.first.pψ (39/5), G₄.first.pψm (39/5)⟩
  have mid2 : GD2.window = slab G₄.first.χ G₄.first.ψ 7 8 := by
    ext w
    simp only [GD2, ListedPiecesGluingData.window, slab, Set.mem_setOf_eq]
    norm_num
  have sGl : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β Gl₁ (G₄.first.pψ q) (G₄.first.pψm q) := fun q hq =>
    hGl₁.2.2.2.2.2.2.1 _ _ (sψ1 q hq) (sψ3 q hq)
  have sGlχ : SeesPresentationStrongly ff.model ff.β Gl₁ G₄.first.pχ G₄.first.pχm := hGl₁.2.2.2.2.2.2.1 _ _ sχ1 sχ3
  have hV2 : GD2.IsValid := by
    unfold ListedPiecesGluingData.IsValid
    refine ⟨hJst₁, hJc, hGl₁.1, hA4o, effectiveList_isEffectiveOn_subset hGl₁.2.2.2.2.2.2.2 hGl₁.1.1, eA4, ?_, G₄.first.χ_fn,
      fnq 7 q7 _ rfl, fnq 8 q8 _ (by norm_num), fnq (36/5) q36 _ (by norm_num), fnq (39/5) q39 _ (by norm_num),
      ?_, ?_⟩
    · intro pp hpp
      simp only [GD2, ListedPiecesGluingData.presentationPairs, List.mem_cons, List.not_mem_nil, or_false] at hpp
      rcases hpp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨G₄.first.χ_N, sGlχ, sχ4⟩
      · exact ⟨G₄.first.ψ_N 7 q7, sGl 7 q7, sψ4 7 q7⟩
      · exact ⟨G₄.first.ψ_N 8 q8, sGl 8 q8, sψ4 8 q8⟩
      · exact ⟨G₄.first.ψ_N _ q36, sGl _ q36, sψ4 _ q36⟩
      · exact ⟨G₄.first.ψ_N _ q39, sGl _ q39, sψ4 _ q39⟩
    · rw [mid2]
      intro w hw
      refine ⟨?_, (L14.2.1 hw).2⟩
      have h3 := (L14.2.1 hw).1
      exact t1b w h3 (by obtain ⟨-, h, -⟩ := hw; linarith)
    · rw [mid2]
      intro w hw R hR R' hR' c c'
      obtain ⟨R₃, hR₃, c₃⟩ := (L14.2.1 hw).1
      obtain ⟨R₄, hR₄, c₄, huniq⟩ := hGl₁.2.2.1 w ⟨R₃, hR₃, c₃⟩
        (by obtain ⟨-, h, -⟩ := hw; show ((5 : ℚ) : ℝ) + 4/5 ≤ G₄.first.ψ w; push_cast; linarith)
      have e1 : R = R₄ := centre_unique_of_isNormalVariety hWst₁ (hGl₁.1.1 hR) (hGl₁.1.1 hR₄) c c₄
      have e2 : R₃ = R₄ := huniq R₃ hR₃ c₃
      have e3 : R₃ = R' := L14.2.2 w hw R₃ hR₃ R' hR' c₃ c'
      rw [e1, ← e2, e3]
  obtain ⟨ch₂, hch₂⟩ := (hGc k K ff.model ff.β hW hβI GD2 hV2).1
  have hC2 := (hGc k K ff.model ff.β hW hβI GD2 hV2).2 ch₂ hch₂
  obtain ⟨Gl₂, hGl₂, hGl₂L⟩ := hGl hS ff hW hβI GD2 hV2 hGl₁L L13.1.1 ch₂ hch₂

  have t2a : ∀ w ∈ tube ff.model ff.β Gl₁, G₄.first.ψ w ≤ 36/5 → w ∈ tube ff.model ff.β Gl₂ := by
    intro w hw h
    obtain ⟨R, hR, hc, -⟩ := hGl₂.2.1 w hw (by show G₄.first.ψ w ≤ ((7 : ℚ) : ℝ) + 1/5; push_cast; linarith)
    exact ⟨R, hR, hc⟩
  have t2b : ∀ w ∈ tube ff.model ff.β G₄.upperPiece, 39/5 ≤ G₄.first.ψ w → w ∈ tube ff.model ff.β Gl₂ := by
    intro w hw h
    obtain ⟨R, hR, hc, -⟩ := hGl₂.2.2.1 w hw (by show ((7 : ℚ) : ℝ) + 4/5 ≤ G₄.first.ψ w; push_cast; linarith)
    exact ⟨R, hR, hc⟩
  have t2m : slab G₄.first.χ G₄.first.ψ 7 8 ⊆ tube ff.model ff.β Gl₂ := mid2 ▸ hGl₂.2.2.2.1

  have hBM0 : IsFrameBlowupModel ff.model ff.β (normalizedBlowup ff.model G₄.first.ideal₀) := ⟨G₄.first.ideal₀, G₄.first.listedStructure₀.1, rfl⟩
  have hV0o : IsOpenSubspace G₄.first.V₀ (normalizedBlowup ff.model G₄.first.ideal₀) := ((G₄.first.listedStructure₀.2.1.2.2.1).1 hB).2.1
  have l0 := strongSeeingNeg k K ff.model ff.β hW hβI _ _ hBM0 hV0o (G₄.first.pψ 2) (G₄.first.pψm 2) (G₄.first.ψ_N 2 q2)
    (G₄.first.seeψ₀ 2 q2)
  have l7 := (strongSeeingSplits k K ff.model ff.β hW hβI _ _ hBM0 hV0o _ _ l0.2).2.2
  have htA1 : tube ff.model ff.β G₄.lowerPiece = tube ff.model ff.β G₄.second.first.enlargedV₀ := L11.1.2.2.2
  have tV0 : ∀ w ∈ tube ff.model ff.β G₄.first.V₀, G₄.first.ψ w ≤ 2 → w ∈ tube ff.model ff.β G₄.lowerPiece := by
    intro w hw hψ
    have h' : w ∈ tube ff.model ff.β (effectiveLocus ff.model (G₄.first.pψ 2).neg G₄.first.V₀) := by
      rw [l7]
      refine ⟨hw, ?_⟩
      have e1 := congrFun l0.1 w
      have e2 := congrFun (G₄.first.ψ_fn 2 q2) w
      show 0 ≤ (G₄.first.pψ 2).neg.toFun ff.model ff.β w
      rw [e1, e2]
      push_cast
      linarith
    obtain ⟨R, hR, hc⟩ := h'
    rw [htA1]
    exact ⟨R, Or.inr hR, hc⟩
  have tχ : ∀ w, 0 ≤ G₄.first.χ w → w ∈ tube ff.model ff.β G₄.lowerPiece := by
    intro w hw
    have h' : w ∈ tube ff.model ff.β G₄.first.chiNonneg₀ := by rw [L9.2.2.2.2.1]; exact hw
    obtain ⟨R, hR, hc⟩ := h'
    rw [htA1]
    exact ⟨R, Or.inl hR, hc⟩
  have htA3 : tube ff.model ff.β G₄.middlePiece = slab G₄.first.χ G₄.first.ψ 5 8 := L13.2.2.2.1
  have htA4 : tube ff.model ff.β G₄.upperPiece = {w | 0 ≤ G₄.first.χ w ∧ 5 ≤ G₄.first.ψ w} ∪
      (tube ff.model ff.β G₄.first.V₁ ∩ {w | 9 ≤ G₄.first.ψ w}) := L13.1.2.2.1

  have nnA : ∀ w ∈ tube ff.model ff.β G₄.first.V₀, G₄.first.ψ w ≤ 2 → w ∈ tube ff.model ff.β Gl₂ := fun w hw h =>
    t2a w (t1a w (tV0 w hw h) (by linarith)) (by linarith)
  have nnB : ∀ w, 0 ≤ G₄.first.χ w → w ∈ tube ff.model ff.β Gl₂ := by
    intro w hw
    by_cases a : G₄.first.ψ w ≤ 26/5
    · exact t2a w (t1a w (tχ w hw) a) (by linarith)
    push_neg at a
    by_cases b : G₄.first.ψ w ≤ 6
    · exact t2a w (t1m ⟨hw, by linarith, b⟩) (by linarith)
    push_neg at b
    by_cases c : G₄.first.ψ w ≤ 36/5
    · refine t2a w (t1b w ?_ (by linarith)) c
      rw [htA3]; exact ⟨hw, by linarith, by linarith⟩
    push_neg at c
    by_cases d : G₄.first.ψ w ≤ 8
    · exact t2m ⟨hw, by linarith, d⟩
    push_neg at d
    refine t2b w ?_ (by linarith)
    rw [htA4]; exact Or.inl ⟨hw, by linarith⟩
  have nnC : ∀ w ∈ tube ff.model ff.β G₄.first.V₁, 9 ≤ G₄.first.ψ w → w ∈ tube ff.model ff.β Gl₂ := by
    intro w hw h
    refine t2b w ?_ (by linarith)
    rw [htA4]; exact Or.inr ⟨hw, h⟩

  have hψc : Continuous G₄.first.ψ := by
    have h := continuous_fn_of_isFrameSupported hW hβI (G₄.first.seeψ₀ 5 q5).1.1
    rw [G₄.first.ψ_fn 5 q5] at h
    have h2 := h.add (continuous_const : Continuous (fun _ : AnalyticFrameLocus ff.model ff.β => ((5 : ℚ) : ℝ)))
    convert h2 using 1
    funext w
    simp
  have hχc : Continuous G₄.first.χ := by
    have h := continuous_fn_of_isFrameSupported hW hβI G₄.first.seeχ₀.1.1
    rwa [G₄.first.χ_fn] at h
  have hnn : tube ff.model ff.β Gl₂ ∈ nhdsSet (G₄.first.set₀ ∪ G₄.first.set₁) := by
    rw [mem_nhdsSet_iff_forall]
    intro w hw
    by_cases h1 : G₄.first.ψ w < 1
    · have hI : w ∈ interiorTube ff.model ff.β G₄.first.V₀ := by
        by_contra hn
        have := G₄.first.ψ_big w ⟨hw, hn⟩
        linarith
      refine Filter.mem_of_superset ((isOpen_interior.inter (isOpen_lt hψc continuous_const)).mem_nhds ⟨hI, h1⟩) ?_
      rintro v ⟨hv, hv1⟩
      have hv1' : G₄.first.ψ v < 1 := hv1
      exact nnA v (interior_subset hv) (by linarith)
    by_cases h10 : 10 < G₄.first.ψ w
    · have hI : w ∈ interiorTube ff.model ff.β G₄.first.V₁ := by
        by_contra hn
        have := G₄.first.ψ_neg w ⟨hw, hn⟩
        linarith
      refine Filter.mem_of_superset ((isOpen_interior.inter (isOpen_lt continuous_const hψc)).mem_nhds ⟨hI, (show w ∈ {v | 10 < G₄.first.ψ v} from h10)⟩) ?_
      rintro v ⟨hv, hv1⟩
      have hv1' : 10 < G₄.first.ψ v := hv1
      exact nnC v (interior_subset hv) (by linarith)
    · push_neg at h1 h10
      have hc := G₄.first.χ_pos w ⟨hw, by linarith, by linarith⟩
      refine Filter.mem_of_superset ((isOpen_lt continuous_const hχc).mem_nhds (show w ∈ {v | 0 < G₄.first.χ v} from hc)) ?_
      intro v hv
      exact nnB v (le_of_lt hv)

  have hJst₂ : IsFrameSupportedIdeal ff.model ff.β (GD2.gluingIdeal ch₂) := hC2.2.2.2.2.1
  refine ⟨GD2.gluedModel ch₂, Gl₂, divListOfEffList K (GD2.gluedList ch₂), ?_, ?_⟩
  · unfold IsListedStructure
    refine ⟨hB, ⟨_, hJst₂, rfl⟩, ?_, hGl₂L, hnn⟩
    unfold FrameData.IsFrameOpenIn
    refine ⟨fun _ => ⟨⟨_, hJst₂, rfl⟩, hGl₂.1, ?_⟩, fun hE => absurd hB (by rw [hE]; exact Set.not_nonempty_empty)⟩
    obtain ⟨W'', hW''⟩ := hGl₂L.1.1
    exact (hW''.1 hB).2.2
  · intro a R hR
    exact ((hGl₂.2.2.2.2.2.2.2 a).2.2.1 R (hGl₂.1.1 hR)).2

end Main

end Foliation.AllRanks.Global.ListedStructures

import Foliation.Curves.GlobalStep.LocalStructureBadIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

def PreGoodBlowupNearClosure (D : Derivation k K K) (X W : Model k K) (ξ : Subalgebra k K) : Prop :=
  ∃ J : IdealSheaf k K, IsCoherentIdeal W J ∧ IsCosupportedIn W J (badLocusIdeal D X W ξ) ∧ IsPrincipalizingBlowupModel D X (normalizedBlowup W J) ∧ ξ ∈ normalizedBlowup W J ∧
    ∃ V : Model k K, IsPreGood D X (normalizedBlowup W J) V ∧ ∀ R' ∈ normalizedBlowup W J, R' ≤ ξ → R' ∈ V

def closureIdeal (y : Subalgebra k K) : IdealSheaf k K := fun R => {f | f ∈ R ∧ (R ≤ y → f ∈ nonUnits y)}

theorem pull_subset_badLocusIdeal {D : Derivation k K K} {X W W₁ : Model k K} (hW : IsNormalVariety W) (hW₁ : IsNormalVariety W₁)
    (hO : LiesOver W₁ W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {y₁ : Subalgebra k K} (hy₁ : y₁ ∈ W₁)
    (hB : (1 : K) ∉ pullback W β y₁) : ∀ R ∈ W₁, pullback W β R ⊆ badLocusIdeal D X W₁ y₁ R := by
  have hP : IsCoherentIdeal W₁ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₁) hO hβ).1
  intro R hR f hf
  refine ⟨FrameOfVariety.isCoherentIdeal_subset hW₁ hP hR hf, fun R' hR' hRR' hnot => ?_⟩
  have hle : R' ≤ y₁ := by
    by_contra h; exact hnot (Or.inr ⟨hR', h⟩)
  have hfR' : f ∈ pullback W β R' := by
    rw [(ChartProperties.idealSheafAxioms k).gen hW₁ hP hR hR' hRR']; exact Submodule.subset_span hf
  have h1 : (1 : K) ∉ pullback W β R' := by
    intro h1
    apply hB
    rw [(ChartProperties.idealSheafAxioms k).gen hW₁ hP hR' hy₁ hle]; exact Submodule.subset_span h1
  exact ⟨FrameOfVariety.isCoherentIdeal_subset hW₁ hP hR' hfR', fun hu => h1 (one_mem_of_mem_of_isUnitIn (Seeing.spanIn_isCoherentIdeal_eq hW₁ hP hR') hfR' hu)⟩

theorem one_not_mem_pull_of_centre {W W₁ : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β)
    (hW₁ : IsNormalVariety W₁) (hO : LiesOver W₁ W) (w : AnalyticFrameLocus W β) {y : Subalgebra k K} (hy : y ∈ W₁)
    (hc : w.pt.HasCenter y) : (1 : K) ∉ pullback W β y := by
  have hP : IsCoherentIdeal W₁ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₁) hO hβ).1
  intro h1
  have hn := ((ChartProperties.valuationPointAxioms k).norm_ops hW₁ hP hP ⟨y, hy, hc⟩).2.2.2.2.2.2 y hy hc
  have hpull := (ChartProperties.valuationPointAxioms k).norm_pull hW hW₁ hO hβ ⟨y, hy, hc⟩
  have h2 : idealNorm W β w.pt = 1 := by rw [← hpull]; exact hn.2 h1
  rw [show idealNorm W β w.pt = Real.exp (-1) from w.2.2] at h2
  have h3 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  linarith

theorem exists_structure_near_point {D : Derivation k K K} {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsNormalVariety W)
    {ξ : Subalgebra k K} (hF : IsFrame D X W (badLocusIdeal D X W ξ)) (w : AnalyticFrameLocus W (badLocusIdeal D X W ξ)) {W₁ : Model k K}
    (hW₁ : (GradedVarietyWithBoundary.ofVariety W hW (badLocusIdeal D X W ξ) hF.2.1).IsModel W₁) {y₁ : Subalgebra k K} (hy₁ : y₁ ∈ W₁)
    (hc : w.pt.HasCenter y₁) (hIH : PreGoodBlowupNearClosure D X W₁ y₁) :
    ∃ N : Set (AnalyticFrameLocus W (badLocusIdeal D X W ξ)), N ∈ nhds w ∧ IsClosed N ∧ ∃ W₂ V₂ : Model k K,
      IsPreGoodStructureNear D X W (badLocusIdeal D X W ξ) N W₂ V₂ := by
  have hβ : IsCoherentIdeal W (badLocusIdeal D X W ξ) := hF.2.1
  obtain ⟨J, ⟨hJi, -, hJc⟩, rfl⟩ := hW₁
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW hJi
  have hW₁v : IsNormalVariety (normalizedBlowup W J) := hv.1
  have hO : LiesOver (normalizedBlowup W J) W := hv.2.1.1
  have hB1 : (1 : K) ∉ pullback W (badLocusIdeal D X W ξ) y₁ := one_not_mem_pull_of_centre hW hβ hW₁v hO w hy₁ hc
  obtain ⟨J₁, hJ₁i, hJ₁c, -, hy₁W₂, V₂, hV₂, hY₂⟩ := hIH
  have hcos : IsCosupportedIn (normalizedBlowup W J) J₁ (pullback W (badLocusIdeal D X W ξ)) := fun R hR f hf =>
    hJ₁c R hR (pull_subset_badLocusIdeal hW hW₁v hO hβ hy₁ hB1 R hR hf)
  obtain ⟨J'', d, hq'', heq, -⟩ := blowupOfBlowupIsBlowup k K 0 (GradedVarietyWithBoundary.ofVariety W hW (badLocusIdeal D X W ξ) hβ) J J₁
    ⟨hJi, trivialGrading_isInvariantIdeal hJi, hJc⟩ ⟨hJ₁i, trivialGrading_isInvariantIdeal hJ₁i, hcos⟩
  have heq' : normalizedBlowup W J'' = normalizedBlowup (normalizedBlowup W J) J₁ := heq
  have hB₂ : IsFrameBlowupModel W (badLocusIdeal D X W ξ) (normalizedBlowup (normalizedBlowup W J) J₁) :=
    ⟨J'', ⟨hq''.1, (FrameOfVariety.isCosupportedIn_iff_pull hW hβ subset_rfl).2 hq''.2.2⟩, heq'.symm⟩
  have hW₂v : IsNormalVariety (normalizedBlowup (normalizedBlowup W J) J₁) := ((ChartProperties.normalizedBlowupChartDescription k).var hW₁v hJ₁i).1
  have hne : y₁ ≠ ⊤ := by
    rintro rfl
    apply hB1
    have htop : (⊤ : Subalgebra k K) ∈ W := (ChartProperties.normalVarietyProperties k).top hW
    exact Submodule.subset_span ⟨⊤, htop, FrameOfVariety.dominates_refl _, Seeing.one_mem_top hW hβ⟩
  have hIi : IsCoherentIdeal (normalizedBlowup (normalizedBlowup W J) J₁) (closureIdeal y₁) := ((ChartProperties.idealSheafAxioms k).closure hW₂v hy₁W₂ hne).1
  have hUo := ((tubeOpenClosedAndPreimage k K D X W (badLocusIdeal D X W ξ) hX hF).1 _ hB₂).1 _ hIi
  have hwU : w ∈ tube W (badLocusIdeal D X W ξ) {R | R ∈ normalizedBlowup (normalizedBlowup W J) J₁ ∧ (1 : K) ∉ closureIdeal y₁ R} :=
    ⟨y₁, ⟨hy₁W₂, fun h => (h.2 le_rfl).2 (isUnitIn_one y₁)⟩, hc⟩
  have hUsub : tube W (badLocusIdeal D X W ξ) {R | R ∈ normalizedBlowup (normalizedBlowup W J) J₁ ∧ (1 : K) ∉ closureIdeal y₁ R} ⊆
      tube W (badLocusIdeal D X W ξ) V₂ := by
    rintro w' ⟨R, ⟨hR, h1⟩, hc'⟩
    refine ⟨R, hY₂ R hR ?_, hc'⟩
    by_contra hn
    exact h1 ⟨R.one_mem, fun h => absurd h hn⟩
  have : CompactSpace (AnalyticFrameLocus W (badLocusIdeal D X W ξ)) := FrameOfVariety.compactSpace_LT hW hβ
  have : T2Space (AnalyticFrameLocus W (badLocusIdeal D X W ξ)) := FrameOfVariety.t2Space_LT hW hβ
  obtain ⟨N, hNw, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hwU)
  exact ⟨N, hNw, hNc, _, V₂, hB₂, hV₂, Filter.mem_of_superset (hUo.mem_nhdsSet.2 hNU) hUsub⟩

theorem exists_structure_of_isCompact (hG : StructureOfCompactUnion.{u}) {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (hW : IsNormalVariety W) {Kc : Set (AnalyticFrameLocus W β)} (hKc : IsCompact Kc)
    (hloc : ∀ w ∈ Kc, ∃ N : Set (AnalyticFrameLocus W β), N ∈ nhds w ∧ IsClosed N ∧ ∃ W₂ V₂ : Model k K,
      IsPreGoodStructureNear D X W β N W₂ V₂) :
    ∃ W' V : Model k K, IsPreGoodStructureNear D X W β Kc W' V := by
  have : CompactSpace (AnalyticFrameLocus W β) := FrameOfVariety.compactSpace_LT hW hF.2.1
  classical
  choose! N hNw hNc W₂ V₂ hS using hloc
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover N hNw
  have key : ∀ s : Finset (AnalyticFrameLocus W β), (∀ x ∈ s, x ∈ Kc) →
      ∃ W' V : Model k K, IsPreGoodStructureNear D X W β (⋃ x ∈ s, N x) W' V := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨W, ∅, ?_, ?_, ?_⟩
      · obtain ⟨J, hJ, hJeq⟩ := FrameOfVariety.isModel_ofVariety_self hW hF.2.1
        exact ⟨J, ⟨hJ.1, (FrameOfVariety.isCosupportedIn_iff_pull hW hF.2.1 subset_rfl).2 hJ.2.2⟩, hJeq⟩
      · exact ⟨⟨Set.empty_subset _, fun R hR => hR.elim⟩, 1, one_pos, fun R hR => hR.elim,
          fun μ _ R hR => hR.elim⟩
      · simp
    | insert a s ha ih =>
      intro hs
      obtain ⟨W', V, hS'⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have hcs : IsCompact (⋃ x ∈ s, N x) :=
        s.isCompact_biUnion (fun x hx => (hNc x (hs x (Finset.mem_insert_of_mem hx))).isCompact)
      have ha' : a ∈ Kc := hs a (Finset.mem_insert_self a s)
      obtain ⟨W'', V'', h⟩ := hG k K D X W β hX hF _ _ (hNc a ha').isCompact hcs _ _ _ _ (hS a ha') hS'
      refine ⟨W'', V'', ?_⟩
      rwa [Finset.set_biUnion_insert]
  obtain ⟨W', V, h⟩ := key t htK
  exact ⟨W', V, h.1, h.2.1, nhdsSet_mono hcov h.2.2⟩

end

end Foliation.Curves.GlobalStep

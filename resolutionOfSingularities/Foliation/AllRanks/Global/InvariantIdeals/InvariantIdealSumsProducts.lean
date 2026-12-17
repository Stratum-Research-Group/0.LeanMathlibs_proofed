import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeStabilityClause

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open scoped Pointwise
open Statement.RationalCharts

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegralClosureStable_of_between_union [CharZero k] [Desingularization.PerfectBaseField k] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (P J₁ J₂ J : Set E) (hJ₁ : J₁ ⊆ C) (hJ₂ : J₂ ⊆ C)
    (hJ : J ⊆ C) (h1 : J₁ ⊆ J) (h2 : J₂ ⊆ J) (hup : J ⊆ spanIn C (J₁ ∪ J₂))
    (hS₁ : IsIntegralClosureStable K F C P J₁) (hS₂ : IsIntegralClosureStable K F C P J₂) : IsIntegralClosureStable K F C P J := by
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hsub : ∀ (X : Set E), X ⊆ Desingularization.LogRegularModels.integralClosureIdeal C X := fun X x hx => hIcl.span.2.2.1 (Submodule.subset_span hx)
  set J' : Set E := integralClosureIdeal C J₁ ∪ integralClosureIdeal C J₂ with hJ'
  have hJ'C : J' ⊆ C := fun y hy => hy.elim (fun h => h.1) (fun h => h.1)
  have heq : Desingularization.LogRegularModels.integralClosureIdeal C J' = Desingularization.LogRegularModels.integralClosureIdeal C J := by
    apply le_antisymm
    · apply hIcl.mono le_rfl
      rintro y (hy | hy)
      · exact hIcl.mono le_rfl (fun z hz => hsub J (h1 hz)) hy.2
      · exact hIcl.mono le_rfl (fun z hz => hsub J (h2 hz)) hy.2
    · apply hIcl.mono le_rfl
      intro y hy
      have h3 := hup hy
      have h4 : y ∈ spanIn C J' := by
        change y ∈ Submodule.span C (J₁ ∪ J₂) at h3
        change y ∈ Submodule.span C J'
        refine Submodule.span_mono ?_ h3
        rintro z (hz | hz)
        · exact Or.inl ⟨hJ₁ hz, hsub J₁ hz⟩
        · exact Or.inr ⟨hJ₂ hz, hsub J₂ hz⟩
      exact hIcl.span.2.2.1 h4
  intro θ hθ x hx hxi
  have hθC := ((mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ).2.1
  have hstab : ∀ z ∈ spanIn C J', θ z ∈ spanIn C J' := by
    apply derivation_mem_spanIn C J' θ hθC
    rintro y (hy | hy)
    · exact Submodule.subset_span (Or.inl ⟨hθC y hy.1, hS₁ θ hθ y hy.1 hy.2⟩)
    · exact Submodule.subset_span (Or.inr ⟨hθC y hy.1, hS₂ θ hθ y hy.1 hy.2⟩)
  have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal C J' := by rw [heq]; exact hxi
  have := icl_derivation_stable C hfg hnorm θ hθC hJ'C hstab hx hx'
  rwa [heq] at this

def pointwiseProducts (X Y : Set E) : Set E := {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b}

theorem pointwiseProducts_eq_mul (X Y : Set E) : pointwiseProducts X Y = X * Y := by
  ext f
  simp only [pointwiseProducts, Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem isIntegralClosureStable_of_between_pointwiseProducts [CharZero k] [Desingularization.PerfectBaseField k] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (P J₁ J₂ J : Set E) (hJ₁ : J₁ ⊆ C) (hJ₂ : J₂ ⊆ C)
    (hJ : J ⊆ C) (h12 : pointwiseProducts J₁ J₂ ⊆ J) (hup : J ⊆ spanIn C (pointwiseProducts J₁ J₂))
    (hS₁ : IsIntegralClosureStable K F C P J₁) (hS₂ : IsIntegralClosureStable K F C P J₂) : IsIntegralClosureStable K F C P J := by
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hsub : ∀ (X : Set E), X ⊆ Desingularization.LogRegularModels.integralClosureIdeal C X := fun X x hx => hIcl.span.2.2.1 (Submodule.subset_span hx)
  set J' : Set E := pointwiseProducts (integralClosureIdeal C J₁) (integralClosureIdeal C J₂) with hJ'
  have hJ'C : J' ⊆ C := by
    rintro y ⟨a, ha, b, hb, rfl⟩
    exact C.mul_mem ha.1 hb.1
  have hspJ : (Submodule.span C J₁ * Submodule.span C J₂ : Submodule C E) ≤ Submodule.span C J := by
    rw [Submodule.span_mul_span, ← pointwiseProducts_eq_mul]
    exact Submodule.span_mono h12
  have heq : Desingularization.LogRegularModels.integralClosureIdeal C J' = Desingularization.LogRegularModels.integralClosureIdeal C J := by
    apply le_antisymm
    · apply hIcl.mono le_rfl
      rintro y ⟨a, ha, b, hb, rfl⟩
      have hab := hIcl.mul ha.2 hb.2
      refine hIcl.mono le_rfl ?_ hab
      intro z hz
      exact (hIcl.span (R := C) (I := J)).2.2.1 (hspJ hz)
    · apply hIcl.mono le_rfl
      intro y hy
      have h3 := hup hy
      have h4 : y ∈ spanIn C J' := by
        change y ∈ Submodule.span C (pointwiseProducts J₁ J₂) at h3
        change y ∈ Submodule.span C J'
        refine Submodule.span_mono ?_ h3
        rintro z ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ⟨hJ₁ ha, hsub J₁ ha⟩, b, ⟨hJ₂ hb, hsub J₂ hb⟩, rfl⟩
      exact hIcl.span.2.2.1 h4
  intro θ hθ x hx hxi
  have hθC := ((mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ).2.1
  have hstab : ∀ z ∈ spanIn C J', θ z ∈ spanIn C J' := by
    apply derivation_mem_spanIn C J' θ hθC
    rintro y ⟨a, ha, b, hb, rfl⟩
    have ha' : θ a ∈ integralClosureIdeal C J₁ := ⟨hθC a ha.1, hS₁ θ hθ a ha.1 ha.2⟩
    have hb' : θ b ∈ integralClosureIdeal C J₂ := ⟨hθC b hb.1, hS₂ θ hθ b hb.1 hb.2⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨a, ha, θ b, hb', rfl⟩) ?_
    exact Submodule.subset_span ⟨θ a, ha', b, hb, by ring⟩
  have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal C J' := by rw [heq]; exact hxi
  have := icl_derivation_stable C hfg hnorm θ hθC hJ'C hstab hx hx'
  rwa [heq] at this

end Gen

section KLevel

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem coe_mem_spanIn_of_mem_spanIn (B : Subalgebra k K) (D : Subalgebra k E) (hBD : ∀ b ∈ B, (b : E) ∈ D) (S : Set K) (T : Set E)
    (hST : ∀ s ∈ S, (s : E) ∈ T) : ∀ f ∈ spanIn B S, (f : E) ∈ spanIn D T := by
  intro f hf
  change f ∈ Submodule.span B S at hf
  change (f : E) ∈ Submodule.span D T
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hST x hx)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [IntermediateField.coe_add]; exact Submodule.add_mem _ hx hy
  | smul b z _ hz =>
    have e : ((b • z : K) : E) = ((b : K) : E) * (z : E) := rfl
    rw [e]
    have := Submodule.smul_mem _ (⟨((b : K) : E), hBD b b.2⟩ : D) hz
    simpa [Subalgebra.smul_def] using this

theorem spanIn_union_spanIn (R : Subalgebra k K) (S₁ S₂ : Set K) :
    spanIn R (spanIn R S₁ ∪ spanIn R S₂) = spanIn R (S₁ ∪ S₂) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem spanIn_prod_spanIn (R : Subalgebra k K) (S₁ S₂ : Set K) :
    spanIn R {f | ∃ a ∈ spanIn R S₁, ∃ b ∈ spanIn R S₂, f = a * b} =
      spanIn R {f | ∃ a ∈ S₁, ∃ b ∈ S₂, f = a * b} := by
  have e : ∀ X Y : Set K, {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} = X * Y := by
    intro X Y
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  unfold spanIn
  rw [e, e, ← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]

theorem coe_mem_etaleRing {V : Model k K} (N : EtaleNeighborhood K V) {b : K} (hb : b ∈ N.piece) : (b : E) ∈ N.etaleRing :=
  N.piece_le_etaleRing (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)

theorem etaleNeighborhood_fg [CharZero k] {V : Model k K} (N : EtaleNeighborhood K V) : N.etaleRing.FG := by
  have h1 : (Statement.mapToExtension K N.piece).FG := N.isChart_piece.1.map K.val
  exact fg_of_isEtaleOver h1 ⟨N.piece_le_etaleRing, N.etale⟩

theorem sectionsOnPiece_subset_etaleRing {V : Model k K} (N : EtaleNeighborhood K V) (J : IdealSheaf k K) : sectionsOnPiece K J N.piece ⊆ N.etaleRing := by
  rintro x ⟨f, hf, -, rfl⟩
  exact coe_mem_etaleRing N hf

theorem mem_sectionsOnPiece_of_generators {V : Model k K} (N : EtaleNeighborhood K V) (c : IdealSheaf k K) (S : Set K) (hSB : S ⊆ N.piece)
    (hS : ∀ R ∈ spec N.piece, c R = spanIn R S) : ∀ s ∈ S, (s : E) ∈ sectionsOnPiece K c N.piece := by
  intro s hs
  refine ⟨s, hSB hs, fun R hR => ?_, rfl⟩
  rw [hS R hR]
  exact Submodule.subset_span hs

end KLevel

section L7b

theorem invariantIdealSumMul_of_invariantIdealStableOnEveryCover (h6e : InvariantIdealStableOnEveryCover.{u}) : InvariantIdealSumMul.{u} := by
  intro k E _ _ _ _ _ _ K hK F W πW V c₁ c₂ hset hpre hc₁ hc₂ hi₁ hi₂
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k

  have at_pt : ∀ R ∈ V, ∃ N : EtaleNeighborhood K V, N.LiesOver R ∧ ∃ A₁ : Subalgebra k E,
      IsGoodAdmissibleCover K F N.etaleRing A₁ (sectionsOnPiece K πW N.piece) ∧ A₁.FG ∧ (∀ x ∈ fractionFieldIn A₁, IsIntegral A₁ x → x ∈ A₁) ∧
      N.etaleRing ≤ A₁ ∧ IsIntegralClosureStable K F A₁ (sectionsOnPiece K πW N.piece) (sectionsOnPiece K c₁ N.piece) ∧
      IsIntegralClosureStable K F A₁ (sectionsOnPiece K πW N.piece) (sectionsOnPiece K c₂ N.piece) ∧
      ∃ S₁ S₂ : Set K, S₁ ⊆ N.piece ∧ S₂ ⊆ N.piece ∧ (∀ R' ∈ spec N.piece, c₁ R' = spanIn R' S₁) ∧
        (∀ R' ∈ spec N.piece, c₂ R' = spanIn R' S₂) := by
    intro R hR
    obtain ⟨N, hL, A₁, hg⟩ := hpre R hR
    obtain ⟨hfg, hnorm⟩ := admissibleCover_fg_integrallyClosed (etaleNeighborhood_fg N) hg.1
    obtain ⟨S₁, -, hS₁B, -, hS₁⟩ := hc₁ N.piece N.isChart_piece N.spec_piece_subset
    obtain ⟨S₂, -, hS₂B, -, hS₂⟩ := hc₂ N.piece N.isChart_piece N.spec_piece_subset
    exact ⟨N, hL, A₁, hg, hfg, hnorm, le_admissibleCover hg.1,
      h6e k E K hK F W πW V c₁ hset hpre hc₁ hi₁ N A₁ hg,
      h6e k E K hK F W πW V c₂ hset hpre hc₂ hi₂ N A₁ hg, S₁, S₂, hS₁B, hS₂B, hS₁, hS₂⟩
  constructor
  · refine ⟨fun R hR => ?_, fun R hR => ?_⟩
    · intro f hf
      obtain ⟨hfR, n, hn⟩ := hi₁.1 R hR hf
      refine ⟨hfR, n, ?_⟩
      change f ^ n ∈ Submodule.span R (c₁ R) at hn
      change f ^ n ∈ Submodule.span R (spanIn R (c₁ R ∪ c₂ R))
      refine Submodule.span_mono ?_ hn
      intro z hz
      exact Submodule.subset_span (Or.inl hz)
    obtain ⟨N, hL, A₁, hg, hfg, hnorm, hAA₁, hs₁, hs₂, S₁, S₂, hS₁B, hS₂B, hS₁, hS₂⟩ := at_pt R hR
    refine ⟨N, hL, A₁, hg, ?_⟩
    have hsubA : ∀ J : IdealSheaf k K, sectionsOnPiece K J N.piece ⊆ A₁ := fun J x hx => hAA₁ (sectionsOnPiece_subset_etaleRing N J hx)
    refine isIntegralClosureStable_of_between_union K F A₁ hfg hnorm _ _ _ _ (hsubA c₁) (hsubA c₂) (hsubA _) ?_ ?_ ?_ hs₁ hs₂
    · rintro x ⟨f, hfB, hf, rfl⟩
      exact ⟨f, hfB, fun R' hR' => Submodule.subset_span (Or.inl (hf R' hR')), rfl⟩
    · rintro x ⟨f, hfB, hf, rfl⟩
      exact ⟨f, hfB, fun R' hR' => Submodule.subset_span (Or.inr (hf R' hR')), rfl⟩
    · rintro x ⟨f, hfB, hf, rfl⟩
      have hloc : f ∈ spanIn N.piece (S₁ ∪ S₂) := by
        rw [hb.span_local]
        intro R' hR'
        have := hf R' hR'
        change f ∈ spanIn R' (c₁ R' ∪ c₂ R') at this
        rwa [hS₁ R' hR', hS₂ R' hR', spanIn_union_spanIn] at this
      refine coe_mem_spanIn_of_mem_spanIn N.piece A₁ (fun b hb' => hAA₁ (coe_mem_etaleRing N hb')) (S₁ ∪ S₂) _ ?_ f hloc
      rintro s (hs | hs)
      · exact Or.inl (mem_sectionsOnPiece_of_generators N c₁ S₁ hS₁B hS₁ s hs)
      · exact Or.inr (mem_sectionsOnPiece_of_generators N c₂ S₂ hS₂B hS₂ s hs)
  · refine ⟨fun R hR => ?_, fun R hR => ?_⟩
    · intro f hf
      obtain ⟨hfR, n, hn⟩ := hi₁.1 R hR hf
      obtain ⟨-, m, hm⟩ := hi₂.1 R hR hf
      refine ⟨hfR, n + m, ?_⟩
      change f ^ n ∈ Submodule.span R (c₁ R) at hn
      change f ^ m ∈ Submodule.span R (c₂ R) at hm
      change f ^ (n + m) ∈ Submodule.span R (spanIn R {g | ∃ a ∈ c₁ R, ∃ b ∈ c₂ R, g = a * b})
      have h1 := Submodule.mul_mem_mul hn hm
      rw [Submodule.span_mul_span, ← pow_add] at h1
      refine Submodule.span_mono ?_ h1
      intro z hz
      obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_mul.1 hz
      exact Submodule.subset_span ⟨a, ha, b, hb', rfl⟩
    obtain ⟨N, hL, A₁, hg, hfg, hnorm, hAA₁, hs₁, hs₂, S₁, S₂, hS₁B, hS₂B, hS₁, hS₂⟩ := at_pt R hR
    refine ⟨N, hL, A₁, hg, ?_⟩
    have hsubA : ∀ J : IdealSheaf k K, sectionsOnPiece K J N.piece ⊆ A₁ := fun J x hx => hAA₁ (sectionsOnPiece_subset_etaleRing N J hx)
    refine isIntegralClosureStable_of_between_pointwiseProducts K F A₁ hfg hnorm _ _ _ _ (hsubA c₁) (hsubA c₂) (hsubA _) ?_ ?_ hs₁ hs₂
    · rintro x ⟨_, ⟨f, hfB, hf, rfl⟩, _, ⟨g, hgB, hg', rfl⟩, rfl⟩
      refine ⟨f * g, N.piece.mul_mem hfB hgB, fun R' hR' => Submodule.subset_span ⟨f, hf R' hR', g, hg' R' hR', rfl⟩, ?_⟩
      rw [IntermediateField.coe_mul]
    · rintro x ⟨f, hfB, hf, rfl⟩
      have hloc : f ∈ spanIn N.piece {h | ∃ a ∈ S₁, ∃ b ∈ S₂, h = a * b} := by
        rw [hb.span_local]
        intro R' hR'
        have := hf R' hR'
        change f ∈ spanIn R' {h | ∃ a ∈ c₁ R', ∃ b ∈ c₂ R', h = a * b} at this
        rwa [hS₁ R' hR', hS₂ R' hR', spanIn_prod_spanIn] at this
      refine coe_mem_spanIn_of_mem_spanIn N.piece A₁ (fun b hb' => hAA₁ (coe_mem_etaleRing N hb')) _ _ ?_ f hloc
      rintro s ⟨a, ha, b, hb', rfl⟩
      refine ⟨(a : E), mem_sectionsOnPiece_of_generators N c₁ S₁ hS₁B hS₁ a ha, (b : E), mem_sectionsOnPiece_of_generators N c₂ S₂ hS₂B hS₂ b hb', ?_⟩
      rw [IntermediateField.coe_mul]

end L7b

end Foliation.AllRanks.Global.InvariantIdeals

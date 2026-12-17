import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.RootChain
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnEndsAndRoots
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.RootNodes.CentreRoots
open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

universe u

section

section

private theorem exists_uniform_bound_of_mono (p : ℕ → ℕ → Prop) (hm : ∀ i b b', b ≤ b' → p i b → p i b') :
    ∀ m : ℕ, (∀ i < m, ∃ b, p i b) → ∃ b, ∀ i < m, p i b := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro h
    obtain ⟨b, hb⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b', hb'⟩ := h m (by omega)
    refine ⟨max b b', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact hm i b _ (le_max_left _ _) (hb i hi)
    · subst hi
      exact hm _ b' _ (le_max_right _ _) hb'

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

private theorem rootNode_zeroGenerators_eq (C : Subalgebra A (FractionRing A)) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (cπ : FractionRing A) (nπ : Fin r → ℤ) (τ : Fin r → FractionRing A) (j : Fin (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot C R cπ nπ τ).toInversionNode.numGeneratorSets) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot C R cπ nπ τ).toInversionNode.generatorSets j = {single nπ cπ} := by
  obtain ⟨l, hl⟩ := j
  have hl0 : l = 0 := by change l < 0 + 1 at hl; omega
  subst hl0
  rfl

private theorem rootNode_divisorGenerators_eq_empty (C : Subalgebra A (FractionRing A)) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (cπ : FractionRing A) (nπ : Fin r → ℤ) (τ : Fin r → FractionRing A) (D : Fin r) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot C R cπ nπ τ).toInversionNode.divisorGenerators D = ∅ := rfl

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.exists_root_node_bound : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupRootInvariant.{u} := by
  intro k _ _ s j R W hW _ w 𝔞 CI n mc gens par r cidx Rg cπ nπ τ hC hI
  have hb := exists_uniform_bound_of_mono (fun i b => ∀ (P : Ideal (Rg i)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (Rg i) P →
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount (Rg i) (single (nπ i) (cπ i)) P ≤ b) (fun i b b' hbb' h P _ hP => (h P hP).trans hbb') (mc n)
    (fun i hi => by
      haveI : IsNoetherianRing (Rg i) := (hI i hi).2.1.2.1
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.divisorBranchCount_bounded k _ r (Rg i) (single (nπ i) (cπ i))).elim fun b hb => ⟨b, fun P _ _ => hb P⟩)
  dsimp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt] at hC
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h17, h18, h19, h20, h21, h22⟩ := hC
  refine hb.elim fun b hb => ⟨b, ?_, ?_⟩
  · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix
    dsimp only
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      fun Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂ => h15 Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂⟩
  · intro i hi i' hi'
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupChains.chain_principal_last 𝔞 gens par mc n h3 h6 h12 i hi, (hI i hi).1,
        _root_.Desingularization.FunctorialResolution.LaurentCharts.centreSequenceInvariant_start k _ r (Rg i) (cπ i) (nπ i) (τ i) b (hI i hi).2.1 (hI i hi).2.2 (hb i hi),
        h17 i hi, h18 i hi, h19 i hi, h20 i hi⟩
    · have h' := (h21 i' hi' i hi).1
      have hO := h21 i hi i' hi'
      refine ⟨hO.1, ?_, hO.2.1, rfl, fun l hl hl' => ?_, fun D => rfl, hO.2.2.2⟩
      · exact h'.elim fun c hc => hc.elim fun m hm =>
          ⟨c, m, hm.1, hm.2.1, (congrArg (Algebra.adjoin k) (Set.union_comm _ _)).trans hm.2.2⟩
      · rw [rootNode_zeroGenerators_eq, rootNode_zeroGenerators_eq]
        exact hO.2.2.1 ⟨l, hl⟩
    · intro Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂
      have hc := h22 Y hY hYd y hg b₁ b₂ e₁ e₂ φ₁ φ₂ f₁ f₂ i hi i' hi'
      refine hc.elim fun a ha => ⟨a, ha.1, ha.2.elim fun c hc' => hc'.elim fun m hm =>
        ⟨⟨c, m, hm.1, hm.2.1, hm.2.2.1⟩, hm.2.2.2.1, hm.2.2.2.2.1, rfl, fun l hl hl' => ?_,
          fun D => ?_, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩⟩
      · rw [rootNode_zeroGenerators_eq, rootNode_zeroGenerators_eq]
        exact hm.2.2.2.2.2.1 ⟨l, hl⟩
      · rw [rootNode_divisorGenerators_eq_empty, rootNode_divisorGenerators_eq_empty, Set.image_empty, Set.image_empty]

end

end Desingularization.FunctorialResolution.LaurentCharts.RootNodes.CentreRoots

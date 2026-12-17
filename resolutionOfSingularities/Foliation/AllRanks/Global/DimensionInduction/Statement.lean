import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements
import Foliation.AllRanks.Global.EtaleSpreading.RelativeResolutionStatements

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def vanishingIndices {K : IntermediateField k E} {r' : ℕ} (G : Fin r' → K) (y : Subalgebra k K) :
    Finset (Fin r') :=
  Finset.univ.filter (fun i => G i ∈ nonUnits y)

noncomputable def restrictData {K : IntermediateField k E} {r' : ℕ} (G : Fin r' → K) (I : Finset (Fin r')) : Fin I.card → E :=
  fun j => ((G (I.equivFin.symm j : Fin r') : K) : E)

noncomputable def restrictRoots {r' : ℕ} (n : Fin r' → E) (I : Finset (Fin r')) : Fin I.card → E :=
  fun j => n (I.equivFin.symm j : Fin r')

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def pointsInClosure (ff : FrameData K F X π) : Set (AnalyticFrameLocus ff.model ff.β) := {w | w.pt.R ≤ ff.ξ}

def IsListedPieceOnModel (ff : FrameData K F X π) (W' V : Model k K) (La : DivisorList k K) : Prop :=
  IsNormalizedBlowupModel X π W' ∧ ff.ξ ∈ W' ∧ ff.IsFrameOpenIn W' V ∧ IsListedPiece ff V La ∧
    ∀ R' ∈ W', R' ≤ ff.ξ → R' ∈ V

def ExistsListedPiece : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π, ∃ (W' V : Model k K) (La : DivisorList k K), IsListedPieceOnModel K F X π ff W' V La

def ListedStructureUnion : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc₀ Kc₁ : Set (AnalyticFrameLocus ff.model ff.β)),
    ff.residualLocus.Nonempty → IsCompact Kc₀ → IsCompact Kc₁ →
    (∃ (W₀ V₀ : Model k K) (La₀ : DivisorList k K), IsListedStructure ff Kc₀ W₀ V₀ La₀) →
    (∃ (W₁ V₁ : Model k K) (La₁ : DivisorList k K), IsListedStructure ff Kc₁ W₁ V₁ La₁) →
    ∃ (W' V : Model k K) (La : DivisorList k K), IsListedStructure ff (Kc₀ ∪ Kc₁) W' V La

def BadLocusIsClosedFrame : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π,
    (∀ R ∈ ff.residualLocus, ∀ R' ∈ ff.Y, R' ≤ R → R' ∈ ff.residualLocus) ∧ ff.residualLocus ≠ ff.Y ∧ (∀ R ∈ ff.residualLocus, (1 : K) ∉ pullback X π R) ∧
    (ff.residualLocus.Nonempty → Statement.RationalCharts.IsFrame X π ff.model ff.β)

def AdaptedNeighborhoodExists : Prop :=
  FoliationSetting K F X π → ∀ (W : Model k K) (y : Subalgebra k K) {r' : ℕ} (G : Fin r' → K) (n : Fin r' → E) (m : ℕ)
    (fπ : K), IsNormalizedBlowupModel X π W → IsNormalVariety W → y ∈ W → pullback X π y = spanIn y {fπ} →
    IsStronglyVeryGood K F (Statement.mapToExtension K y) (toEFamily G) n m (fπ : E) →
    (∃ Vy : Model k K, IsOpenSubspace Vy W ∧ y ∈ Vy ∧ IsAdaptedToKummerRoots K F X π Vy n m) ∧
    (r' = 0 → IsAdaptedToKummerRoots K F X π {R | R ∈ W ∧ (1 : K) ∈ pullback X π R} n m)

def AdaptedNeighborhoodShrinks : Prop :=
  FoliationSetting K F X π → ∀ (W : Model k K) (y : Subalgebra k K) {r' : ℕ} (G : Fin r' → K) (n : Fin r' → E) (m : ℕ)
    (fπ : K) (Vy N : Model k K), IsNormalizedBlowupModel X π W → IsNormalVariety W → y ∈ W → pullback X π y = spanIn y {fπ} →
    IsStronglyVeryGood K F (Statement.mapToExtension K y) (toEFamily G) n m (fπ : E) →
    IsOpenSubspace Vy W → y ∈ Vy → IsAdaptedToKummerRoots K F X π Vy n m → IsOpenSubspace N W → y ∈ N → N ⊆ Vy →
    IsAdaptedToKummerRoots K F X π N n m

def AdaptedPointsHaveData : Prop :=
  FoliationSetting K F X π → ∀ (W : Model k K) (y : Subalgebra k K) {r' : ℕ} (G : Fin r' → K) (n : Fin r' → E) (m : ℕ)
    (fπ : K) (Vy : Model k K), IsNormalizedBlowupModel X π W → IsNormalVariety W → y ∈ W → pullback X π y = spanIn y {fπ} →
    IsStronglyVeryGood K F (Statement.mapToExtension K y) (toEFamily G) n m (fπ : E) →
    IsOpenSubspace Vy W → y ∈ Vy → IsAdaptedToKummerRoots K F X π Vy n m →
    ∀ y' ∈ Vy, ∃ fπ' : K, pullback X π y' = spanIn y' {fπ'} ∧
      IsStronglyVeryGood K F (Statement.mapToExtension K y') (restrictData G (vanishingIndices G y')) (restrictRoots n (vanishingIndices G y')) m (fπ' : E)

theorem adaptedNeighborhoodShrinks : AdaptedNeighborhoodShrinks K F X π := by
  intro _ W y r' G n m fπ Vy N _ _ _ _ _ _ _ hA _ _ hNV
  exact ⟨fun R hR => hA.1 R (hNV hR), fun R hR => hA.2.1 R (hNV hR), fun R hR => hA.2.2.1 R (hNV hR),
    fun i R₁ h₁ R₂ h₂ => hA.2.2.2 i R₁ (hNV h₁) R₂ (hNV h₂)⟩

def RelativeResolutionExistsAtFrame : Prop :=
  FoliationSetting K F X π → ∀ (W : Model k K) (β : IdealSheaf k K), Statement.RationalCharts.IsFrame X π W β →
  ∀ (w : AnalyticFrameLocus W β) {s : ℕ} (G : Fin s → K) (n : Fin s → E) (m : ℕ),
  ∀ (A : Subalgebra k K) (fπ : K), IsAffineChart A → spec A ⊆ W → (∃ c ∈ spec A, w.pt.HasCenter c) → fπ ∈ A →
    (∀ R ∈ spec A, pullback X π R = spanIn R {fπ}) → IsStronglyVeryGood K F (Statement.mapToExtension K w.pt.R) (toEFamily G) n m (fπ : E) →
  ∀ (Mon Sβ : Finset K), (∀ g ∈ Mon, g ∈ A ∧ IsUnitIn w.pt.R g) → (∀ b ∈ Sβ, b ∈ A) →
    (∀ R ∈ spec A, β R = spanIn R (Sβ : Set K)) →
  ∃ (ups : Fin s → K) (n' : Fin s → E), (∀ i, IsUnitIn w.pt.R (ups i) ∧ n' i ^ m = ((ups i * G i : K) : E)) ∧
  ∃ (W₁ : Model k K) (y₁ : Subalgebra k K) (R : Subalgebra k E) (r m₁ : ℕ) (x' : Fin r → E) (σ : Fin s → E)
    (M : Fin s → Fin r → ℤ) (G₁ : Fin (r + s) → K) (fπ₁ : K),
    IsFrameBlowupModel W β W₁ ∧ y₁ ∈ W₁ ∧ w.pt.HasCenter y₁ ∧ 0 < m₁ ∧

    Statement.mapToExtension K y₁ = R ⊓ K.toSubalgebra ∧ (∀ l, x' l ∈ R) ∧ (∀ i, σ i ∈ R) ∧

    (∀ i, σ i = n' i * ∏ l, x' l ^ (-(M i l))) ∧

    (∀ j, ((G₁ j : K) : E) = Fin.append (fun l => x' l ^ m₁) (fun i => σ i ^ m₁) j) ∧
    pullback X π y₁ = spanIn y₁ {fπ₁} ∧ IsStronglyVeryGood K F (Statement.mapToExtension K y₁) (toEFamily G₁) (Fin.append x' σ) m₁ (fπ₁ : E) ∧

    (∀ b ∈ Sβ, ∃ c ∈ R, ((b : K) : E) = (∏ l, x' l) * c) ∧

    ∀ g ∈ Mon, ∃ u ∈ R, u⁻¹ ∈ R ∧ ∃ e : Fin r → ℕ, ((g : K) : E) = u * ∏ l, x' l ^ e l

def ListedPieceOfEmptyBadLocus : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π, ff.residualLocus = ∅ → IsListedPieceOnModel K F X π ff ff.model ff.Vξ DivisorList.empty

def ListedStructureNearPoint : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π, ff.residualLocus.Nonempty →
    (∀ ff₁ : FrameData K F X π, IsFrameBlowupModel ff.model ff.β ff₁.model → ff₁.ξ ≤ ff.ξ → ff.IsOverResidualLocus ff₁.ξ →
      ∃ (W₂ V₂ : Model k K) (La₂ : DivisorList k K), IsListedPieceOnModel K F X π ff₁ W₂ V₂ La₂) →
    ∀ w ∈ pointsInClosure K F X π ff, ∃ N ∈ nhds w, IsCompact N ∧
      ∃ (W₂ V₂ : Model k K) (La₂ : DivisorList k K), IsListedStructure ff N W₂ V₂ La₂

def ListedPieceOfCompactCover : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π, ff.residualLocus.Nonempty →
    (∀ w ∈ pointsInClosure K F X π ff, ∃ N ∈ nhds w, IsCompact N ∧
      ∃ (W₂ V₂ : Model k K) (La₂ : DivisorList k K), IsListedStructure ff N W₂ V₂ La₂) →
    ∃ (W' V : Model k K) (La : DivisorList k K), IsListedPieceOnModel K F X π ff W' V La

def ListedStructureNearPointOfInputs : Prop :=
  RelativeResolutionExistsAtFrame K F X π → AdaptedNeighborhoodExists K F X π → EtaleSpreading.AdaptedNbhdPointsAreStrongVG K F X π → BadLocusIsClosedFrame K F X π → ListedPieceChangeOfFrame K F X π →
    ListedStructureNearPoint K F X π

def ListedPieceOfCompactCoverOfInputs : Prop :=
  ListedStructureUnion K F X π → ListedPieceExtendByZero K F X π → BadLocusIsClosedFrame K F X π → ListedPieceOfCompactCover K F X π

def ExistsListedPieceByDimensionInduction : Prop :=
  ListedPieceOfEmptyBadLocus K F X π → ListedStructureNearPoint K F X π → ListedPieceOfCompactCover K F X π → ExistsListedPiece K F X π

theorem listedPieceOfEmptyBadLocus (h5 : EmptyListIsListedPiece K F X π) : ListedPieceOfEmptyBadLocus K F X π := by
  intro hS ff hB
  have hVV : IsOpenSubspace ff.Vξ ff.Vξ := ⟨subset_rfl, ff.isOpenIn_adaptedNbhd.2⟩
  refine ⟨ff.isNormalizedBlowupModel, ff.hξ, ⟨fun hne => ?_, fun _ => ⟨rfl, hVV⟩⟩, h5 hS ff ff.Vξ hVV, ?_⟩
  · rw [hB] at hne; exact absurd hne Set.not_nonempty_empty
  · intro R' hR' hle
    by_contra hn
    have hmem : R' ∈ ff.residualLocus := ⟨⟨hR', hle⟩, hn⟩
    rw [hB] at hmem
    exact hmem

theorem adaptedNeighborhoodExists_of_pointForm (h : EtaleSpreading.AdaptedNbhdExists K F X π) : AdaptedNeighborhoodExists K F X π := by
  intro hS W y r' G n m fπ hM hV hy hfπ hvg
  obtain ⟨⟨V, hV1, hV2, hV3⟩, h0⟩ := h hS ⟨W, hM, hV, y, hy, r', G, m, n, fπ, hfπ, hvg⟩
  exact ⟨⟨V, hV1, hV2, hV3⟩, fun hr => (h0 hr).2.2⟩

theorem adaptedPointsHaveData_of_pointForm (h : EtaleSpreading.AdaptedNbhdPointsAreStrongVG K F X π) : AdaptedPointsHaveData K F X π := by
  intro hS W y r' G n m fπ Vy hM hV hy hfπ hvg hO hyV hA y' hy'
  obtain ⟨⟨fπ', hfπ'⟩, hall⟩ := h hS ⟨W, hM, hV, y, hy, r', G, m, n, fπ, hfπ, hvg⟩ Vy ⟨hO, hyV, hA⟩ y' hy'
  let e : Fin (vanishingIndices G y').card ↪ Fin r' :=
    (vanishingIndices G y').equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hr : ∀ i, i ∈ Set.range e ↔ G i ∈ nonUnits y' := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.1 ((vanishingIndices G y').equivFin.symm j).2).2
    · intro hi
      refine ⟨(vanishingIndices G y').equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, ?_⟩
      simp [e]
  exact ⟨fπ', hfπ', hall _ e hr fπ' hfπ'⟩

theorem badLocusIsClosedFrame_of_pointForm (h : EtaleSpreading.BoundaryLocusIsFrame K F X π) : BadLocusIsClosedFrame K F X π := by
  intro hS ff
  obtain ⟨-, hξB, hZ, hiff, hfr⟩ := h hS ff
  refine ⟨fun R hR R' hR' hle => ?_, fun hEq => hξB ?_, hZ, hfr⟩
  · refine (hiff R' hR'.1).2 ?_
    rintro ⟨-, h1⟩
    exact (h1 R hR.1.1 hle hR.1.2 hR.2).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  · rw [hEq]
    exact ⟨ff.hξ, le_rfl⟩

def RelativeResolutionAtFrameOfGlobal : Prop :=
  (∀ {s : ℕ} (AX : Fin s → Subalgebra k K), EtaleSpreading.RelativeResolutionExists K F AX π) → RelativeResolutionExistsAtFrame K F X π

def ExistsListedPiece' : Prop := ExistsListedPiece K F X π

end Foliation.AllRanks.Global.DimensionInduction

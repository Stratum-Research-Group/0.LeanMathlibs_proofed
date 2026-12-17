import Foliation.AllRanks.Global.JoinOfModels.OverlapLocalEquations
import Foliation.AllRanks.Global.JoinOfModels.GluingBlowupDomination
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions
import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceRestriction

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
  (F : Submodule K (Derivation k K K))

theorem isInvariant_congr {πW : IdealSheaf k K} {V : Model k K} {c c' : IdealSheaf k K}
    (h : InvariantIdeals.IsInvariantIdeal K F πW V c) (he : ∀ R ∈ V, c R = c' R) : InvariantIdeals.IsInvariantIdeal K F πW V c' := by
  obtain ⟨hc, hs⟩ := h
  refine ⟨fun R hR => by rw [← he R hR]; exact hc R hR, fun R hR => ?_⟩
  obtain ⟨N, hN, A', hA', hst⟩ := hs R hR
  refine ⟨N, hN, A', hA', ?_⟩
  have e : InvariantIdeals.sectionsOnPiece K c N.piece = InvariantIdeals.sectionsOnPiece K c' N.piece := by
    ext x
    simp only [InvariantIdeals.sectionsOnPiece, Set.mem_setOf_eq]
    constructor
    · rintro ⟨f, hf, hR', rfl⟩
      exact ⟨f, hf, fun R' hR'' => by rw [← he R' (N.spec_piece_subset hR'')]; exact hR' R' hR'', rfl⟩
    · rintro ⟨f, hf, hR', rfl⟩
      exact ⟨f, hf, fun R' hR'' => by rw [he R' (N.spec_piece_subset hR'')]; exact hR' R' hR'', rfl⟩
  rw [← e]
  exact hst

end

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
  (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem gluingIdealIsInvariant_of_cosupport (hPG : LocalGoodness.ListedPieceIsPreGood K F X π) (h7a : InvariantIdeals.InvertibleIdealInvariant.{u}) (h7b : InvariantIdeals.InvariantIdealSumMul.{u})
    (hBZ : FieldCriterion.CosuppInZOfCosuppOverBoundary K F X π) : GluingIdealIsInvariant K F X π := by
  intro hS ff hβ G hG hLa hLb ch hch
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have : IsAlgClosed E := hS.2.2.1
  have hK : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  obtain ⟨hna, hda, hnb, hdb, -, hpr, -⟩ := (admissibleGluingExponentsExist k K ff.model ff.β hW hβ G hG).2 ch hch
  obtain ⟨hJa, hJb, hSa, hSb, hLaOn, hLbOn, -⟩ := hG
  obtain ⟨-, hA, hB, -⟩ := hch
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJb.1
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup ff.model G.blowupIdealA) := (ChartProperties.normalVarietyProperties k).inter hSa hSb
  have hOW : LiesOver (G.pieceA ∩ G.pieceB) ff.model := fun R hR => hva.2.1.1 R (hOa.1 hR)
  rcases (G.pieceA ∩ G.pieceB).eq_empty_or_nonempty with h0 | hOne
  · rw [h0]
    exact ⟨fun R hR => by simp at hR, fun R hR => by simp at hR⟩
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hOa hOne
  have hVV : IsOpenSubspace (G.pieceA ∩ G.pieceB) (G.pieceA ∩ G.pieceB) := ⟨subset_rfl, hOa.2⟩
  have hLP : LocalGoodness.IsListedPiece ff (G.pieceA ∩ G.pieceB) G.listA.toDivList :=
    LocalGoodness.isListedPiece_restrict K F X π hS ff G.pieceA (G.pieceA ∩ G.pieceB) _ hLa ⟨Set.inter_subset_left, hOa.2⟩
  have hpre : InvariantIdeals.IsPreGood K F (pullback X π) (G.pieceA ∩ G.pieceB) := hPG hS ff _ _ hLP

  obtain ⟨J₀, hJ₀, -, hWJ, hWπ⟩ := ff.isNormalizedBlowupModel
  have hWX : LiesOver ff.model X := by
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ₀).2.1.1
  have hVX : LiesOver (G.pieceA ∩ G.pieceB) X := Seeing.over_trans hOW hWX
  have hπV : IsCoherentIdeal (G.pieceA ∩ G.pieceB) (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hX hVV hVX hπ).1
  have hπP : ∀ R ∈ G.pieceA ∩ G.pieceB, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hOW R hR
    obtain ⟨g, hg0, hg⟩ := hWπ R₀ hR₀
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hOv hR
    refine ⟨g, hg0, ?_⟩
    rw [← (ChartProperties.idealSheafAxioms k).pull_pull hX hW hWX hRl ⟨R₀, hR₀, hd⟩, (ChartProperties.idealSheafAxioms k).pull_at hW hR₀ hRl hd, hg,
      Seeing.spanIn_spanIn_of_le hd.1]
  have hset : InvariantIdeals.IsOpenInVarietyWithInvertibleBoundary K (G.pieceA ∩ G.pieceB) (pullback X π) (G.pieceA ∩ G.pieceB) := ⟨hOv, hπV, hπP, hVV⟩
  have hloc : ∀ R ∈ G.pieceA ∩ G.pieceB, IsLocalSubalgebra R := fun R hR => Seeing.isLocalSubalgebra_of_mem_isVariety hOv hR

  have atom : ∀ J : IdealSheaf k K, IsFrameSupportedIdeal ff.model ff.β J → (∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model J) R) →
      IsCoherentIdeal ff.model J ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model J) := by
    intro J hJ hP
    have hpi := (ChartProperties.idealSheafAxioms k).pull_idl hW hVV hOW hJ.1
    have hZ : IsCosupportedIn (G.pieceA ∩ G.pieceB) (pullback ff.model J) (pullback X π) :=
      hBZ hS ff _ _ hLP.1.1 hpi.1 (hpi.2.1 _ hJ.2)
    refine ⟨hJ.1, h7a k E K hK F _ (pullback X π) _ _ hset hpre hpi.1 hZ (fun R hR => ?_)⟩
    obtain ⟨g, hg⟩ := hP R hR
    refine ⟨g, ?_, hg⟩
    rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hpi.1 hR
    have hf : f ∈ spanIn R {(0 : K)} := by
      rw [← hg, hT]; exact Submodule.subset_span hfT
    unfold spanIn at hf
    rw [Submodule.span_singleton_eq_bot.2 rfl] at hf
    exact hf0 hf

  have mul : ∀ I J : IdealSheaf k K,
      (IsCoherentIdeal ff.model I ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model I)) →
      (IsCoherentIdeal ff.model J ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model J)) →
      IsCoherentIdeal ff.model (mulIdeal I J) ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model (mulIdeal I J)) := by
    rintro I J ⟨hI, hIi⟩ ⟨hJ, hJi⟩
    have hpI := ((ChartProperties.idealSheafAxioms k).pull_idl hW hVV hOW hI).1
    have hpJ := ((ChartProperties.idealSheafAxioms k).pull_idl hW hVV hOW hJ).1
    refine ⟨((ChartProperties.idealSheafAxioms k).ops hI hJ).1, isInvariant_congr K F
      (h7b k E K hK F _ (pullback X π) _ _ _ hset hpre hpI hpJ hIi hJi).2 (fun R hR => ?_)⟩
    exact (((ChartProperties.idealSheafAxioms k).pull_ops (I := I) (J := J) hW (hloc R hR) (hOW R hR)).1).symm
  have add : ∀ I J : IdealSheaf k K,
      (IsCoherentIdeal ff.model I ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model I)) →
      (IsCoherentIdeal ff.model J ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model J)) →
      IsCoherentIdeal ff.model (addIdeal I J) ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model (addIdeal I J)) := by
    rintro I J ⟨hI, hIi⟩ ⟨hJ, hJi⟩
    have hpI := ((ChartProperties.idealSheafAxioms k).pull_idl hW hVV hOW hI).1
    have hpJ := ((ChartProperties.idealSheafAxioms k).pull_idl hW hVV hOW hJ).1
    refine ⟨((ChartProperties.idealSheafAxioms k).ops hI hJ).2.1, isInvariant_congr K F
      (h7b k E K hK F _ (pullback X π) _ _ _ hset hpre hpI hpJ hIi hJi).1 (fun R hR => ?_)⟩
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := I) (J := J) hW (hloc R hR) (hOW R hR)).2.1]
    rfl
  have hOneB : IsFrameSupportedIdeal ff.model ff.β oneIdeal := by
    refine ⟨((ChartProperties.idealSheafAxioms k).ops hβ hβ).2.2.2.2, fun R hR f hf => ?_⟩
    have hfR : f ∈ R := ((ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self hW) hβ hR).1 hf
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
  have prod : ∀ l : List (IdealSheaf k K),
      (∀ I ∈ l, IsCoherentIdeal ff.model I ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model I)) →
      IsCoherentIdeal ff.model (idealListProd l) ∧ InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model (idealListProd l)) := by
    intro l
    induction l with
    | nil => exact fun _ => atom oneIdeal hOneB (fun R hR => principal_pull_oneIdeal (hOW R hR))
    | cons a l ih =>
      intro h
      exact mul a (idealListProd l) (h a (List.mem_cons_self ..)) (ih fun I hI => h I (List.mem_cons_of_mem _ hI))

  have pd : ∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model (G.numeratorA ch)) R ∧ IsPrincipalAt (pullback ff.model (G.denominatorA ch)) R ∧
      IsPrincipalAt (pullback ff.model (G.numeratorB ch)) R ∧ IsPrincipalAt (pullback ff.model (G.denominatorB ch)) R := fun R hR => hpr R (Or.inl hR.1)
  have sum : ∀ Y d n : IdealSheaf k K, IsFrameSupportedIdeal ff.model ff.β Y → IsFrameSupportedIdeal ff.model ff.β d → IsFrameSupportedIdeal ff.model ff.β n →
      (∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model Y) R) → (∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model d) R) →
      (∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model n) R) →
      IsCoherentIdeal ff.model (addIdeal (mulIdeal (powIdeal Y ch.gluingExponent) d) n) ∧
        InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model (addIdeal (mulIdeal (powIdeal Y ch.gluingExponent) d) n)) := by
    intro Y d n hY hd hn pY pdd pn
    refine add _ _ (atom _ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hY _) hd) (fun R hR => ?_)) (atom n hn pn)
    obtain ⟨R₀, hR₀, hd₀⟩ := hOW R hR
    exact principal_pull_mulIdeal_of_dominates hW hR₀ (hloc R hR) hd₀ (principal_pull_powIdeal_of_dominates hW hR₀ (hloc R hR) hd₀ (pY R hR) _)
      (pdd R hR)
  have pJa : ∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model G.blowupIdealA) R := fun R hR => hva.2.2.1 R (hSa.1 hR.1)
  have pJb : ∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model G.blowupIdealB) R := fun R hR => hvb.2.2.1 R (hSb.1 hR.2)
  have pA : ∀ i, ∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model (G.closureIdealA ch i)) R := fun i R hR => by
    have hRa : R ∈ normalizedBlowup ff.model G.blowupIdealA := hSa.1 hR.1
    have hSav : IsNormalVariety G.pieceA := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hSa ⟨R, hR.1⟩
    unfold IsPrincipalAt
    rw [(hA i).2 R hRa]
    obtain ⟨a, ha⟩ := hva.2.2.1 R hRa
    obtain ⟨c, hc⟩ := ((hLaOn i).2.2.1 R hR.1).1
    refine ⟨a ^ ch.closureExponent * c, FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow ha ch.closureExponent) ?_⟩
    rw [closeUp_apply_of_mem hSav (hLaOn i).1 hR.1]
    exact hc
  have pB : ∀ i, ∀ R ∈ G.pieceA ∩ G.pieceB, IsPrincipalAt (pullback ff.model (G.closureIdealB ch i)) R := fun i R hR => by
    have hRb : R ∈ normalizedBlowup ff.model G.blowupIdealB := hSb.1 hR.2
    have hSbv : IsNormalVariety G.pieceB := (ChartProperties.normalVarietyProperties k).openVar K _ _ hvb.1 hSb ⟨R, hR.2⟩
    unfold IsPrincipalAt
    rw [(hB i).2 R hRb]
    obtain ⟨a, ha⟩ := hvb.2.2.1 R hRb
    obtain ⟨c, hc⟩ := ((hLbOn i).2.2.1 R hR.2).1
    refine ⟨a ^ ch.closureExponent * c, FrameOfVariety.mulIdeal_eq_spanIn_mul (IdealExtension.powIdeal_eq_spanIn_pow ha ch.closureExponent) ?_⟩
    rw [closeUp_apply_of_mem hSbv (hLbOn i).1 hR.2]
    exact hc
  refine (prod _ (fun I hI => ?_)).2
  rcases (mem_factors_gluingIdeal_iff G ch I).1 hI with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact sum _ _ _ hJa hda hna pJa (fun R hR => (pd R hR).2.1) (fun R hR => (pd R hR).1)
  · exact sum _ _ _ hJb hdb hnb pJb (fun R hR => (pd R hR).2.2.2) (fun R hR => (pd R hR).2.2.1)
  · exact atom _ hna (fun R hR => (pd R hR).1)
  · exact atom _ hda (fun R hR => (pd R hR).2.1)
  · exact atom _ hnb (fun R hR => (pd R hR).2.2.1)
  · exact atom _ hdb (fun R hR => (pd R hR).2.2.2)
  · exact sum _ _ _ (hA i).1 hda hna (pA i) (fun R hR => (pd R hR).2.1) (fun R hR => (pd R hR).1)
  · exact sum _ _ _ (hB i).1 hdb hnb (pB i) (fun R hR => (pd R hR).2.2.2) (fun R hR => (pd R hR).2.2.1)

end

end

end Foliation.AllRanks.Global.JoinOfModels

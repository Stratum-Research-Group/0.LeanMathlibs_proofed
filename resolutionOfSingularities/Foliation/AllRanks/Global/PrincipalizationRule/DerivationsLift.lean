import Foliation.AllRanks.Global.PrincipalizationRule.KollarPrincipalization
import Foliation.EquivariantResolution.ResolutionRuleEquivariant

open AlgebraicGeometry CategoryTheory Hironaka Foliation.Statement

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem liftsAlong_kollarMarkedSeq (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (θ : SchemeDerivation k X p)
    (hθ : θ.Preserves I) : EquivariantResolution.LiftsAlongBlowupSeq (kollarMarkedSeq k X p I hI).toBlowupSeq p θ :=
  EquivariantResolution.maxOrderReductionLiftsEveryStage_of_divisorReductionLiftsOfLowerMaxOrder_orderReductionLiftsOfDivisorReduction_maxOrderReductionLiftsOfOrderReduction EquivariantResolution.divisorReductionLiftsOfLowerMaxOrder EquivariantResolution.orderReductionLiftsOfDivisorReduction EquivariantResolution.maxOrderReductionLiftsOfOrderReduction
    blowupRestrictsToClosedSubscheme (schemeDim X) (markedTripleOf k X p I [])
    (markedTripleOf_valid k X p I (effectiveCartierNoComponent X I hI) [] (isSNCPosition_nil p))
    le_rfl θ hθ (fun D hD => by cases hD)

theorem isLift_congr_morphism {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {q : Y ⟶ Spec (CommRingCat.of k)} {π π' : Y ⟶ X} (θ' : SchemeDerivation k Y q)
    (θ : SchemeDerivation k X p) (h : π = π') (hl : θ'.IsLift π θ) : θ'.IsLift π' θ := by
  subst h
  exact hl

theorem isLift_structMap_of_liftsAlong {k : Type u} [Field k] {X : Scheme.{u}} (s : BlowupSeq X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p)
    (θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (s.structMap i ≫ p))
    (h0 : (θs 0).IsLift s.isoZero.hom θ)
    (hs : ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧
      (θs (i + 1)).IsLift (s.blowupMap i) (θs i)) :
    ∀ i, i ≤ s.length → (θs i).IsLift (s.structMap i) θ := by
  intro i
  induction i with
  | zero =>
      intro _
      have h1 : s.tower.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.tower.obj (Opposite.op 0)) :=
        s.tower.map_id (Opposite.op 0)
      have h : s.isoZero.hom = s.structMap 0 := by
        show s.isoZero.hom = s.tower.map (homOfLE (Nat.zero_le 0)).op ≫ s.isoZero.hom
        rw [h1, Category.id_comp]
      exact isLift_congr_morphism _ _ h h0
  | succ n ih =>
      intro hn
      have h : s.blowupMap n ≫ s.structMap n = s.structMap (n + 1) := s.structMap_down (Nat.le_succ n)
      exact isLift_congr_morphism _ _ h (EquivariantResolution.derivationLiftComp k _ _ _ _ _ _ _ _ θ (θs n) (θs (n + 1))
        (ih (Nat.le_of_succ_le hn)) (hs n hn).2)

theorem kollarPrincipalizationRule_derivationLifts : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (θ : SchemeDerivation k X p),
    θ.Preserves I → (kollarPrincipalizationRule k X p I hI).DerivationLifts θ := by
  intro k _ _ X p _ _ _ I hI θ hθ
  obtain ⟨θs, h0, hs⟩ := liftsAlong_kollarMarkedSeq k X p I hI θ hθ
  have hpres := EquivariantResolution.liftsPreserveMarkedIdealAndBoundary k X p I 1 []
    (AlgorithmRules.bodySeq (kollarRules blowupRestrictsToClosedSubscheme) k X p I []) θ θs hθ
    (fun D hD => by cases hD) h0 hs
  refine ⟨θs (kollarMarkedSeq k X p I hI).toBlowupSeq.length,
    isLift_structMap_of_liftsAlong _ p θ θs h0 hs _ le_rfl, fun D hD => ?_⟩
  have hD' : D ∈ (kollarMarkedSeq k X p I hI).finalBoundary := (List.mem_filter.1 hD).1
  exact (hpres _ le_rfl).2 D hD'

end Foliation.AllRanks.Global.PrincipalizationRule

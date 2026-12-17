import Mathlib
import ResolutionCharZero.Blowup.SeqRel
import ResolutionCharZero.Blowup.Sequence
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Charts.ControlledTransform
import ResolutionCharZero.Derivations.BlowupDerivEstimate
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Derivations.SmoothDerivBaseChange
import ResolutionCharZero.Descent.StrictPullbackCriterion
import Foliation.Compat.Blowups.IdealSheafData
import ResolutionCharZero.MaximalContact.BalancedInvariant
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.OrderReduction.CoSupportStep
import ResolutionCharZero.Principalization.OrderReduction.CompareSeq
import ResolutionCharZero.Principalization.OrderReduction.CorrectnessGeomInputs
import ResolutionCharZero.Principalization.OrderReduction.LiftCongruenceGlobal
import ResolutionCharZero.Principalization.OrderReduction.MaxContactChain
import ResolutionCharZero.Principalization.RadicalCenter
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Principalization.Seq.IsoInvariant
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import ResolutionCharZero.Principalization.Seq.SeqBookkeeping
import ResolutionCharZero.Principalization.Seq.SeqLevels
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace CorrectnessProofs

theorem lifting : LiftCongruence.{u} := liftCongruence

theorem smoothCenterRadical : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  radicalCenterProp

theorem isLocallyNoetherian_obj : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (s : T.Seq) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.obj i) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hT s i hi
  infer_instance

theorem dBalanced_comap : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    IsDBalanced T.base T.structMap T.ideal T.mult →
    IsDBalanced T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ hbal
  subst hq
  have : AlgebraicGeometry.Smooth T.structMap := hT.smooth
  refine isDBalanced_of_pow_le T.base (f ≫ T.structMap) ?_
  intro i hi
  rw [derivIdealSheafIter_comap T.base T.structMap f i T.ideal,
    ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
  exact Scheme.IdealSheafData.comap_mono f (IsDBalanced.pow_le T.base T.structMap hbal hi)

theorem maxContactControlledStep : MaxContactControlledStep.{u} := by
  intro k _ _ X X₁ p _ _ π Z E hZ hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = controlledTransform π Z A μ hπ hA :=
    eq_controlledTransform π Z A μ hπ hA A₁ hA₁
  have key := comap_derivIdealSheafIter_le_exceptionalIdeal_pow_mul k p π Z E hZ hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [maxContactIdeal_eq]
  rw [hct]
  exact key

theorem maxContactControlledChain : MaxContactControlledChain.{u} :=
  maxContactControlledChain_of_step maxContactControlledStep

theorem mem_coSupport_of_mem_coSupport_ideal :
    ∀ (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.obj i),
      x ∈ coSupport (s.ideal i) T.mult →
      (s.structMap i).base x ∈ coSupport T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.ideal_zero, coSupport_comap_iso] at hx
      rw [BlowupSeq.structMap_zero]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.blowupMap n).base x ∈ coSupport (s.ideal n) T.mult :=
        Correctness.coSupport_subset_preimage_coSupport (s.blowupMap n) (s.center n)
          (s.isBlowup_blowupMap n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.ideal_succ n hn') (s.center_order n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [MarkedBlowupSeq.structMap_succ_apply]
      exact h2

theorem center_mem_coSupport : ∀ (T : MarkedTriple.{u}), T.Valid → ∀ (s : T.Seq) (i : ℕ),
    i < s.length → ∀ x : ↥(s.obj i),
      x ∈ (((s.center i).support : Set ↥(s.obj i))) →
      (s.structMap i).base x ∈ coSupport T.ideal T.mult := by
  intro T hT s i hi x hx
  exact mem_coSupport_of_mem_coSupport_ideal T s i (le_of_lt hi) x (s.center_order i hi hx)

theorem isStrictPullbackSeq : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : BlowupSeq X')
    (s : BlowupSeq X), IsPullbackSeq φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.obj i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.obj i))),
      (s.structMap i).base x ∈ Set.range φ.base) →
    IsStrictPullbackSeq φ s' s := by
  intro X' X φ s' s hpb hne hran
  exact hpb.isStrictPullbackSeq (centerNonempty_comap_of_range φ s hne hran)

end CorrectnessProofs

end Hironaka

end

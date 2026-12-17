import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import ResolutionCharZero.Blowup.Sequence
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Charts.ControlledTransform
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Derivations.CenterOrderCompare
import ResolutionCharZero.Derivations.ControlledTransformOrderBound
import ResolutionCharZero.Derivations.IdealSheafOrder
import ResolutionCharZero.Derivations.OrderComap
import ResolutionCharZero.Descent.PullbackSeqEquiv
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.MarkedOrderReduction.MarkedOrderEndResults
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackCases
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackCompare
import ResolutionCharZero.Principalization.MarkedOrderReduction.PullbackComparisonData
import ResolutionCharZero.Principalization.Monomial.MonomialKey
import ResolutionCharZero.Principalization.Seq.BlowupData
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

namespace DivisorRedEmpty

private theorem coSupport_step {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p I m E) (hm : 1 ≤ m)
    (hsm : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (MarkedBlowupSeq.stageMap s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (i : ℕ) (hi : i < s.length) (z : s.obj (i + 1))
    (hz : z ∈ coSupport (s.ideal (i + 1)) m) :
    (s.blowupMap i) z ∈ coSupport (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := hsm i hi.le
  have := hno (i + 1) hi
  have hsnc : HasSNCWith (MarkedBlowupSeq.stageMap s i) (s.center i) (s.boundary i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact s.center_snc i hi
  have hord : (↑(s.center i).support : Set (s.obj i)) ⊆ coSupport (s.ideal i) n :=
    (s.center_order i hi).trans
      (coSupport_subset_coSupport_of_le (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    le_pow_of_hasSNCWith (MarkedBlowupSeq.stageMap s i) (s.center i) (s.ideal i)
      (s.boundary i) hsnc n hord
  have hpb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.blowupMap i) (s.center i) := s.isBlowup_blowupMap i hi
  have key := coSupport_controlledTransform_subset_preimage k
      (MarkedBlowupSeq.stageMap s i) (s.blowupMap i) (s.center i) (s.boundary i) hsnc hpb
      (s.ideal i) n hI
  have hmul : Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i) ^ n *
      (Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.blowupMap i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.ideal_succ i hi
  have heq := eq_controlledTransform (s.blowupMap i) (s.center i) (s.ideal i) n hpb hI
      (Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ coSupport
      (Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [mem_coSupport_iff] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (add_orderAt_le_orderAt_mul (Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem mem_coSupport_structMap {T : MarkedTriple.{u}} (hV : T.Valid) (s : T.Seq) :
    ∀ i, i ≤ s.length → ∀ z : s.obj i,
      z ∈ coSupport (s.ideal i) T.mult → (s.structMap i) z ∈ coSupport T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [markedSeq_ideal_zero s, MarkedBlowupSeq.structMap_zero s, coSupport_comap_iso] at hz
      rw [MarkedBlowupSeq.structMap_zero s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [MarkedBlowupSeq.structMap_succ_apply]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact coSupport_step s hV.one_le_mult
        (fun j hj => MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hV s j hj)
        (fun j hj => MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem centers_dead_of_preimage_coSupport_empty
    {T : MarkedTriple.{u}} (hV : T.Valid) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' coSupport T.ideal T.mult) = ∅) (s : T.Seq) :
    ∀ i < s.length, ∀ z : s.obj i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.structMap i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.obj i)) := hz
  have hzc : z ∈ coSupport (s.ideal i) T.mult := s.center_order i hi hz'
  have himg := mem_coSupport_structMap hV s i hi.le z hzc
  rw [← hy] at himg
  have hmem : y ∈ (⇑h ⁻¹' coSupport T.ideal T.mult) := himg
  rw [hempty] at hmem
  simp at hmem

theorem isPullbackSeq_of_preimage_coSupport_empty
    {T : MarkedTriple.{u}} (hV : T.Valid) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' coSupport T.ideal T.mult) = ∅) (s : T.Seq)
    (B' : BlowupSeq Y) (hB' : B'.length = 0) :
    IsPullbackSeq h B' s.toBlowupSeq := by
  have hdead := centers_dead_of_preimage_coSupport_empty hV h hempty s
  refine (PullbackComparison.ofData
      (PullbackComparison.ofDead h (BlowupData.ofSeq s.toBlowupSeq) ?_
        (BlowupData.ofSeq B') ?_)).isPullbackSeq
  · intro i hi z hz y
    rw [BlowupData.ofSeq_proj]
    exact hdead i hi z hz y
  · exact hB'

theorem divisorFamily_trivial_of_coSupport_empty
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (L : Principalization.{u}) (j : ℕ) (T : MarkedTriple.{u})
    (hV : T.Valid) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.structMap = q) (E' : List Y.IdealSheafData)
    (_hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid)
    (_hne : (coSupport T.ideal T.mult).Nonempty)
    (hempty : coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅)
    (B' : BlowupSeq Y) (hB' : B'.length = 0) :
    IsPullbackSeq h B' ((kollarRules hres).divisorFamily L j T).toBlowupSeq := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' coSupport T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ coSupport (T.ideal.comap h) T.mult := by
      rw [coSupport_comap T.base T.structMap h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ coSupport ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact isPullbackSeq_of_preimage_coSupport_empty hV h (Set.subset_empty_iff.mp hsub)
    ((kollarRules hres).divisorFamily L j T) B' hB'

end DivisorRedEmpty

end Hironaka

end

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GenerationUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpens
open AlgebraicGeometry CategoryTheory

universe u

section

variable {X W : Scheme.{u}} {π : W ⟶ X} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {O : X.Opens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_weightSpace (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {V : W.Opens} {d : ℤ} {u v : Γ(W, V)} (hu : u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V d)
    (huv : u * v = 1) : v ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V (-d) := by
  intro U hU h1 h2
  obtain ⟨s, hs, es⟩ := hu U hU h1 h2
  obtain ⟨t, ht⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective H h1).2 (W.presheaf.map (homOfLE h2).op v)
  have hst : s * t = 1 := by
    apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective H h1).1
    rw [map_mul, map_one, es, ht, ← map_mul, huv, map_one]
  exact ⟨t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_of_mem_of_mul_eq_one (g.wt U) (H.grading_ok.2.2.1 U hU).1 (H.grading_ok.2.2.1 U hU).2 hs hst, ht⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.affineBasicOpen_mem_gradedOpens (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {V : W.affineOpens} (hV : V ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O) {d : ℤ} {c : Γ(W, V.1)}
    (hc : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V.1 d) : W.affineBasicOpen c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O := by
  obtain ⟨⟨U0, hU0, l0⟩, hcov, hspan⟩ := hV
  refine ⟨⟨U0, hU0, (W.basicOpen_le c).trans l0⟩, ?_, ?_⟩
  · intro x hx hxO
    obtain ⟨U, hU, h1, h2, hxU⟩ := hcov x (W.basicOpen_le c hx) hxO
    obtain ⟨s, hs, es⟩ := hc U hU h1 h2
    have hpre : π ⁻¹ᵁ (X.affineBasicOpen s).1 = π ⁻¹ᵁ U.1 ⊓ W.basicOpen c := by
      show π ⁻¹ᵁ X.basicOpen s = _
      rw [Scheme.preimage_basicOpen, es, Scheme.basicOpen_res]
    refine ⟨X.affineBasicOpen s, H.grading_ok.2.2.2.2 U hU d s hs, (X.basicOpen_le s).trans h1, ?_, ?_⟩
    · rw [hpre]; exact inf_le_right
    · rw [hpre]; exact ⟨hxU, hx⟩
  · show ∀ y : Γ(W, W.basicOpen c), y ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O (W.basicOpen c) m
    intro y
    have hloc := V.2.isLocalization_basicOpen c
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers c) y
    set r := W.presheaf.map (homOfLE (W.basicOpen_le c)).op with hr
    have hu : IsUnit (r.hom c) := IsLocalization.Away.algebraMap_isUnit c
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hwm : w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O (W.basicOpen c) (-d) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_weightSpace H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace _ hc) hw
    have hy : y = r.hom x * w ^ n := by
      have hxy' : y * r.hom c ^ n = r.hom x := by
        rw [map_pow] at hxy; exact hxy
      rw [← hxy', mul_assoc, ← mul_pow, hw, one_pow, mul_one]
    rw [hy]
    refine AddSubgroup.iSup_induction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V.1)
      (C := fun x => r.hom x * w ^ n ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O (W.basicOpen c) m) (hspan x) ?_ ?_ ?_
    · intro m z hz
      have h1 : r.hom z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O (W.basicOpen c) m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace _ hz
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_gradedMonoid H (W.basicOpen c)
      have h2 : w ^ n ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O (W.basicOpen c) (n • (-d)) := SetLike.pow_mem_graded n hwm
      exact AddSubgroup.mem_iSup_of_mem _ (SetLike.mul_mem_graded h1 h2)
    · simp
    · intro a b ha hb
      rw [map_add, add_mul]; exact add_mem ha hb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpanSubring (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) (V : W.Opens) : Subring Γ(W, V) where
  carrier := ((⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V m : AddSubgroup Γ(W, V)) : Set Γ(W, V))
  add_mem' := fun ha hb => add_mem (SetLike.mem_coe.mp ha) (SetLike.mem_coe.mp hb)
  zero_mem' := zero_mem (⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V m)
  neg_mem' := fun ha => neg_mem (SetLike.mem_coe.mp ha)
  one_mem' := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_gradedMonoid H V
    exact AddSubgroup.mem_iSup_of_mem (0 : ℤ) SetLike.GradedOne.one_mem
  mul_mem' := by
    intro a b ha hb
    rw [SetLike.mem_coe] at ha hb ⊢
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_gradedMonoid H V
    refine AddSubgroup.iSup_induction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V) (C := fun a => a * b ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V m) ha ?_ ?_ ?_
    · intro i x hx
      refine AddSubgroup.iSup_induction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V) (C := fun b => x * b ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V m) hb ?_ ?_ ?_
      · intro j y hy
        exact AddSubgroup.mem_iSup_of_mem _ (SetLike.mul_mem_graded hx hy)
      · simp
      · intro y z hy hz; rw [mul_add]; exact add_mem hy hz
    · simp
    · intro y z hy hz; rw [add_mul]; exact add_mem hy hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpan {V1 V2 : W.Opens} (h : V2 ≤ V1) {c : Γ(W, V1)} (hc : c ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V1 m) :
    W.presheaf.map (homOfLE h).op c ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V2 m := by
  refine AddSubgroup.iSup_induction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V1)
    (C := fun c => W.presheaf.map (homOfLE h).op c ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V2 m) hc ?_ ?_ ?_
  · intro i x hx; exact AddSubgroup.mem_iSup_of_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace h hx)
  · simp
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_inf_mem_gradedOpens (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {V1 V2 : W.affineOpens} (h1 : V1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O) (h2 : V2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O)
    {U : X.affineOpens} (hU : U ∈ g.St) (l1 : V1.1 ≤ π ⁻¹ᵁ U.1) (l2 : V2.1 ≤ π ⁻¹ᵁ U.1) :
    ∃ V ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O, V.1 = V1.1 ⊓ V2.1 := by
  have := H.isSeparated
  obtain ⟨haff, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inf_generated_by_restrictions π U.2 V1.2 V2.2 l1 l2
  refine ⟨⟨V1.1 ⊓ V2.1, haff⟩, ⟨⟨U, hU, inf_le_left.trans l1⟩, ?_, ?_⟩, rfl⟩
  · intro x hx hxO
    obtain ⟨U1, hU1, o1, p1, x1⟩ := h1.2.1 x hx.1 hxO
    obtain ⟨U2, hU2, o2, p2, x2⟩ := h2.2.1 x hx.2 hxO
    obtain ⟨U3, hU3, x3, q1, q2⟩ := H.grading_ok.2.1 U1 hU1 U2 hU2 (π x) x1 x2
    exact ⟨U3, hU3, q1.trans o1, le_inf ((π.preimage_mono q1).trans p1) ((π.preimage_mono q2).trans p2), x3⟩
  · intro c
    have hle : Subring.closure (Set.range (W.presheaf.map (homOfLE (inf_le_left : V1.1 ⊓ V2.1 ≤ V1.1)).op).hom ∪
        Set.range (W.presheaf.map (homOfLE (inf_le_right : V1.1 ⊓ V2.1 ≤ V2.1)).op).hom) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpanSubring H _ := by
      rw [Subring.closure_le]
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpan _ (h1.2.2 z)
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpan _ (h2.2.2 z)
    exact hle (hgen c)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading_ok (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) (hcov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpensCover π g O) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading π g O).IsGradedCover := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨U, hU, hx⟩ := H.grading_ok.1 (π x)
    obtain ⟨V, hV, hxV, -⟩ := hcov U hU x hx
    exact ⟨V, hV, hxV⟩
  · intro V1 hV1 V2 hV2 x hx1 hx2
    obtain ⟨U1, hU1, l1⟩ := hV1.1
    obtain ⟨U2, hU2, l2⟩ := hV2.1
    obtain ⟨U3, hU3, hx3, h31, h32⟩ := H.grading_ok.2.1 U1 hU1 U2 hU2 (π x) (l1 hx1) (l2 hx2)
    obtain ⟨V3, hV3, hxV3, l3⟩ := hcov U3 hU3 x hx3
    obtain ⟨A, hA, eA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_inf_mem_gradedOpens H hV1 hV3 hU1 l1 (l3.trans (π.preimage_mono h31))
    obtain ⟨B, hB, eB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_inf_mem_gradedOpens H hV2 hV3 hU2 l2 (l3.trans (π.preimage_mono h32))
    obtain ⟨C, hC, eC⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_inf_mem_gradedOpens H hA hB hU3 (by rw [eA]; exact inf_le_right.trans l3)
      (by rw [eB]; exact inf_le_right.trans l3)
    refine ⟨C, hC, ?_, ?_, ?_⟩
    · rw [eC, eA, eB]; exact ⟨⟨hx1, hxV3⟩, ⟨hx2, hxV3⟩⟩
    · rw [eC, eA]; exact inf_le_left.trans inf_le_left
    · rw [eC, eB]; exact inf_le_right.trans inf_le_left
  · intro V hV
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_isInternal H hV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_gradedMonoid H V.1⟩
  · intro U hU V hV h l s hs
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace h hs
  · intro U hU l s hs
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.affineBasicOpen_mem_gradedOpens H hU hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading_isHom (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) (hcov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpensCover π g O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading π g O) π := by
  refine ⟨fun y => ?_, fun U hU U' hU' h l s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pullback_mem_weightSpace H hU h hs⟩
  obtain ⟨U, hU, hy⟩ := H.grading_ok.1 (π y)
  obtain ⟨V, hV, hyV, l⟩ := hcov U hU y hy
  exact ⟨V, hV, U, hU, hyV, l⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpens

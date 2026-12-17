import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.Curves.Local.Uniformization.DescentRequirements
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting

universe u

namespace Foliation.Curves.LocalToGlobal

open Foliation.Curves.LocalToGlobal StrictHenselianSetting

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Foliation.Curves.Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem mem_functionField_of_mem_localRing_of_isStandardRings (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.localRing) : h ∈ S.functionField := by
  have : h ∈ (S.localRing : Set E) := hh
  rw [hS.localRing_eq] at this
  obtain ⟨a, b, -, rfl⟩ := this
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem mem_strictHenselization_of_mem_localRing_of_isStandardRings (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.localRing) : h ∈ S.strictHenselization := by
  apply hS.kummerNormalization_le
  have : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    exact ⟨(IntermediateField.adjoin S.functionField _).algebraMap_mem ⟨h, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_functionField_of_mem_localRing_of_isStandardRings hS hh⟩,
      (isIntegral_algebraMap : IsIntegral S.localRing (algebraMap S.localRing E ⟨h, hh⟩))⟩
  exact this

theorem residueCoordLift_mem_liftField (p : S.CoordIndex) : S.residueCoordLift p ∈ S.liftField :=
  IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩

theorem mem_liftFieldAlgClosure_of_mem_liftField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {h : E} (hh : h ∈ S.liftField) : h ∈ S.liftFieldAlgClosure :=
  ⟨Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_strictHenselization_of_mem_localRing_of_isStandardRings hS (h1.1 hh), (isAlgebraic_algebraMap (⟨h, hh⟩ : S.liftField) : IsAlgebraic S.liftField (algebraMap S.liftField E ⟨h, hh⟩))⟩

theorem mem_functionField_of_mem_liftField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {h : E} (hh : h ∈ S.liftField) : h ∈ S.functionField :=
  Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_functionField_of_mem_localRing_of_isStandardRings hS (h1.1 hh)

theorem residueEvalInv_residueCoord_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (p : S.CoordIndex) : S.residueEvalInv (S.residueCoord p) = S.residueCoordLift p := by
  have hO : S.residueCoordLift p ∈ S.localRing := h1.1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField p)
  rw [← hS.residueMap_residueCoordLift p, ← hS.residueEval_eq_residueMap _ hO]
  exact up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField p))

theorem residueCoord_mem_residueField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (p : S.CoordIndex) : S.residueCoord p ∈ S.residueField := by
  rw [← hS.residueMap_residueCoordLift p]; exact hS.residueMap_mem _ (h1.1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField p))

theorem mem_algClosureInCompletion_of_mem_residueField {a : Ω} (ha : a ∈ S.residueField) : a ∈ algClosureInCompletion S.residueField :=
  Foliation.Curves.Local.Derivations.le_relAlgClosure S.residueField ha

theorem lowerTowerField_le_residueField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) : S.lowerTowerField j ≤ S.residueField := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, -, rfl⟩)
  · exact hS.frame_standard.2.valueCoord_mem i
  · exact hS.frame_standard.2.residueCoord_mem i
  · exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoord_mem_residueField_of_isStandardRings hS h1 (.inr (.inr p))

theorem mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) {a : Ω} (ha : a ∈ S.lowerTowerField j) : a ∈ algClosureInCompletion S.residueField :=
  Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerField_le_residueField_of_isStandardRings hS h1 j ha)

theorem lowerTowerFieldLift_le_functionField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) : S.lowerTowerFieldLift j ≤ S.functionField := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, -, rfl⟩)
  · exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_functionField_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField (.inl i))
  · exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_functionField_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField (.inr (.inl i)))
  · exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_functionField_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField (.inr (.inr p)))

theorem residueEvalInv_mem_lowerTowerFieldLift_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) {c : Ω} (hc : c ∈ S.lowerTowerField j) : S.residueEvalInv c ∈ S.lowerTowerFieldLift j := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩
    · rw [show S.frame.valueCoord i = S.residueCoord (.inl i) from rfl, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1]
      exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩))
    · rw [show S.frame.residueCoord i = S.residueCoord (.inr (.inl i)) from rfl, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1]
      exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · rw [show S.extendedTower.elemAt p = S.residueCoord (.inr (.inr p)) from rfl, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1]
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, hp, rfl⟩)
  | algebraMap r => rw [Foliation.CodimOne.CurvesInputs.up_algebraMap_of_coefficientFieldLifts h1 hS]; exact (S.lowerTowerFieldLift j).algebraMap_mem r
  | add x y hx hy ihx ihy =>
    rw [up_add_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j hx) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j hy)]; exact add_mem ihx ihy
  | inv x hx ih => rw [up_inv_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j hx)]; exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j hx) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j hy)]; exact mul_mem ihx ihy

noncomputable def liftFieldAlgClosureIntermediateField (h1 : CoefficientFieldLifts S) : IntermediateField k E := h1.2.2.2.1.choose

theorem mem_liftFieldAlgClosureIntermediateField_iff (h1 : CoefficientFieldLifts S) {x : E} : x ∈ Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1 ↔ x ∈ S.liftFieldAlgClosure := by
  rw [← SetLike.mem_coe, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField, h1.2.2.2.1.choose_spec]

theorem lowerTowerFieldLift_le_liftFieldAlgClosureIntermediateField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) : S.lowerTowerFieldLift j ≤ Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1 := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, -, rfl⟩)
  · exact (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).2 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField (.inl i)))
  · exact (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).2 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField (.inr (.inl i))))
  · exact (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).2 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField (.inr (.inr p))))

theorem isAlgClosed_algClosureInCompletion_residueField_of_isStandardRings (hS : S.IsStandardRings) : IsAlgClosed (algClosureInCompletion S.residueField) := by
  haveI : IsAlgClosed Ω := hS.frame_standard.1.2.2.isAlgClosed
  haveI : IsAlgClosed (algebraicClosure S.residueField Ω) := IsAlgClosure.isAlgClosed S.residueField
  exact IsAlgClosed.of_ringEquiv (algebraicClosure S.residueField Ω) (algClosureInCompletion S.residueField)
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

noncomputable def liftFieldAlgClosureResidueEvalRingEquiv (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) : Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1 ≃+* algClosureInCompletion S.residueField where
  toFun x := ⟨S.residueEval x, hS.residueEval_mem _ ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 x.2).1⟩
  invFun a := ⟨S.residueEvalInv a, (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).2 (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 a.2).1⟩
  left_inv x := Subtype.ext (up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 x.2))
  right_inv a := Subtype.ext (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 a.2).2
  map_mul' x y := Subtype.ext (hS.residueEval_mul _ ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 x.2).1 _ ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 y.2).1)
  map_add' x y := Subtype.ext (hS.residueEval_add _ ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 x.2).1 _ ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 y.2).1)

theorem isAlgClosed_liftFieldAlgClosureIntermediateField_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) : IsAlgClosed (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1) := by
  haveI := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.isAlgClosed_algClosureInCompletion_residueField_of_isStandardRings hS
  exact IsAlgClosed.of_ringEquiv (algClosureInCompletion S.residueField) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureResidueEvalRingEquiv hS h1).symm

theorem mem_liftFieldAlgClosure_of_aeval_eq_zero_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {z : E} {p : Polynomial (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1)} (hp : p ≠ 0)
    (hz : Polynomial.aeval z p = 0) : z ∈ S.liftFieldAlgClosure := by
  haveI := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.isAlgClosed_liftFieldAlgClosureIntermediateField_of_isStandardRings hS h1
  have hint : IsIntegral (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1) z := (isAlgebraic_iff_isIntegral).1 ⟨p, hp, hz⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1) (minpoly.irreducible hint)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1) z hdeg
  rw [← hy]; exact (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).1 y.2

theorem residueEvalInv_sum_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {ι : Type*} (s : Finset ι) (g : ι → Ω) (hg : ∀ i ∈ s, g i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∑ i ∈ s, g i) = ∑ i ∈ s, S.residueEvalInv (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      up_add_of_coefficientFieldLifts_of_isStdRg h1 hS (hg i (Finset.mem_insert_self _ _)) (sum_mem fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

theorem residueEval_sum_of_isStandardRings (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ i ∈ s, g i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, g i) = ∑ i ∈ s, S.residueEval (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero_of_isStdRg' hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hS.residueEval_add _ (hg i (Finset.mem_insert_self _ _)) _ (sum_mem fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

noncomputable def lowerTowerResidueEvalInvHom (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) : S.lowerTowerField j →+* S.lowerTowerFieldLift j where
  toFun c := ⟨S.residueEvalInv c, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_mem_lowerTowerFieldLift_of_isStandardRings hS h1 j c.2⟩
  map_one' := Subtype.ext (up_one_of_coefficientFieldLifts_of_isStdRg h1 hS)
  map_mul' a b := Subtype.ext (up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j a.2) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j b.2))
  map_zero' := Subtype.ext (up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS)
  map_add' a b := Subtype.ext (up_add_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j a.2) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j b.2))

theorem residueEvalInv_aeval_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) (f : Polynomial (S.lowerTowerField j)) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (Polynomial.aeval a f) = Polynomial.aeval (S.residueEvalInv a) (f.map (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerResidueEvalInvHom hS h1 j)) := by
  have hn : (f.map (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerResidueEvalInvHom hS h1 j)).natDegree < f.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range' hn,
    Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_sum_of_isStandardRings hS h1 _ _ (fun i _ => ?_)]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_map, Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply]
    rw [up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j (f.coeff i).2) (pow_mem ha i), up_pow_of_coefficientFieldLifts_of_isStdRg h1 hS ha]
    rfl
  · rw [Algebra.smul_def]; exact mul_mem (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j (f.coeff i).2) (pow_mem ha i)

theorem residueEval_aeval_map_lowerTowerResidueEvalInvHom_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) (f : Polynomial (S.lowerTowerField j)) {w : E} (hw : w ∈ S.liftFieldAlgClosure) :
    S.residueEval (Polynomial.aeval w (f.map (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerResidueEvalInvHom hS h1 j))) = Polynomial.aeval (S.residueEval w) f := by
  have hn : (f.map (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerResidueEvalInvHom hS h1 j)).natDegree < f.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  have hcoef : ∀ i, S.residueEvalInv (f.coeff i) ∈ S.liftFieldAlgClosure := fun i => (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j (f.coeff i).2)).1
  rw [Polynomial.aeval_eq_sum_range' hn, Polynomial.aeval_eq_sum_range (p := f), Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEval_sum_of_isStandardRings hS _ _ (fun i _ => ?_)]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_map, Algebra.smul_def, Algebra.smul_def]
    show S.residueEval (S.residueEvalInv (f.coeff i) * w ^ i) = _
    rw [hS.residueEval_mul _ (hcoef i).1 _ (S.strictHenselization.pow_mem hw.1 i), ev_pow_of_isStdRg hS hw.1,
      (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_lowerTowerField_of_isStandardRings hS h1 j (f.coeff i).2)).2]
    rfl
  · rw [Algebra.smul_def, Polynomial.coeff_map]; exact S.strictHenselization.mul_mem (hcoef i).1 (S.strictHenselization.pow_mem hw.1 i)

theorem aeval_map_inclusion_toRingHom {E₁ E₂ : IntermediateField k E} (h : E₁ ≤ E₂) (p : Polynomial E₁) (y : E) :
    Polynomial.aeval y (p.map (IntermediateField.inclusion h).toRingHom) = Polynomial.aeval y p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

theorem algHom_aeval_lowerTowerFieldLift_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) (σ : E →ₐ[S.functionField] E) (q : Polynomial (S.lowerTowerFieldLift j)) (z : E) :
    σ (Polynomial.aeval z q) = Polynomial.aeval (σ z) q := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
  congr 1
  have hK : ((q.coeff i : S.lowerTowerFieldLift j) : E) ∈ S.functionField := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerFieldLift_le_functionField_of_isStandardRings hS h1 j (q.coeff i).2
  have := σ.commutes ⟨_, hK⟩
  exact this

theorem isIntegral_center_of_isTowerChart_of_isStandardRings (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    IsIntegral (S.lowerTowerField p.1.val) (c.center p) := by
  have h := (hc.isBlockData p.1 p.2).1
  rw [Foliation.Curves.Local.Uniformization.L_eq_relAlgClosure_fieldOfCoordsBelow hS.frame_standard hS.extendedTower_spec.2.2.2.2.2.1, mem_relAlgClosure_iff] at h
  exact h

theorem center_mem_algClosureInCompletion_of_isTowerChart_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    c.center p ∈ algClosureInCompletion S.residueField := by
  have h : c.center p ∈ relAlgClosure (S.lowerTowerField p.1.val) := (mem_relAlgClosure_iff _ _).2 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.isIntegral_center_of_isTowerChart_of_isStandardRings hS hc p)
  exact relAlgClosure_le_relAlgClosure_of_le_relAlgClosure ((Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerField_le_residueField_of_isStandardRings hS h1 _).trans (Foliation.Curves.Local.Derivations.le_relAlgClosure S.residueField)) h

noncomputable def liftedCenterMinpoly (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) : Polynomial (S.lowerTowerFieldLift p.1.val) :=
  (minpoly (S.lowerTowerField p.1.val) (c.center p)).map (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerResidueEvalInvHom hS h1 p.1.val)

theorem liftedCenterMinpoly_monic (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly hS h1 c p).Monic :=
  (minpoly.monic (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.isIntegral_center_of_isTowerChart_of_isStandardRings hS hc p)).map _

theorem liftedCenterMinpoly_aeval_residueEvalInv_center (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    Polynomial.aeval (S.residueEvalInv (c.center p)) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly hS h1 c p) = 0 := by
  rw [Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly, ← Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_aeval_of_isStandardRings hS h1 _ _ (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.center_mem_algClosureInCompletion_of_isTowerChart_of_isStandardRings hS h1 hc p), minpoly.aeval, up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]

theorem isIntegral_residueEvalInv_center_of_isTowerChart_of_isStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    IsIntegral (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p)) :=
  ⟨Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly hS h1 c p, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly_monic hS h1 hc p, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly_aeval_residueEvalInv_center hS h1 hc p⟩

theorem mem_liftFieldAlgClosure_and_residueEval_mem_conjugates_of_aeval_minpoly_eq_zero (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) {v : E}
    (hv : Polynomial.aeval v (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))) = 0) :
    v ∈ S.liftFieldAlgClosure ∧ S.residueEval v ∈ conjugates (S.lowerTowerField p.1.val) (c.center p) ∧ S.residueEvalInv (S.residueEval v) = v := by
  have hdvd := minpoly.dvd (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p)) (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly_aeval_residueEvalInv_center hS h1 hc p)
  obtain ⟨q, hq⟩ := hdvd
  have hg : Polynomial.aeval v (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly hS h1 c p) = 0 := by rw [hq, map_mul, hv, zero_mul]
  have hg0 : Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly hS h1 c p ≠ 0 := (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly_monic hS h1 hc p).ne_zero
  have hvF : v ∈ S.liftFieldAlgClosure := by
    refine Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_aeval_eq_zero_of_isStandardRings hS h1 (p := (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly hS h1 c p).map (IntermediateField.inclusion (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerFieldLift_le_liftFieldAlgClosureIntermediateField_of_isStandardRings hS h1 _)).toRingHom)
      (Polynomial.map_ne_zero hg0) ?_
    rw [Foliation.Curves.LocalToGlobal.StrictHenselianSetting.aeval_map_inclusion_toRingHom]; exact hg
  refine ⟨hvF, ?_, up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS hvF⟩
  have he := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEval_aeval_map_lowerTowerResidueEvalInvHom_of_isStandardRings hS h1 _ (minpoly (S.lowerTowerField p.1.val) (c.center p)) hvF
  rw [← Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftedCenterMinpoly, hg, ev_zero_of_isStdRg' hS] at he
  letI : Algebra (S.lowerTowerField p.1.val) Ω := (S.lowerTowerField p.1.val).toAlgebra
  letI : Module.IsTorsionFree (S.lowerTowerField p.1.val) Ω := DivisionSemiring.to_moduleIsTorsionFree
  exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.isIntegral_center_of_isTowerChart_of_isStandardRings hS hc p), he.symm⟩

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GaussNorm
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

abbrev boundedResidueField (T : LiftedReductionData p η n n' j m) : Prop :=
  (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
  (∀ x, IsBounded (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x)

variable {T : LiftedReductionData p η n n' j m} (hR : boundedResidueField T)
include hR

noncomputable def residueHom : T.KK →+* GlobalFrames.series m P where
  toFun := T.restriction
  map_one' := by rw [hR.2.2.1 1 T.K'.one_mem]; rfl
  map_mul' x y := (hR.1 x y).2
  map_zero' := by
    have := (hR.1 0 0).1; simp only [add_zero] at this
    exact (add_eq_left.1 this.symm)
  map_add' x y := (hR.1 x y).1

lemma restrictHom_apply (x : T.KK) : residueHom hR x = T.restriction x := rfl

lemma restrict_C {x : T.KK} (hx : x.1 ∈ T.K') : T.restriction x = C x.1 := hR.2.2.1 x hx

lemma supNorm_restrict (x : T.KK) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖x‖ := (hR.2.1 x).2.2

lemma hasBoundedCoeffs_restrict (x : T.KK) : IsBounded (T.restriction x) := (hR.2.1 x).1

lemma isIntegral_restrict {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : IntegralityCondition (T.restriction x) := fun I =>
  (norm_coeff_le_supNorm (hasBoundedCoeffs_restrict hR x) I).trans ((supNorm_restrict hR x).trans_le hx)

omit hR in
lemma restrict_L (h : K) : T.restriction ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h

lemma restrict_eval (w : Fin m → T.KK) (q : MvPolynomial (Fin m) T.K') :
    T.restriction (MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w q) =
      MvPolynomial.eval₂Hom (C.comp T.K'.subtype) (fun l => T.restriction (w l)) q := by
  rw [← restrictHom_apply hR]
  show ((residueHom hR).comp (MvPolynomial.eval₂Hom _ w)) q = _
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    rw [restrictHom_apply, restrict_C hR r.2]; rfl
  · simp [restrictHom_apply]

lemma coe_eval₂_inclusion (w : Fin m → T.KK) (q : MvPolynomial (Fin m) T.K') :
    ((MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w q :
      T.KK) : P) = MvPolynomial.eval (fun l => (w l : P)) (MvPolynomial.map T.K'.subtype q) := by
  show (T.KK.subtype.comp (MvPolynomial.eval₂Hom _ w)) q =
    ((MvPolynomial.eval (fun l => (w l : P))).comp (MvPolynomial.map T.K'.subtype)) q
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp; rfl

omit hR in
lemma aeval_map_sub (τ : Fin m → GlobalFrames.series m P) (q : MvPolynomial (Fin m) T.K') :
    MvPolynomial.aeval τ (MvPolynomial.map T.K'.subtype q) =
      MvPolynomial.eval₂Hom (C.comp T.K'.subtype) τ q := by
  show ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map T.K'.subtype)) q = _
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp; rfl

lemma restrict_evalAt [CompleteSpace P] (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1) {D : GlobalFrames.series m P}
    (hD : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D) (hDK : ∀ I, coeff I D ∈ T.K') (hy : evalAt (fun l => (w l : P)) D ∈ T.KK) :
    T.restriction ⟨_, hy⟩ = GlobalFrames.comparison (fun l => T.restriction (w l)) D := by
  classical
  set τP : Fin m → GlobalFrames.series m P := fun l => T.restriction (w l)
  have hτ : ∀ l, IntegralityCondition (τP l) := fun l => isIntegral_restrict hR (hw l)
  have hw' : ∀ l, ‖(fun l => (w l : P)) l‖ ≤ 1 := hw
  rw [← sub_eq_zero]; ext I; rw [map_zero]
  refine eq_zero_of_norm_lt (B := 1) fun ε hε => ?_
  set S := (hD ε hε).toFinset
  set qK : MvPolynomial (Fin m) T.K' := ∑ J ∈ S, MvPolynomial.monomial J ⟨coeff J D, hDK J⟩
  set q : MvPolynomial (Fin m) P := MvPolynomial.map T.K'.subtype qK
  have hqc : ∀ J, coeff J (q : GlobalFrames.series m P) = if J ∈ S then coeff J D else 0 := by
    intro J
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs <;> rfl
  have hsm : ∀ J, ‖coeff J (D - (q : GlobalFrames.series m P))‖ ≤ ε := by
    intro J
    rw [map_sub, hqc]
    split_ifs with h
    · simp [hε.le]
    · rw [sub_zero]
      by_contra h'; push Not at h'
      exact h (by simp [S, h'.le])
  have hRq : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (D - (q : GlobalFrames.series m P)) := isRestricted_sub hD (isRestricted_coe q)
  have hs : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (D - (q : GlobalFrames.series m P)) ≤ ε := supNorm_le hε.le hsm
  set z : T.KK := MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w qK
  have hz : (z : P) = MvPolynomial.eval (fun l => (w l : P)) q := coe_eval₂_inclusion hR w qK
  set y : T.KK := ⟨_, hy⟩
  have hsplit : (y : P) = z + evalAt (fun l => (w l : P)) (D - q) := by
    rw [hz, ← Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.evalAt_coe, ← evalAt_add hw' (isRestricted_coe q) hRq]; simp [y]
  set r : T.KK := y - z
  have hr : (r : P) = evalAt (fun l => (w l : P)) (D - q) := by
    simp only [r, Subfield.coe_sub, hsplit]; ring
  have hrn : ‖(r : P)‖ ≤ ε := by rw [hr]; exact (Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_evalAt_le hw' (restricted_bound hRq)).trans hs
  have hyz : y = z + r := by simp [r]
  have h1 : T.restriction y = MvPolynomial.aeval τP q + T.restriction r := by
    rw [hyz, (hR.1 z r).1, aeval_map_sub]; congr 1; exact restrict_eval hR w qK
  have h2 : GlobalFrames.comparison τP D = MvPolynomial.aeval τP q + GlobalFrames.comparison τP (D - q) := by
    rw [← comp_coe, ← Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.comp_add hτ (isRestricted_coe q) hRq]; congr 1; abel
  have hxy : T.restriction y - GlobalFrames.comparison τP D = T.restriction r - GlobalFrames.comparison τP (D - q) := by rw [h1, h2]; abel
  show ‖coeff I (T.restriction y - GlobalFrames.comparison τP D)‖ ≤ ε * 1
  rw [hxy, mul_one, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_coeff_le_supNorm (hasBoundedCoeffs_restrict hR r) I).trans ((supNorm_restrict hR r).trans_le hrn)
  · rw [norm_neg]; exact (norm_coeff_comp_le hτ (restricted_bound hRq) I).trans hs

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

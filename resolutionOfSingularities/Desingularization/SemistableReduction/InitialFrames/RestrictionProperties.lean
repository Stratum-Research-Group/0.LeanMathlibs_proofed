import Desingularization.SemistableReduction.InitialFrames.CoeffNormBound
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

abbrev RestrictionProperties (T : HullSetting p η n n' j m) : Prop :=
  (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
  (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restriction x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toTangentSetting.adjoinClosure, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toTangentSetting.adjoinClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restriction x)

variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)
include hR

noncomputable def restrictionHom : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P where
  toFun := T.restriction
  map_one' := by rw [hR.2.2.1 1 T.K'.one_mem]; rfl
  map_mul' x y := (hR.1 x y).2
  map_zero' := by
    have := (hR.1 0 0).1; simp only [add_zero] at this
    exact (add_eq_left.1 this.symm)
  map_add' x y := (hR.1 x y).1

lemma restrictionHom_apply (x : T.KK) : restrictionHom hR x = T.restriction x := rfl

lemma restriction_eq_C_of_mem_coeffField {x : T.KK} (hx : x.1 ∈ T.K') : T.restriction x = C x.1 := hR.2.2.1 x hx

lemma supNorm_restriction (x : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (T.restriction x) = ‖x‖ := (hR.2.1 x).2.2

lemma isBounded_restriction (x : T.KK) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restriction x) := (hR.2.1 x).1

lemma coeffsNormLeOne_restriction {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : CoeffsNormLeOne (T.restriction x) := fun I =>
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_restriction hR x) I).trans ((supNorm_restriction hR x).trans_le hx)

omit hR in
lemma restriction_map_eq_expansion (h : K) : T.restriction ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h

lemma restriction_eval₂Hom (w : Fin m → T.KK) (q : MvPolynomial (Fin m) T.K') :
    T.restriction (MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w q) =
      MvPolynomial.eval₂Hom (C.comp T.K'.subtype) (fun l => T.restriction (w l)) q := by
  rw [← restrictionHom_apply hR]
  show ((restrictionHom hR).comp (MvPolynomial.eval₂Hom _ w)) q = _
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    rw [restrictionHom_apply, restriction_eq_C_of_mem_coeffField hR r.2]; rfl
  · simp [restrictionHom_apply]

lemma coe_eval₂Hom_inclusion (w : Fin m → T.KK) (q : MvPolynomial (Fin m) T.K') :
    ((MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w q :
      T.KK) : P) = MvPolynomial.eval (fun l => (w l : P)) (MvPolynomial.map T.K'.subtype q) := by
  show (T.KK.subtype.comp (MvPolynomial.eval₂Hom _ w)) q =
    ((MvPolynomial.eval (fun l => (w l : P))).comp (MvPolynomial.map T.K'.subtype)) q
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp; rfl

omit hR in
lemma aeval_map_subtype_eq_eval₂Hom (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (q : MvPolynomial (Fin m) T.K') :
    MvPolynomial.aeval τ (MvPolynomial.map T.K'.subtype q) =
      MvPolynomial.eval₂Hom (C.comp T.K'.subtype) τ q := by
  show ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map T.K'.subtype)) q = _
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp; rfl

lemma restriction_evalAt_eq_subst [CompleteSpace P] (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1) {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hD : Desingularization.NonarchimedeanAnalysis.IsRestricted D) (hDK : ∀ I, coeff I D ∈ T.K') (hy : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) D ∈ T.KK) :
    T.restriction ⟨_, hy⟩ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => T.restriction (w l)) D := by
  classical
  set τP : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun l => T.restriction (w l)
  have hτ : ∀ l, CoeffsNormLeOne (τP l) := fun l => coeffsNormLeOne_restriction hR (hw l)
  have hw' : ∀ l, ‖(fun l => (w l : P)) l‖ ≤ 1 := hw
  rw [← sub_eq_zero]; ext I; rw [map_zero]
  refine eq_zero_of_norm_le_mul (B := 1) fun ε hε => ?_
  set S := (hD ε hε).toFinset
  set qK : MvPolynomial (Fin m) T.K' := ∑ J ∈ S, MvPolynomial.monomial J ⟨coeff J D, hDK J⟩
  set q : MvPolynomial (Fin m) P := MvPolynomial.map T.K'.subtype qK
  have hqc : ∀ J, coeff J (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = if J ∈ S then coeff J D else 0 := by
    intro J
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs <;> rfl
  have hsm : ∀ J, ‖coeff J (D - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))‖ ≤ ε := by
    intro J
    rw [map_sub, hqc]
    split_ifs with h
    · simp [hε.le]
    · rw [sub_zero]
      by_contra h'; push Not at h'
      exact h (by simp [S, h'.le])
  have hRq : Desingularization.NonarchimedeanAnalysis.IsRestricted (D - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) := isRestricted_sub hD (isRestricted_coe q)
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (D - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le hsm
  set z : T.KK := MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w qK
  have hz : (z : P) = MvPolynomial.eval (fun l => (w l : P)) q := coe_eval₂Hom_inclusion hR w qK
  set y : T.KK := ⟨_, hy⟩
  have hsplit : (y : P) = z + Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) (D - q) := by
    rw [hz, ← evalAt_coe, ← evalAt_add hw' (isRestricted_coe q) hRq]; simp [y]
  set r : T.KK := y - z
  have hr : (r : P) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) (D - q) := by
    simp only [r, Subfield.coe_sub, hsplit]; ring
  have hrn : ‖(r : P)‖ ≤ ε := by rw [hr]; exact (norm_eval_le_supNorm hw' (isBounded_of_isRestricted hRq)).trans hs
  have hyz : y = z + r := by simp [r]
  have h1 : T.restriction y = MvPolynomial.aeval τP q + T.restriction r := by
    rw [hyz, (hR.1 z r).1, aeval_map_subtype_eq_eval₂Hom]; congr 1; exact restriction_eval₂Hom hR w qK
  have h2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP D = MvPolynomial.aeval τP q + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP (D - q) := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.comp_add hτ (isRestricted_coe q) hRq]; congr 1; abel
  have hxy : T.restriction y - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP D = T.restriction r - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP (D - q) := by rw [h1, h2]; abel
  show ‖coeff I (T.restriction y - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP D)‖ ≤ ε * 1
  rw [hxy, mul_one, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_restriction hR r) I).trans ((supNorm_restriction hR r).trans_le hrn)
  · rw [norm_neg]; exact (norm_coeff_comp_le_supNorm hτ (isBounded_of_isRestricted hRq) I).trans hs

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

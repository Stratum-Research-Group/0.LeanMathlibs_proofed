import Desingularization.SemistableReduction.OrthonormalFrames.ResidueVanishing
import Desingularization.SemistableReduction.OrthonormalFrames.ShiftedMonomialSupport
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p η n n' j) (E : BigIsometricExtension k P) [LinearOrder (Fin n ⊕ Fin n')]

lemma norm_sum_le_one_and_residue_sum {ι : Type*} (s : Finset ι) (x : ι → T.KK) (hx : ∀ i ∈ s, ‖(x i : P)‖ ≤ 1) :
    ‖((∑ i ∈ s, x i : T.KK) : P)‖ ≤ 1 ∧ residue T E (∑ i ∈ s, x i) = ∑ i ∈ s, residue T E (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residue_zero T E
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by rw [Subfield.coe_add]; exact norm_add_le_one hxa h1, by rw [residue_add T E hxa h1, h2]⟩

lemma norm_prod_le_one_and_residue_prod {ι : Type*} (s : Finset ι) (x : ι → T.KK) (hx : ∀ i ∈ s, ‖(x i : P)‖ ≤ 1) :
    ‖((∏ i ∈ s, x i : T.KK) : P)‖ ≤ 1 ∧ residue T E (∏ i ∈ s, x i) = ∏ i ∈ s, residue T E (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residue_one T E
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one hxa h1, by rw [residue_mul T E hxa h1, h2]⟩

lemma norm_pow_le_one_and_residue_pow (x : T.KK) (hx : ‖(x : P)‖ ≤ 1) (e : ℕ) :
    ‖((x ^ e : T.KK) : P)‖ ≤ 1 ∧ residue T E (x ^ e) = residue T E x ^ e := by
  have := norm_prod_le_one_and_residue_prod T E (Finset.range e) (fun _ => x) (fun _ _ => hx)
  simpa using this

def baseElement (i : Fin j) : T.KK := ⟨T.u i, T.le₂ (T.u i).2⟩

lemma norm_baseElement_le_one (hp : 0 < p) (i : Fin j) : ‖((baseElement T i : T.KK) : P)‖ ≤ 1 :=
  (T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i

lemma residue_eq_sum_baseElement_pow_mul_pow_char (hp : 0 < p) {x : T.KK} (hxK : (x : P) ∈ T.K') (hx : ‖(x : P)‖ ≤ 1) :
    ∃ a : (Fin j → Fin p) → T.KK, (∀ I, (a I : P) ∈ T.K' ∧ ‖(a I : P)‖ ≤ 1) ∧
      residue T E x = ∑ I, (∏ i, residue T E (baseElement T i) ^ (I i : ℕ)) * residue T E (a I) ^ p := by
  classical
  obtain ⟨a, ha⟩ := T.opb.1 ⟨x, hxK⟩
  have hxP : (x : P) = ∑ I, (∏ m, ((T.u m : T.K') : P) ^ (I m : ℕ)) * ((a I : T.K') : P) ^ p := by
    have := congrArg (fun z : T.K' => (z : P)) ha
    simpa using this
  set aK : (Fin j → Fin p) → T.KK := fun I => ⟨a I, T.le₂ (a I).2⟩
  have haK : ∀ I, ‖(aK I : P)‖ ≤ 1 := fun I => by
    have h1 := (T.opb.2 a I).1
    have h2 : ‖(a I : T.K')‖ ^ p ≤ 1 := by
      rw [← ha] at h1; exact h1.trans hx
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h2
  refine ⟨aK, fun I => ⟨(a I).2, haK I⟩, ?_⟩
  have hxe : x = ∑ I, (∏ m, baseElement T m ^ (I m : ℕ)) * aK I ^ p := by
    apply Subtype.ext
    rw [hxP]
    simp [baseElement, aK]
  have hmon : ∀ I : Fin j → Fin p, ‖((∏ m, baseElement T m ^ (I m : ℕ) : T.KK) : P)‖ ≤ 1 ∧
      residue T E (∏ m, baseElement T m ^ (I m : ℕ)) = ∏ m, residue T E (baseElement T m) ^ (I m : ℕ) := fun I => by
    obtain ⟨h1, h2⟩ := norm_prod_le_one_and_residue_prod T E Finset.univ (fun m => baseElement T m ^ (I m : ℕ))
      (fun m _ => (norm_pow_le_one_and_residue_pow T E _ (norm_baseElement_le_one T hp m) _).1)
    exact ⟨h1, by rw [h2]; exact Finset.prod_congr rfl fun m _ => (norm_pow_le_one_and_residue_pow T E _ (norm_baseElement_le_one T hp m) _).2⟩
  have hterm : ∀ I : Fin j → Fin p, ‖(((∏ m, baseElement T m ^ (I m : ℕ)) * aK I ^ p : T.KK) : P)‖ ≤ 1 ∧
      residue T E ((∏ m, baseElement T m ^ (I m : ℕ)) * aK I ^ p) =
        (∏ m, residue T E (baseElement T m) ^ (I m : ℕ)) * residue T E (aK I) ^ p := fun I => by
    have hp1 := norm_pow_le_one_and_residue_pow T E _ (haK I) p
    refine ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hmon I).1 hp1.1, ?_⟩
    rw [residue_mul T E (hmon I).1 hp1.1, (hmon I).2, hp1.2]
  rw [hxe, (norm_sum_le_one_and_residue_sum T E Finset.univ _ fun I _ => (hterm I).1).2]
  exact Finset.sum_congr rfl fun I _ => (hterm I).2

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p η n n' j) (E : BigIsometricExtension k P)

lemma taylorMap_baseElement (i : Fin j) :
    taylorMap T E (baseElement T i) = subst (substSeries T E) (C (E.i ((T.u i : T.K') : P)) + X i) := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_substSeries T E)
  rw [← coe_substAlgHom hs, map_add, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, AlgHom.commutes, coe_substAlgHom hs,
    subst_X hs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, substSeries_eq]
  simp [baseElement]

variable [LinearOrder (Fin n ⊕ Fin n')]

lemma eq_zero_of_sum_baseElement_pow_mul_pow_char_eq_zero [Fact p.Prime] [CharP E.Q p] (hp : 0 < p)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (substSeries T E) c))
    (w : (Fin j → Fin p) → ResidueFractionField (Fin n ⊕ Fin n') E.Q) (hw : ∀ I, w I ∈ residueBaseSubfield T E hp)
    (h : ∑ I, (∏ i, residue T E (baseElement T i) ^ (I i : ℕ)) * w I ^ p = 0) : ∀ I, w I = 0 := by
  classical
  obtain ⟨d, hdS, hd0, hd⟩ := exists_common_denominator (residueSubstSubring T E hp) Finset.univ w (fun I _ => hw I)
  choose f hf hfe using fun I => hd I (Finset.mem_univ I)
  set cu : Fin j → E.Q := fun i => E.i ((T.u i : T.K') : P) with hcu_def
  have hcu : ∀ i, ‖cu i‖ ≤ 1 := fun i => by
    rw [hcu_def, show ‖E.i ((T.u i : T.K') : P)‖ = ‖((T.u i : T.K') : P)‖ from E.iso _]
    exact norm_baseElement_le_one T hp i
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_substSeries T E)
  have hXi : ∀ i, HasCoeffNormLeOne (subst (substSeries T E) (C (cu i) + X i)) := fun i =>
    hasCoeffNormLeOne_subst_substSeries T E hp (hasCoeffNormLeOne_C_add_X (cu i) (hcu i) i)
  set G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := ∑ I, (∏ i, (C (cu i) + X i) ^ (I i : ℕ)) * f I ^ p with hG
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, hasCoeffNormLeOne_C_add_X (cu i) (hcu i) i⟩ _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, hf I⟩ _)
  set Gi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q := ∑ I, (∏ i, (⟨_, hXi i⟩ : integralSeriesSubring _ _) ^ (I i : ℕ)) *
    (⟨_, hasCoeffNormLeOne_subst_substSeries T E hp (hf I)⟩ : integralSeriesSubring _ _) ^ p with hGi
  have hGG : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = subst (substSeries T E) G := by
    have e1 : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = ∑ I, (∏ i, subst (substSeries T E)
        (C (cu i) + X i) ^ (I i : ℕ)) * subst (substSeries T E) (f I) ^ p := by
      rw [hGi, ← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
      simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
    have e2 : subst (substSeries T E) G = ∑ I, (∏ i, subst (substSeries T E)
        (C (cu i) + X i) ^ (I i : ℕ)) * subst (substSeries T E) (f I) ^ p := by
      rw [hG, ← coe_substAlgHom hs]; simp only [map_sum, map_mul, map_prod, map_pow]
    rw [e1, e2]
  have hred : reduction _ _ Gi = d ^ p * ∑ I, (∏ i, residue T E (baseElement T i) ^ (I i : ℕ)) * w I ^ p := by
    rw [hGi, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have e : ∀ i, reduction _ _ ((⟨_, hXi i⟩ : integralSeriesSubring _ _) ^ (I i : ℕ)) = residue T E (baseElement T i) ^ (I i : ℕ) :=
      fun i => by
        rw [map_pow, residue_eq_reduction_taylorMap T E (norm_baseElement_le_one T hp i)]
        congr 2
        exact Subtype.ext (taylorMap_baseElement T E i).symm
    rw [map_mul, map_prod, map_pow, hfe I, Finset.prod_congr rfl fun i _ => e i]
    ring
  rw [h, mul_zero, reduction_eq_zero_iff, hGG] at hred
  have hG1 : Desingularization.NonarchimedeanAnalysis.supNorm G < 1 := lt_of_le_of_lt (hiso G hGb) hred
  intro I
  have hfI : Desingularization.NonarchimedeanAnalysis.supNorm (f I) < 1 := by
    have := (supN_pow_le_supN_sum_prod_mul_pow_char cu hcu f (fun I => ⟨1, hf I⟩) I).trans_lt hG1
    by_contra hc; push Not at hc
    exact absurd this (not_lt.2 (one_le_pow₀ hc))
  have hz : reduction _ _ ⟨subst (substSeries T E) (f I), hasCoeffNormLeOne_subst_substSeries T E hp (hf I)⟩ = 0 := by
    rw [reduction_eq_zero_iff]
    exact lt_of_le_of_lt (supN_subst_le _ (constantCoeff_substSeries T E) (hasCoeffNormLeOne_substSeries T E hp) ⟨1, hf I⟩) hfI
  rw [hfe I] at hz
  exact (mul_eq_zero.1 hz).resolve_left hd0

end

end Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials

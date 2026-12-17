import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.BoundedPowerSeries.BoundedSeriesSupNorm
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
import Desingularization.LogResolution.OrthonormalFrames.TensorLift
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IdempotentPIndepValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CoeffNormBounded
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FFiniteRings.GroundFieldChange

namespace WeightedTateAlgebra

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m M1 : ℕ}

noncomputable def radiusEpsWeight (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℝ :=
  R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
    ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i)

lemma radiusEpsWeight_nonneg {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (I : Fin m ⊕ Fin M1 →₀ ℕ) : 0 ≤ radiusEpsWeight R ε I :=
  mul_nonneg (pow_nonneg hR _) (pow_nonneg hε _)

lemma radiusEpsWeight_add (R ε : ℝ) (I J : Fin m ⊕ Fin M1 →₀ ℕ) : radiusEpsWeight R ε (I + J) = radiusEpsWeight R ε I * radiusEpsWeight R ε J := by
  unfold radiusEpsWeight
  rw [Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> rfl),
    Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> rfl), pow_add, pow_add]
  ring

lemma isWeightedRestricted_iff (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) :
    IsWeightedRestricted R ε f ↔ ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖f I‖ * radiusEpsWeight R ε I}.Finite := by
  unfold IsWeightedRestricted radiusEpsWeight; simp only [mul_assoc]

lemma exists_norm_mul_radiusEpsWeight_le {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) :
    ∃ B : ℝ, 0 < B ∧ ∀ I, ‖f I‖ * radiusEpsWeight R ε I ≤ B := by
  classical
  have h1 := (isWeightedRestricted_iff R ε f).1 hf 1 one_pos
  refine ⟨1 + ∑ I ∈ h1.toFinset, ‖f I‖ * radiusEpsWeight R ε I, ?_, fun I => ?_⟩
  · have : 0 ≤ ∑ I ∈ h1.toFinset, ‖f I‖ * radiusEpsWeight R ε I := Finset.sum_nonneg fun I hI => by
      have := (Set.Finite.mem_toFinset h1).1 hI; simp only [Set.mem_ofPred_eq] at this; linarith
    linarith
  · by_cases hI : 1 ≤ ‖f I‖ * radiusEpsWeight R ε I
    · have hmem : I ∈ h1.toFinset := (Set.Finite.mem_toFinset h1).2 hI
      have := Finset.single_le_sum (f := fun I => ‖f I‖ * radiusEpsWeight R ε I) (fun J hJ => by
        have := (Set.Finite.mem_toFinset h1).1 hJ; simp only [Set.mem_ofPred_eq] at this; linarith) hmem
      linarith
    · have : 0 ≤ ∑ I ∈ h1.toFinset, ‖f I‖ * radiusEpsWeight R ε I := Finset.sum_nonneg fun I hI => by
        have := (Set.Finite.mem_toFinset h1).1 hI; simp only [Set.mem_ofPred_eq] at this; linarith
      push Not at hI; linarith

variable {R ε : ℝ}

lemma isWeightedRestricted_zero : IsWeightedRestricted R ε (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  rw [isWeightedRestricted_iff]; intro δ hδ
  convert Set.finite_empty using 1; ext I
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  show ‖(0 : E)‖ * _ < δ
  simpa using hδ

lemma isWeightedRestricted_add {f g : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) (hg : IsWeightedRestricted R ε g)
    (hw : ∀ I : Fin m ⊕ Fin M1 →₀ ℕ, 0 ≤ radiusEpsWeight R ε I) : IsWeightedRestricted R ε (f + g) := by
  rw [isWeightedRestricted_iff] at *
  intro δ hδ
  apply ((hf δ hδ).union (hg δ hδ)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hI ⊢
  by_contra h
  push Not at h
  have h1 := IsUltrametricDist.norm_add_le_max (f I) (g I)
  have h2 : ‖(f + g) I‖ * radiusEpsWeight R ε I ≤ max ‖f I‖ ‖g I‖ * radiusEpsWeight R ε I :=
    mul_le_mul_of_nonneg_right h1 (hw I)
  have h3 : max ‖f I‖ ‖g I‖ * radiusEpsWeight R ε I = max (‖f I‖ * radiusEpsWeight R ε I) (‖g I‖ * radiusEpsWeight R ε I) :=
    max_mul_of_nonneg _ _ (hw I)
  have : max (‖f I‖ * radiusEpsWeight R ε I) (‖g I‖ * radiusEpsWeight R ε I) < δ := max_lt h.1 h.2
  have h4 : ‖(f + g) I‖ = ‖f I + g I‖ := rfl
  linarith

lemma isWeightedRestricted_neg {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) : IsWeightedRestricted R ε (-f) := by
  rw [isWeightedRestricted_iff] at *
  intro δ hδ
  apply (hf δ hδ).subset
  intro I hI
  simpa [Set.mem_ofPred_eq, show (-f) I = -(f I) from rfl, norm_neg] using hI

lemma isWeightedRestricted_mul {f g : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) (hg : IsWeightedRestricted R ε g)
    (hw : ∀ I : Fin m ⊕ Fin M1 →₀ ℕ, 0 ≤ radiusEpsWeight R ε I) : IsWeightedRestricted R ε (f * g) := by
  classical
  obtain ⟨Bf, hBf, hBf'⟩ := exists_norm_mul_radiusEpsWeight_le hf
  obtain ⟨Bg, hBg, hBg'⟩ := exists_norm_mul_radiusEpsWeight_le hg
  rw [isWeightedRestricted_iff] at *
  intro δ hδ
  have h1 := hf (δ / Bg) (div_pos hδ hBg)
  have h2 := hg (δ / Bf) (div_pos hδ hBf)
  apply ((h1.prod h2).image fun x => x.1 + x.2).subset
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  have hK' : δ ≤ ‖coeff K (f * g)‖ * radiusEpsWeight R ε K := hK
  rw [coeff_mul] at hK'
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, K), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal K).Nonempty) (fun x => coeff x.1 f * coeff x.2 g)
  have hxK : x.1 + x.2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hDeltaLeProd : δ ≤ (‖coeff x.1 f‖ * radiusEpsWeight R ε x.1) * (‖coeff x.2 g‖ * radiusEpsWeight R ε x.2) := by
    calc δ ≤ ‖∑ y ∈ Finset.HasAntidiagonal.antidiagonal K, coeff y.1 f * coeff y.2 g‖ * radiusEpsWeight R ε K := hK'
      _ ≤ ‖coeff x.1 f * coeff x.2 g‖ * radiusEpsWeight R ε K := mul_le_mul_of_nonneg_right hle (hw K)
      _ = _ := by rw [← hxK, radiusEpsWeight_add, norm_mul]; ring
  have hBg2 : ‖coeff x.2 g‖ * radiusEpsWeight R ε x.2 ≤ Bg := hBg' x.2
  have hBf2 : ‖coeff x.1 f‖ * radiusEpsWeight R ε x.1 ≤ Bf := hBf' x.1
  have n1 : 0 ≤ ‖coeff x.1 f‖ * radiusEpsWeight R ε x.1 := mul_nonneg (norm_nonneg _) (hw _)
  have n2 : 0 ≤ ‖coeff x.2 g‖ * radiusEpsWeight R ε x.2 := mul_nonneg (norm_nonneg _) (hw _)
  refine ⟨x, ⟨?_, ?_⟩, hxK⟩
  · show δ / Bg ≤ ‖coeff x.1 f‖ * radiusEpsWeight R ε x.1
    rw [div_le_iff₀ hBg]
    nlinarith
  · show δ / Bf ≤ ‖coeff x.2 g‖ * radiusEpsWeight R ε x.2
    rw [div_le_iff₀ hBf]
    nlinarith

lemma isWeightedRestricted_C (c : E) : IsWeightedRestricted R ε (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  rw [isWeightedRestricted_iff]; intro δ hδ
  apply (Set.finite_singleton (0 : Fin m ⊕ Fin M1 →₀ ℕ)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  by_contra h
  have : (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) I = 0 := by
    show coeff I (C c) = 0
    rw [coeff_C, if_neg (by simpa using h)]
  rw [this, norm_zero, zero_mul] at hI; linarith

lemma isWeightedRestricted_X (i : Fin m ⊕ Fin M1) : IsWeightedRestricted R ε (X i : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  rw [isWeightedRestricted_iff]; intro δ hδ
  apply (Set.finite_singleton (Finsupp.single i 1)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  by_contra h
  have : (X i : MvPowerSeries (Fin m ⊕ Fin M1) E) I = 0 := by
    show coeff I (X i) = 0
    rw [coeff_X, if_neg (by simpa using h)]
  rw [this, norm_zero, zero_mul] at hI; linarith

lemma isWeightedRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E)
    (hw : ∀ I : Fin m ⊕ Fin M1 →₀ ℕ, 0 ≤ radiusEpsWeight R ε I) (h : ∀ i ∈ s, IsWeightedRestricted R ε (f i)) : IsWeightedRestricted R ε (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isWeightedRestricted_zero (E := E) (m := m) (M1 := M1) (R := R) (ε := ε))
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact isWeightedRestricted_add (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hw

end

end WeightedTateAlgebra

namespace WeightedTateAlgebra
section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ)

structure AdmissibleRadii (R ε : ℝ) : Prop where
  one_le : 1 ≤ R
  nonneg : 0 ≤ ε
  lt_one : ε < 1
  rho : F.ρ * R < 1

variable {F}
variable {R ε : ℝ}

lemma AdmissibleRadii.radiusEpsWeight_nonneg (h : AdmissibleRadii F R ε) (I : Fin F.m ⊕ Fin F.M1 →₀ ℕ) : 0 ≤ radiusEpsWeight R ε I :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedTateAlgebra.radiusEpsWeight_nonneg (zero_le_one.trans h.one_le) h.nonneg I

lemma isWeightedRestricted_frameCoordInl (l : Fin F.m) : IsWeightedRestricted R ε (frameCoordInl (E := E) (M1 := F.M1) l) := by
  unfold frameCoordInl
  split_ifs
  · simpa using (isWeightedRestricted_C (E := E) (m := F.m) (M1 := F.M1) (R := R) (ε := ε) 1)
  · exact isWeightedRestricted_X _

lemma isWeightedRestricted_frameLinearForms (h : AdmissibleRadii F R ε) (n : Fin F.m ⊕ Fin F.M1) : IsWeightedRestricted R ε (frameLinearForms F.M F.a n) := by
  have hl : ∀ l : Fin F.m, IsWeightedRestricted R ε (∑ l', C (F.M⁻¹ l l') * frameCoordInl (E := E) (M1 := F.M1) l') := fun l =>
    isWeightedRestricted_sum _ _ h.radiusEpsWeight_nonneg fun l' _ => isWeightedRestricted_mul (isWeightedRestricted_C _) (isWeightedRestricted_frameCoordInl l') h.radiusEpsWeight_nonneg
  cases n with
  | inl l => exact hl l
  | inr r =>
    exact isWeightedRestricted_add (isWeightedRestricted_X _) (isWeightedRestricted_sum _ _ h.radiusEpsWeight_nonneg fun l _ => isWeightedRestricted_mul (isWeightedRestricted_C _) (hl l) h.radiusEpsWeight_nonneg) h.radiusEpsWeight_nonneg

lemma isWeightedRestricted_relationSeries (h : AdmissibleRadii F R ε) (i : Fin F.nf) : IsWeightedRestricted R ε (F.relationSeries i) := by
  unfold FrobeniusFiniteFrame.relationSeries
  induction F.f i using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact F.alT_in R ε h.one_le h.nonneg h.lt_one h.rho a
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact isWeightedRestricted_add hP hQ h.radiusEpsWeight_nonneg
  | mul_X P n hP => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact isWeightedRestricted_mul hP (isWeightedRestricted_frameLinearForms h n) h.radiusEpsWeight_nonneg

lemma isWeightedRestricted_of_memRelationIdealWithUnit (h : AdmissibleRadii F R ε) {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hG : F.MemRelationIdealWithUnit R ε G) :
    IsWeightedRestricted R ε G := by
  obtain ⟨q, q', q0, hq, hq', hq0, rfl⟩ := hG
  refine isWeightedRestricted_add (isWeightedRestricted_add (isWeightedRestricted_sum _ _ h.radiusEpsWeight_nonneg fun i _ => isWeightedRestricted_mul (hq i) (isWeightedRestricted_relationSeries h i) h.radiusEpsWeight_nonneg)
    (isWeightedRestricted_sum _ _ h.radiusEpsWeight_nonneg fun i _ => isWeightedRestricted_mul (hq' i) (isWeightedRestricted_X _) h.radiusEpsWeight_nonneg) h.radiusEpsWeight_nonneg)
    (isWeightedRestricted_mul hq0 ?_ h.radiusEpsWeight_nonneg) h.radiusEpsWeight_nonneg
  rw [sub_eq_add_neg]
  exact isWeightedRestricted_add (isWeightedRestricted_X _) (isWeightedRestricted_neg (by simpa using (isWeightedRestricted_C (E := E) (m := F.m) (M1 := F.M1) (R := R) (ε := ε) 1))) h.radiusEpsWeight_nonneg

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m M1 : ℕ}

lemma radiusEpsWeight_mapDomain_inl (R ε : ℝ) (I : Fin m →₀ ℕ) :
    radiusEpsWeight (M1 := M1) R ε (Finsupp.mapDomain Sum.inl I) = R ^ I.degree := by
  unfold radiusEpsWeight
  rw [Finsupp.sum_mapDomain_index (fun i => by cases i <;> rfl) (fun i _ _ => by cases i <;> rfl),
    Finsupp.sum_mapDomain_index (fun i => by cases i <;> rfl) (fun i _ _ => by cases i <;> rfl)]
  simp [Finsupp.sum, Finsupp.degree_apply]

lemma isRestricted_restrictYZero {R ε : ℝ} (hR : 1 ≤ R) {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero f) := by
  intro δ hδ
  have hfin := (isWeightedRestricted_iff R ε f).1 hf δ hδ
  refine (hfin.preimage (Finsupp.mapDomain_injective Sum.inl_injective).injOn).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hI ⊢
  have h1 : coeff I (restrictYZero f) = f (Finsupp.mapDomain Sum.inl I) := rfl
  rw [h1] at hI
  rw [radiusEpsWeight_mapDomain_inl]
  exact hI.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))

lemma restrictYZero_X_inr (r : Fin M1) : restrictYZero (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  classical
  ext I
  show coeff (Finsupp.mapDomain Sum.inl I) (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0
  rw [coeff_X, if_neg]
  intro hI
  have := congrArg (fun J : Fin m ⊕ Fin M1 →₀ ℕ => J (Sum.inr r)) hI
  simp [Finsupp.mapDomain_of_notMem_range] at this

end
end WeightedTateAlgebra

namespace WeightedTateAlgebra
section
variable (σ : Type) (H : Type u) [NormedField H] [IsUltrametricDist H]

noncomputable def tateSubring : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H) where
  carrier := {f | Desingularization.NonarchimedeanAnalysis.IsRestricted (f : MvPowerSeries σ H)}
  mul_mem' ha hb := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul ha hb
  one_mem' := by simpa using (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) (1 : H))
  add_mem' ha hb := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add ha hb
  zero_mem' := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero
  neg_mem' ha := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg ha

variable {σ H}

lemma isClosed_tateSubring : IsClosed ((tateSubring σ H : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H)) : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H)) := by
  refine isClosed_iff_clusterPt.2 fun f hf => ?_
  show Desingularization.NonarchimedeanAnalysis.IsRestricted (f : MvPowerSeries σ H)
  intro δ hδ
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hf) (δ / 2) (half_pos hδ)
  refine ((hg : Desingularization.NonarchimedeanAnalysis.IsRestricted (g : MvPowerSeries σ H)) (δ / 2) (half_pos hδ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 : ‖coeff I (f : MvPowerSeries σ H) - coeff I (g : MvPowerSeries σ H)‖ < δ / 2 := by
    have := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_le_norm (f - g) I
    rw [dist_eq_norm] at hgf
    have e : coeff I ((f - g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H) : MvPowerSeries σ H) =
        coeff I (f : MvPowerSeries σ H) - coeff I (g : MvPowerSeries σ H) := by
      simp
    rw [e] at this; linarith
  have h2 := IsUltrametricDist.norm_add_le_max (coeff I (f : MvPowerSeries σ H) - coeff I (g : MvPowerSeries σ H))
    (coeff I (g : MvPowerSeries σ H))
  rw [sub_add_cancel] at h2
  by_contra h3
  push Not at h3
  have : max ‖coeff I (f : MvPowerSeries σ H) - coeff I (g : MvPowerSeries σ H)‖ ‖coeff I (g : MvPowerSeries σ H)‖
      < δ := max_lt (by linarith) (by linarith)
  linarith

abbrev TateAlgebra (σ : Type) (H : Type u) [NormedField H] [IsUltrametricDist H] : Type u := tateSubring σ H

instance instIsUltrametricDistTateAlgebra : IsUltrametricDist (TateAlgebra σ H) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g =>
    IsUltrametricDist.norm_add_le_max (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H) (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H)

instance instCompleteSpaceTateAlgebra [CompleteSpace H] : CompleteSpace (TateAlgebra σ H) :=
  (isClosed_tateSubring (σ := σ) (H := H)).completeSpace_coe

noncomputable def ofRestricted (f : MvPowerSeries σ H) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : TateAlgebra σ H :=
  ⟨⟨f, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.hasBoundedCoeffs_of_isRestricted hf⟩, hf⟩

noncomputable def toMvPowerSeries : TateAlgebra σ H →+* MvPowerSeries σ H :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H).val.toRingHom.comp (tateSubring σ H).subtype

lemma toMvPowerSeries_ofRestricted (f : MvPowerSeries σ H) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : toMvPowerSeries (ofRestricted f hf) = f := rfl

lemma norm_eq_supNorm (f : TateAlgebra σ H) : ‖f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (toMvPowerSeries f) := rfl

lemma norm_ofRestricted (f : MvPowerSeries σ H) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : ‖ofRestricted f hf‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := rfl

lemma isRestricted_toMvPowerSeries (f : TateAlgebra σ H) : Desingularization.NonarchimedeanAnalysis.IsRestricted (toMvPowerSeries f) := f.2

lemma toMvPowerSeries_injective : Function.Injective (toMvPowerSeries (σ := σ) (H := H)) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

lemma norm_one_le : ‖(1 : TateAlgebra σ H)‖ ≤ 1 := by
  rw [norm_eq_supNorm, map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]

noncomputable def constRingHom : H →+* TateAlgebra σ H where
  toFun c := ofRestricted (C c) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c)
  map_one' := toMvPowerSeries_injective (by simp [toMvPowerSeries_ofRestricted])
  map_mul' _ _ := toMvPowerSeries_injective (by simp [toMvPowerSeries_ofRestricted])
  map_zero' := toMvPowerSeries_injective (by simp [toMvPowerSeries_ofRestricted])
  map_add' _ _ := toMvPowerSeries_injective (by simp [toMvPowerSeries_ofRestricted])

lemma toMvPowerSeries_constRingHom (c : H) : toMvPowerSeries (constRingHom (σ := σ) c) = C c := rfl

lemma norm_constRingHom (c : H) : ‖constRingHom (σ := σ) c‖ = ‖c‖ := by
  rw [norm_eq_supNorm, toMvPowerSeries_constRingHom, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

noncomputable def coeffAddMonoidHom (J : σ →₀ ℕ) : TateAlgebra σ H →+ H :=
  (MvPowerSeries.coeff (R := H) J).toAddMonoidHom.comp (toMvPowerSeries (σ := σ) (H := H)).toAddMonoidHom

lemma coeffAddMonoidHom_apply (J : σ →₀ ℕ) (f : TateAlgebra σ H) : coeffAddMonoidHom J f = coeff J (toMvPowerSeries f) := rfl

lemma continuous_coeffAddMonoidHom (J : σ →₀ ℕ) : Continuous (coeffAddMonoidHom (σ := σ) (H := H) J) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by
    rw [one_mul, coeffAddMonoidHom_apply]
    exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_le_norm (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ H) J

lemma norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → TateAlgebra σ H) : ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (norm_one_le (σ := σ) (H := H))
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

lemma norm_pow_le (f : TateAlgebra σ H) (n : ℕ) : ‖f ^ n‖ ≤ ‖f‖ ^ n := by
  simpa using norm_prod_le (Finset.range n) (fun _ => f)

lemma summable_of_finite_setOf_le_norm [CompleteSpace H] {ι : Type*} {t : ι → TateAlgebra σ H}
    (h : ∀ δ : ℝ, 0 < δ → {i | δ ≤ ‖t i‖}.Finite) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rw [Filter.eventually_cofinite]
  simpa [dist_zero_right, not_lt] using h δ hδ

end

section
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] (I : Ideal R) [IsClosed (I : Set R)]

lemma isUltrametricDist_quotient : IsUltrametricDist (R ⧸ I) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨a, ha, ha'⟩ := Ideal.Quotient.norm_mk_lt x hδ
  obtain ⟨b, hb, hb'⟩ := Ideal.Quotient.norm_mk_lt y hδ
  have : x + y = Ideal.Quotient.mk I (a + b) := by rw [map_add, ha, hb]
  rw [this]
  calc ‖Ideal.Quotient.mk I (a + b)‖ ≤ ‖a + b‖ := Ideal.Quotient.norm_mk_le I _
    _ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < max ‖x‖ ‖y‖ + δ := by
      rcases le_total ‖a‖ ‖b‖ with h | h
      · rw [max_eq_right h]; exact hb'.trans_le (by gcongr; exact le_max_right _ _)
      · rw [max_eq_left h]; exact ha'.trans_le (by gcongr; exact le_max_left _ _)

lemma continuous_quotient_mk : Continuous (Ideal.Quotient.mk I) :=
  AddMonoidHomClass.continuous_of_bound (Ideal.Quotient.mk I) 1 fun f => by
    rw [one_mul]; exact Ideal.Quotient.norm_mk_le I _

end
end WeightedTateAlgebra

namespace WeightedTateAlgebra
section
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {m : ℕ}

lemma isRestricted_X (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (X l : MvPowerSeries (Fin m) K) := by
  classical
  intro δ hδ
  apply (Set.finite_singleton (Finsupp.single l 1)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  by_contra h
  rw [coeff_X, if_neg (by simpa using h), norm_zero] at hI; linarith

lemma isRestricted_frameCoord (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (frameCoord (H := K) l) := by
  unfold frameCoord; split_ifs
  · simpa using (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin m) (1 : K))
  · exact isRestricted_X l

lemma norm_coeff_frameCoord_le_one (l : Fin m) (I : Fin m →₀ ℕ) : ‖coeff I (frameCoord (H := K) l)‖ ≤ 1 := by
  classical
  unfold frameCoord; split_ifs
  · rw [coeff_one]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs <;> simp

lemma map_frameCoord {K' : Type u} [NormedField K'] (f : K →+* K') (l : Fin m) :
    MvPowerSeries.map f (frameCoord (H := K) l) = frameCoord (H := K') l := by
  unfold frameCoord; split_ifs
  · exact map_one _
  · exact MvPowerSeries.map_X f l

lemma isRestricted_sum_C_mul_frameCoord (c : Fin m → K) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ l', C (c l') * frameCoord (H := K) l') :=
  Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ fun l' _ =>
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')

lemma supNorm_sum_C_mul_frameCoord_le (c : Fin m → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ l', ‖c l'‖ ≤ B) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ l', C (c l') * frameCoord (H := K) l') ≤ B := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB fun I => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun l' _ => ?_
  rw [coeff_C_mul, norm_mul]
  calc ‖c l'‖ * ‖coeff I (frameCoord (H := K) l')‖ ≤ B * 1 :=
        mul_le_mul (h l') (norm_coeff_frameCoord_le_one l' I) (norm_nonneg _) hB
    _ = B := mul_one B

lemma sum_C_mul_sum_C_mul_frameCoord (δ : Fin m → K) (B : Matrix (Fin m) (Fin m) K) :
    ∑ l, C (δ l) * ∑ l', C (B l l') * frameCoord (H := K) l' = ∑ l', C (∑ l, δ l * B l l') * frameCoord (H := K) l' := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [map_sum, Finset.sum_mul]

lemma supNorm_map {K' : Type u} [NormedField K'] {σ : Type} (f : K →+* K') (hf : ∀ y, ‖f y‖ = ‖y‖)
    (g : MvPowerSeries σ K) : Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map f g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I; rw [coeff_map, hf]

end

lemma isRestricted_X_sub_one {K : Type u} [NormedField K] [IsUltrametricDist K] {m : ℕ} (l : Fin m) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (X l - 1 : MvPowerSeries (Fin m) K) :=
  Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub (isRestricted_X _) (by simpa using (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin m) (1 : K)))

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {m : ℕ} {x : Fin m → P}

lemma evalTsum_sum (hx : ∀ l, ‖x l‖ ≤ 1) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero x
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hx (hf b (Finset.mem_insert_self _ _))
        (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma evalTsum_frameCoord (hm : 0 < m) (hx0 : x ⟨0, hm⟩ = 1) (l : Fin m) : Desingularization.NonarchimedeanAnalysis.evalTsum x (frameCoord (H := P) l) = x l := by
  unfold frameCoord; split_ifs with h
  · have : l = ⟨0, hm⟩ := Fin.ext h
    rw [this, hx0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X x l

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ)

lemma admissibleRadii_one_half : AdmissibleRadii F 1 (1 / 2) := ⟨le_rfl, by norm_num, by norm_num, by simpa using F.ρ_lt⟩

lemma isRestricted_relationsAtZero (i : Fin F.nf) : Desingularization.NonarchimedeanAnalysis.IsRestricted (F.relationsAtZero i) :=
  isRestricted_restrictYZero le_rfl (isWeightedRestricted_relationSeries (admissibleRadii_one_half F) i)

lemma isRestricted_X_zero_sub_one {K : Type u} [NormedField K] [IsUltrametricDist K] :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) K) := isRestricted_X_sub_one _

lemma norm_le_residueNormModXZeroSubOne_sum_C_mul_frameCoord {Pf : Type u} [NormedField Pf] [IsUltrametricDist Pf] [CompleteSpace Pf] {ι : E →+* Pf}
    {x : Fin F.m → Pf} (hι : ∀ y, ‖ι y‖ = ‖y‖) (hFV : IsFrameValues p F ι x) (hF0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0)
    (b : Fin F.m → E) (l : Fin F.m) : ‖b l‖ ≤ F.residueNormModXZeroSubOne (RingHom.id E) (∑ l', C (b l') * frameCoord (H := E) l') := by
  have hx := hFV.2.1
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne
  have : Nonempty {q : (Fin F.nf → MvPowerSeries (Fin F.m) E) × MvPowerSeries (Fin F.m) E //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} := ⟨⟨(0, 0), fun _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero⟩⟩
  refine le_ciInf fun q => ?_
  have hq1 := q.2.1
  have hq2 := q.2.2
  simp only [MvPowerSeries.map_id, RingHom.id_apply]
  set W := ∑ l', C (b l') * frameCoord (H := E) l' + ∑ i, q.1.1 i * F.relationsAtZero i + q.1.2 * (X ⟨0, F.m_pos⟩ - 1) with hW
  have hWr : Desingularization.NonarchimedeanAnalysis.IsRestricted W := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (isRestricted_sum_C_mul_frameCoord b)
    (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ fun i _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hq1 i) (isRestricted_relationsAtZero F i)))
    (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul hq2 (isRestricted_X_zero_sub_one F))
  have hmr : ∀ g : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted g → Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map ι g) :=
    fun g hg => Desingularization.LogResolution.DeckTransformations.HullTensorLift.isRestricted_map ι hι hg
  have hmapW : MvPowerSeries.map ι W = ∑ l', C (ι (b l')) * frameCoord (H := Pf) l' +
      ∑ i, MvPowerSeries.map ι (q.1.1 i) * MvPowerSeries.map ι (F.relationsAtZero i) +
      MvPowerSeries.map ι q.1.2 * (X ⟨0, F.m_pos⟩ - 1) := by
    simp only [hW, map_add, map_sum, map_mul, map_sub, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C, map_frameCoord]
  have rA : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ l', C (ι (b l')) * frameCoord (H := Pf) l') := isRestricted_sum_C_mul_frameCoord _
  have rB : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i, MvPowerSeries.map ι (q.1.1 i) * MvPowerSeries.map ι (F.relationsAtZero i)) :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ fun i _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hmr _ (hq1 i)) (hmr _ (isRestricted_relationsAtZero F i))
  have rC : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map ι q.1.2 * (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) Pf)) :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hmr _ hq2) (isRestricted_X_zero_sub_one F)
  have eA : Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ l', C (ι (b l')) * frameCoord (H := Pf) l') = ∑ l', ι (b l') * x l' := by
    rw [evalTsum_sum hx _ _ fun l' _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      evalTsum_frameCoord F.m_pos hFV.1]
  have eB : Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ i, MvPowerSeries.map ι (q.1.1 i) * MvPowerSeries.map ι (F.relationsAtZero i)) = 0 := by
    rw [evalTsum_sum hx _ _ fun i _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hmr _ (hq1 i)) (hmr _ (isRestricted_relationsAtZero F i))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hx (hmr _ (hq1 i)) (hmr _ (isRestricted_relationsAtZero F i))]
    have := hF0 i; unfold evalFrame at this; rw [this, mul_zero]
  have eC : Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι q.1.2 * (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) Pf)) = 0 := by
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hx (hmr _ hq2) (isRestricted_X_zero_sub_one F),
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hx (isRestricted_X _) (by simpa using (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin F.m) (1 : Pf))),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one, hFV.1, sub_self, mul_zero]
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι W) = ∑ l', ι (b l') * x l' := by
    rw [hmapW, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add rA rB) rC,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hx rA rB, eA, eB, eC, add_zero, add_zero]
  calc ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖ := hFV.2.2 b l
    _ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι W)‖ := by rw [hev]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map ι W) :=
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hx _ (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.hasBoundedCoeffs_of_isRestricted (hmr _ hWr))
    _ = Desingularization.NonarchimedeanAnalysis.supNorm W := supNorm_map ι hι W

end
end WeightedTateAlgebra

namespace WeightedTateAlgebra

lemma radiusEpsWeight_eq_prod {m M1 : ℕ} (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    radiusEpsWeight R ε I = ∏ i ∈ I.support, (Sum.elim (fun _ => R) (fun _ => ε) i) ^ I i := by
  unfold radiusEpsWeight Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp

instance instIsClosedClosure {R : Type u} [NormedCommRing R] (I : Ideal R) : IsClosed (I.closure : Set R) := by
  rw [Ideal.coe_closure]; exact isClosed_closure

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E] [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m M1 : ℕ}

lemma exists_evalAtRing_mk_eq_mk_evalSubst (T₁ : E →+* H) (hT₁ : ∀ y, ‖T₁ y‖ ≤ ‖y‖)
    (zs : Fin m ⊕ Fin M1 → MvPowerSeries (Fin m) H) (hzr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (zs i)) {R ε : ℝ}
    (hX : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (zs (Sum.inl l)) ≤ R) (hY : ∀ r, Desingularization.NonarchimedeanAnalysis.supNorm (zs (Sum.inr r)) ≤ ε)
    (J : Ideal (TateAlgebra (Fin m) H)) (G : MvPowerSeries (Fin m ⊕ Fin M1) E) (hG : IsWeightedRestricted R ε G) :
    ∃ S : TateAlgebra (Fin m) H, toMvPowerSeries S = evalSubst (MvPowerSeries.map T₁ G) zs ∧
      evalAtRing (fun i => Ideal.Quotient.mk J.closure (ofRestricted (zs i) (hzr i)))
        (MvPowerSeries.map (((Ideal.Quotient.mk J.closure).comp constRingHom).comp T₁) G) =
        Ideal.Quotient.mk J.closure S := by
  classical
  set zT : Fin m ⊕ Fin M1 → TateAlgebra (Fin m) H := fun i => ofRestricted (zs i) (hzr i) with hzT
  set tt : (Fin m ⊕ Fin M1 →₀ ℕ) → TateAlgebra (Fin m) H := fun I => constRingHom (T₁ (G I)) * I.prod fun i e => zT i ^ e with htt
  have hbound : ∀ I, ‖tt I‖ ≤ ‖G I‖ * radiusEpsWeight R ε I := by
    intro I
    calc ‖tt I‖ ≤ ‖constRingHom (σ := Fin m) (T₁ (G I))‖ * ‖I.prod fun i e => zT i ^ e‖ := norm_mul_le _ _
      _ ≤ ‖G I‖ * radiusEpsWeight R ε I := by
        rw [norm_constRingHom]
        refine mul_le_mul (hT₁ _) ?_ (norm_nonneg _) (norm_nonneg _)
        rw [radiusEpsWeight_eq_prod, Finsupp.prod]
        refine (norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
        refine (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
        cases i with
        | inl l => exact hX l
        | inr r => exact hY r
  have hsum : Summable tt := summable_of_finite_setOf_le_norm fun δ hδ =>
    ((isWeightedRestricted_iff R ε G).1 hG δ hδ).subset fun I hI => (show δ ≤ ‖tt I‖ from hI).trans (hbound I)
  refine ⟨∑' I, tt I, ?_, ?_⟩
  · ext J'
    have h1 := (hsum.hasSum.map (coeffAddMonoidHom (σ := Fin m) (H := H) J') (continuous_coeffAddMonoidHom J')).tsum_eq
    rw [← coeffAddMonoidHom_apply, ← h1]
    show ∑' I, coeffAddMonoidHom J' (tt I) = ∑' I, (MvPowerSeries.map T₁ G) I * (∏ i ∈ I.support, zs i ^ I i) J'
    refine tsum_congr fun I => ?_
    rw [coeffAddMonoidHom_apply, htt, map_mul, toMvPowerSeries_constRingHom, coeff_C_mul, map_finsuppProd]
    simp only [map_pow, hzT, toMvPowerSeries_ofRestricted]
    rfl
  · unfold evalAtRing
    rw [← (hsum.hasSum.map (Ideal.Quotient.mk J.closure) (continuous_quotient_mk J.closure)).tsum_eq]
    refine tsum_congr fun I => ?_
    simp only [Function.comp_apply, htt, map_mul, map_finsuppProd, map_pow, coeff_map, RingHom.comp_apply, hzT]
    rfl

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ)
  {H : Type u} [NormedField H] [IsUltrametricDist H] (T₂ : E →+* H) (hT₂ : ∀ y, ‖T₂ y‖ = ‖y‖)

noncomputable def generatorXZeroSubOne : TateAlgebra (Fin F.m) H :=
  ofRestricted (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) H) (isRestricted_X_sub_one _)

noncomputable def generatorRelation (i : Fin F.nf) : TateAlgebra (Fin F.m) H :=
  ofRestricted (MvPowerSeries.map T₂ (F.relationsAtZero i)) (Desingularization.LogResolution.DeckTransformations.HullTensorLift.isRestricted_map T₂ hT₂ (isRestricted_relationsAtZero F i))

noncomputable def idealGenerator (o : Option (Fin F.nf)) : TateAlgebra (Fin F.m) H := o.elim (generatorXZeroSubOne F) (generatorRelation F T₂ hT₂)

lemma toMvPowerSeries_idealGenerator_none : toMvPowerSeries (idealGenerator F T₂ hT₂ none) = (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) H) := rfl

lemma toMvPowerSeries_idealGenerator_some (i : Fin F.nf) : toMvPowerSeries (idealGenerator F T₂ hT₂ (some i)) = MvPowerSeries.map T₂ (F.relationsAtZero i) := rfl

noncomputable def frameIdeal : Ideal (TateAlgebra (Fin F.m) H) := Ideal.span (Set.range (idealGenerator F T₂ hT₂))

lemma residueNormModXZeroSubOne_le_supNorm {H' : Type u} [NormedField H'] (T : E →+* H') (g : MvPowerSeries (Fin F.m) H')
    (q : Fin F.nf → MvPowerSeries (Fin F.m) H') (q0 : MvPowerSeries (Fin F.m) H') (hq : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i))
    (hq0 : Desingularization.NonarchimedeanAnalysis.IsRestricted q0) :
    F.residueNormModXZeroSubOne T g ≤ Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q i * MvPowerSeries.map T (F.relationsAtZero i) + q0 * (X ⟨0, F.m_pos⟩ - 1)) := by
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne
  have hb : BddBelow (Set.range fun q : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H') × MvPowerSeries (Fin F.m) H' //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} =>
      Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1.1 i * MvPowerSeries.map T (F.relationsAtZero i) + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))) :=
    ⟨0, fun _ ⟨q, hq⟩ => hq ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _⟩
  exact ciInf_le hb ⟨(q, q0), hq, hq0⟩

lemma mk_eq_zero_of_residueNormModXZeroSubOne_eq_zero (S : TateAlgebra (Fin F.m) H) (hS : F.residueNormModXZeroSubOne T₂ (toMvPowerSeries S) = 0) :
    Ideal.Quotient.mk (frameIdeal F T₂ hT₂).closure S = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← SetLike.mem_coe, Ideal.coe_closure, Metric.mem_closure_iff]
  intro δ hδ
  have hlt : F.residueNormModXZeroSubOne T₂ (toMvPowerSeries S) < δ := hS ▸ hδ
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne at hlt
  have : Nonempty {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} :=
    ⟨⟨(0, 0), fun _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero⟩⟩
  obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨-(∑ i, ofRestricted (q.1.1 i) (q.2.1 i) * idealGenerator F T₂ hT₂ (some i) + ofRestricted q.1.2 q.2.2 * idealGenerator F T₂ hT₂ none), ?_, ?_⟩
  · rw [SetLike.mem_coe]
    exact (Ideal.neg_mem_iff _).2 (Ideal.add_mem _ (Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨some i, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨none, rfl⟩)))
  · rw [dist_eq_norm, norm_eq_supNorm]
    have e : toMvPowerSeries (S - -(∑ i, ofRestricted (q.1.1 i) (q.2.1 i) * idealGenerator F T₂ hT₂ (some i) +
        ofRestricted q.1.2 q.2.2 * idealGenerator F T₂ hT₂ none)) = toMvPowerSeries S + ∑ i, q.1.1 i * MvPowerSeries.map T₂ (F.relationsAtZero i) +
        q.1.2 * (X ⟨0, F.m_pos⟩ - 1) := by
      simp only [map_sub, map_neg, map_add, map_sum, map_mul, toMvPowerSeries_ofRestricted, toMvPowerSeries_idealGenerator_none, toMvPowerSeries_idealGenerator_some]
      ring
    rw [e]; exact hq

lemma residueNormModXZeroSubOne_le_of_mk_eq_zero (S : TateAlgebra (Fin F.m) H) (h0 : Ideal.Quotient.mk (frameIdeal F T₂ hT₂).closure S = 0)
    (δ : ℝ) (hδ : 0 < δ) : F.residueNormModXZeroSubOne T₂ (toMvPowerSeries S) ≤ δ := by
  classical
  rw [Ideal.Quotient.eq_zero_iff_mem, ← SetLike.mem_coe, Ideal.coe_closure] at h0
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 h0 δ hδ
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (SetLike.mem_coe.1 hy)
  have e : toMvPowerSeries S + ∑ i, -toMvPowerSeries (c (some i)) * MvPowerSeries.map T₂ (F.relationsAtZero i) +
      -toMvPowerSeries (c none) * (X ⟨0, F.m_pos⟩ - 1) = toMvPowerSeries (S - y) := by
    rw [← hc, Fintype.sum_option]
    simp only [map_sub, map_add, map_sum, map_mul, toMvPowerSeries_idealGenerator_none, toMvPowerSeries_idealGenerator_some, Finset.sum_neg_distrib, neg_mul]
    ring
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (toMvPowerSeries S + ∑ i, -toMvPowerSeries (c (some i)) * MvPowerSeries.map T₂ (F.relationsAtZero i) +
      -toMvPowerSeries (c none) * (X ⟨0, F.m_pos⟩ - 1)) ≤ δ := by
    rw [e, ← norm_eq_supNorm, ← dist_eq_norm]; exact hdist.le
  exact (residueNormModXZeroSubOne_le_supNorm F T₂ _ _ _ (fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg (isRestricted_toMvPowerSeries _))
    (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg (isRestricted_toMvPowerSeries _))).trans hle

end
end WeightedTateAlgebra

variable (p : ℕ)

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedTateAlgebra in
theorem anchorsEqOfClosePIndepValues_of_transfer_subst_orthonormal (hTR : ExistsTransferRadiusPIndepValues.{u} p) (hSL : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (hOS : OrthonormalXZeroEqOneOfIsometry.{u} p) : AnchorsEqOfClosePIndepValues.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x hsph hι hFV hInd hF0 hnorm
  have hρ'1 : max F.ρ 0 < 1 := max_lt F.ρ_lt one_pos
  have hρ'0 : 0 ≤ max F.ρ 0 := le_max_right _ _
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 / (1 + max F.ρ 0) := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hR1 : 1 < R := by rw [hRdef, lt_div_iff₀ (by linarith)]; linarith
  have hρR : F.ρ * R < 1 := by
    calc F.ρ * R ≤ max F.ρ 0 * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le
      _ < 1 := by rw [hRdef, mul_div_assoc', div_lt_one (by linarith)]; linarith
  obtain ⟨R', ε₀, hR'1, hR'R, hε₀, hε₀ε, hT⟩ :=
    hTR E Pf κ F ι x R (1 / 2) hι hFV hInd hF0 hnorm hR1 (by norm_num) (by norm_num) hρR
  have hρR' : F.ρ * R' < 1 := by
    rcases le_total 0 F.ρ with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR'R h) hρR
    · nlinarith
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = 1 + ∑ l, ∑ l', ‖F.M⁻¹ l l'‖ := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ l, ∑ l', ‖F.M⁻¹ l l'‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBm0 : 0 < Bm := by rw [hBm]; linarith
  have hBle : ∀ l l', ‖F.M⁻¹ l l'‖ ≤ Bm := fun l l' => by
    have h1 : ‖F.M⁻¹ l l'‖ ≤ ∑ l', ‖F.M⁻¹ l l'‖ :=
      Finset.single_le_sum (f := fun l' => ‖F.M⁻¹ l l'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l')
    have h2 : ∑ l', ‖F.M⁻¹ l l'‖ ≤ ∑ l, ∑ l', ‖F.M⁻¹ l l'‖ :=
      Finset.single_le_sum (f := fun l => ∑ l', ‖F.M⁻¹ l l'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    rw [hBm]; linarith
  have hdet : IsUnit F.M.det := by
    rw [Matrix.det_of_lowerTriangular F.M (fun i j hij => F.tri i j (OrderDual.toDual_lt_toDual.1 hij))]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (F.diag a).2)
  have hInvMulM : F.M⁻¹ * F.M = 1 := Matrix.nonsing_inv_mul _ hdet
  refine ⟨R', ε₀ / Bm, hR'1, div_pos hε₀ hBm0, ?_⟩
  intro H _ _ _ T₁ T₂ hTT hT0 hLink hN hδa r l
  have hT₂iso : ∀ y, ‖T₂ y‖ = ‖y‖ := fun y => (hTT y).2
  have hB2 : F.M⁻¹.map T₂ * F.M.map T₂ = 1 := by
    rw [← Matrix.map_mul, hInvMulM, Matrix.map_one _ (map_zero T₂) (map_one T₂)]
  have hM2inv : (F.M.map T₂)⁻¹ = F.M⁻¹.map T₂ := Matrix.inv_eq_left_inv hB2
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin F.M1 → Fin F.m → H,
      ∀ r l', γ r l' = ∑ l, (T₂ (F.a r l) - T₁ (F.a r l)) * (F.M.map T₂)⁻¹ l l' := ⟨_, fun _ _ => rfl⟩
  have hγle : ∀ r l', ‖γ r l'‖ ≤ ε₀ := by
    intro r l'
    rw [hγ]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε₀.le fun l _ => ?_
    rw [norm_mul, hM2inv, Matrix.map_apply, hT₂iso, norm_sub_rev]
    calc ‖T₁ (F.a r l) - T₂ (F.a r l)‖ * ‖F.M⁻¹ l l'‖ ≤ (ε₀ / Bm) * Bm :=
          mul_le_mul (hδa r l) (hBle l l') (norm_nonneg _) (div_pos hε₀ hBm0).le
      _ = ε₀ := div_mul_cancel₀ _ hBm0.ne'
  set zs : Fin F.m ⊕ Fin F.M1 → MvPowerSeries (Fin F.m) H :=
    Sum.elim (fun l => ∑ l', C (((F.M.map T₁) * (F.M.map T₂)⁻¹) l l') * frameCoord l')
      (fun r => ∑ l, C (T₂ (F.a r l) - T₁ (F.a r l)) * ∑ l', C ((F.M.map T₂)⁻¹ l l') * frameCoord l') with hzs
  have hzY' : ∀ r, zs (Sum.inr r) = ∑ l', C (γ r l') * frameCoord (H := H) l' := fun r => by
    rw [hzs, Sum.elim_inr, sum_C_mul_sum_C_mul_frameCoord]
    exact Finset.sum_congr rfl fun l' _ => by rw [hγ]
  have hzr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (zs i) := by
    intro i
    cases i with
    | inl l => exact isRestricted_sum_C_mul_frameCoord _
    | inr r => rw [hzY' r]; exact isRestricted_sum_C_mul_frameCoord _
  have hzXb : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (zs (Sum.inl l)) ≤ R' := fun l =>
    supNorm_sum_C_mul_frameCoord_le _ (by linarith) (fun l' => hN l l')
  have hzYb : ∀ r, Desingularization.NonarchimedeanAnalysis.supNorm (zs (Sum.inr r)) ≤ ε₀ := fun r => by
    rw [hzY' r]; exact supNorm_sum_C_mul_frameCoord_le _ hε₀.le (hγle r)
  have hkill0 := hSL E κ F H T₁ T₂ R' (1 / 2) hTT hT0 hLink hρR' (by norm_num) hN
    (fun r l' => by rw [← hγ]; exact (hγle r l').trans hε₀ε)
  let _ : IsUltrametricDist (TateAlgebra (Fin F.m) H ⧸ (frameIdeal F T₂ hT₂iso).closure) := isUltrametricDist_quotient _
  have hone : ‖(1 : TateAlgebra (Fin F.m) H ⧸ (frameIdeal F T₂ hT₂iso).closure)‖ ≤ 1 := by
    rw [← map_one (Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure)]
    exact (Ideal.Quotient.norm_mk_le _ _).trans norm_one_le
  have hpow : ∀ y : TateAlgebra (Fin F.m) H ⧸ (frameIdeal F T₂ hT₂iso).closure, ‖y ^ p‖ ≤ ‖y‖ ^ p := by
    intro y
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simpa using hone
    · exact norm_pow_le' y hp
  have hT₁' : ∀ y, ‖(((Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure).comp (constRingHom (σ := Fin F.m))).comp T₁) y‖ ≤ ‖y‖ :=
    fun y => (Ideal.Quotient.norm_mk_le _ _).trans (by rw [norm_constRingHom, (hTT y).1])
  have hzXn : ∀ l, ‖Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure (ofRestricted (zs (Sum.inl l)) (hzr _))‖ ≤ R' := fun l =>
    (Ideal.Quotient.norm_mk_le _ _).trans (by rw [norm_ofRestricted]; exact hzXb l)
  have hzYn : ∀ r, ‖Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure (ofRestricted (zs (Sum.inr r)) (hzr _))‖ ≤ ε₀ := fun r =>
    (Ideal.Quotient.norm_mk_le _ _).trans (by rw [norm_ofRestricted]; exact hzYb r)
  have hkill : ∀ G, F.MemRelationIdealWithUnit R' (1 / 2) G →
      evalAtRing (fun i => Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure (ofRestricted (zs i) (hzr i)))
        (MvPowerSeries.map (((Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure).comp (constRingHom (σ := Fin F.m))).comp T₁) G)
        = 0 := by
    intro G hG
    have hGT : IsWeightedRestricted R' (1 / 2) G := isWeightedRestricted_of_memRelationIdealWithUnit ⟨hR'1.le, by norm_num, by norm_num, hρR'⟩ hG
    obtain ⟨S, hS1, hS2⟩ := exists_evalAtRing_mk_eq_mk_evalSubst T₁ (fun y => (hTT y).1.le) zs hzr hzXb
      (fun r => (hzYb r).trans hε₀ε) (frameIdeal F T₂ hT₂iso) G hGT
    refine hS2.trans (mk_eq_zero_of_residueNormModXZeroSubOne_eq_zero F T₂ hT₂iso S ?_)
    rw [hS1]; exact hkill0 G hG
  have hYr := hT (TateAlgebra (Fin F.m) H ⧸ (frameIdeal F T₂ hT₂iso).closure) hone hpow
    (((Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure).comp (constRingHom (σ := Fin F.m))).comp T₁)
    (fun i => Ideal.Quotient.mk (frameIdeal F T₂ hT₂iso).closure (ofRestricted (zs i) (hzr i))) hT₁' hzXn hzYn hkill
    (X (Sum.inr r)) (isWeightedRestricted_X _) (by rw [restrictYZero_X_inr]; simp [evalFrame, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero])
  have hev : ∀ {Q : Type u} [NormedCommRing Q] (w : Fin F.m ⊕ Fin F.M1 → Q) (T : E →+* Q),
      evalAtRing w (MvPowerSeries.map T (X (Sum.inr r))) = w (Sum.inr r) := by
    intro Q _ w T
    classical
    rw [MvPowerSeries.map_X]
    unfold evalAtRing
    refine (tsum_eq_single (Finsupp.single (Sum.inr r) 1) fun I hI => ?_).trans ?_
    · rw [coeff_X, if_neg hI, zero_mul]
    · rw [coeff_X, if_pos rfl, one_mul, Finsupp.prod_single_index (by simp), pow_one]
  rw [hev] at hYr
  have hres : ∀ δ : ℝ, 0 < δ → F.residueNormModXZeroSubOne T₂ (zs (Sum.inr r)) ≤ δ := fun δ hδ =>
    residueNormModXZeroSubOne_le_of_mk_eq_zero F T₂ hT₂iso _ hYr δ hδ
  have hON := hOS E κ F hsph H T₂ hT₂iso
  have hγ0 : ∀ l', γ r l' = 0 := by
    intro l'
    have h1 := hON F.m (fun l => frameCoord (H := E) l) (fun l => ⟨norm_coeff_frameCoord_le_one l, isRestricted_frameCoord l⟩)
      (fun b l => norm_le_residueNormModXZeroSubOne_sum_C_mul_frameCoord F hι hFV hF0 b l) (γ r) l'
    simp only [map_frameCoord] at h1
    rw [← hzY' r] at h1
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
    rw [zero_add]; exact h1.trans (hres δ hδ)
  have key : Matrix.vecMul (fun l => T₂ (F.a r l) - T₁ (F.a r l)) ((F.M.map T₂)⁻¹) = 0 :=
    funext fun l' => by rw [Pi.zero_apply, ← hγ0 l', hγ]; rfl
  have key2 := congrArg (fun w => Matrix.vecMul w (F.M.map T₂)) key
  simp only [Matrix.vecMul_vecMul, hM2inv, hB2, Matrix.vecMul_one, Matrix.zero_vecMul] at key2
  exact (sub_eq_zero.1 (congrFun key2 l)).symm

theorem anchorsEqOfClosePIndepValues : AnchorsEqOfClosePIndepValues.{u} p := anchorsEqOfClosePIndepValues_of_transfer_subst_orthonormal p (existsTransferRadiusPIndepValues p) (residueNormSubstEqZeroXZeroEqOne p) (orthonormalXZeroEqOneOfIsometry p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

import Desingularization.LogResolution.AdditivePolynomials.FrameEvaluation
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {κ E : Type u} [Field κ] [Field E] {M : ℕ} (φ₁ : κ →+* E) (I : Ideal (MvPolynomial (Fin M) κ))

lemma X_mul_mem_span_image (i : Fin M) (y : MvPolynomial (Fin M) E) (hy : y ∈ Submodule.span E (map φ₁ '' (I : Set _))) :
    X i * y ∈ Submodule.span E (map φ₁ '' (I : Set _)) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨G, hG, rfl⟩ := hz
    exact Submodule.subset_span ⟨X i * G, I.mul_mem_left _ hG, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

lemma mul_mem_span_image (a y : MvPolynomial (Fin M) E) (hy : y ∈ Submodule.span E (map φ₁ '' (I : Set _))) :
    a * y ∈ Submodule.span E (map φ₁ '' (I : Set _)) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ c hy
  | add a b ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | mul_X a i ha => rw [mul_comm a, mul_assoc]; exact X_mul_mem_span_image φ₁ I i _ ha

lemma mem_span_image_of_mem_map_ideal (y : MvPolynomial (Fin M) E) (hy : y ∈ I.map (map φ₁)) :
    y ∈ Submodule.span E (map φ₁ '' (I : Set _)) := by
  rw [Ideal.map] at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => simp
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_eq_mul]; exact mul_mem_span_image φ₁ I c a ha

lemma mem_span_image_subalgebra_of_mem_map_ideal (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (hCb : ∀ G ∈ I, G ∈ Cb)
    (y : MvPolynomial (Fin M) E) (hy : y ∈ I.map (map φ₁)) :
    y ∈ Submodule.span E (map φ₁ '' (Cb : Set _)) :=
  Submodule.span_mono (Set.image_mono fun G hG => hCb G hG) (mem_span_image_of_mem_map_ideal φ₁ I y hy)
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)

def EvalSmallIffMemMapIdeal (U : FramedSeriesSetting k p η j) (red : U.O → E) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) : Prop :=
  ∀ (G : MvPolynomial (Fin U.M) U.O), (∀ α, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((G.coeff α : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) →
    ∀ Gb : MvPolynomial (Fin U.M) E, (∀ α, Gb.coeff α = red (G.coeff α)) →
    (‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      Gb ∈ U.I.map (MvPolynomial.map φ₁))

lemma norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal (hL : EvalSmallIffMemMapIdeal U red φ₁) (T : MvPolynomial (Fin U.M) (integralSubring U)) :
    ‖eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) T‖ < 1 ↔
      map (reductionHom hred) T ∈ U.I.map (map φ₁) := by
  have h := hL (map (integralSubring U).subtype T) (fun α => by rw [coeff_map]; exact (T.coeff α).2)
    (map (reductionHom hred) T) (fun α => by rw [coeff_map, coeff_map]; rfl)
  rw [eval₂_map] at h
  exact h

lemma eval₂_map_integralTaylorHom (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) (map (integralTaylorHom U) G) = U.jA (evalFrame U G) := by
  have key : ((eval₂Hom (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a))).comp (map (integralTaylorHom U)) :
      MvPolynomial (Fin U.M) (coeffValuationSubring U.K') →+* U.OO) = U.jA.comp (eval₂Hom (algebraMapOfValuationSubring U) (framePoint U)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ofAdjoinRange_algebraMapOfValuationSubring, coe_integralTaylorHom]
    · intro a; simp
  exact congrArg (fun f => f G) key

lemma map_reductionHom_map_integralTaylorHom (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
    (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : map (reductionHom hred) (map (integralTaylorHom U) G) = map φ₁ (reduceCoeffs U.K' G) := by
  have hf : (reductionHom hred).comp (integralTaylorHom U) = φ₁.comp (IsLocalRing.residue (coeffValuationSubring U.K')) :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, reductionHom_apply, coe_integralTaylorHom, hφ]
  rw [map_map, reduceCoeffs, map_map, hf]
end
section
variable {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]

lemma norm_sum_lt_one_of_isUltrametricDist {ι : Type*} (s : Finset ι) (f : ι → G) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_lt_one_of_isUltrametricDist {a b : G} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

lemma norm_sub_sum_lt_one_of_congr (H : U.OO ≃+* U.OO) (hH : ∀ f, ‖H f‖ = ‖f‖) {s : ℕ} (c : Fin s → integralSubring U)
    (a a' : U.AA) (b b' : Fin s → U.AA) (ha : ‖((a - a' : U.AA) : P)‖ < 1)
    (hb : ∀ i, ‖((b i - b' i : U.AA) : P)‖ < 1)
    (h : ‖H (U.jA a) - ∑ i, U.jO (c i) * U.jA (b i)‖ < 1) :
    ‖H (U.jA a') - ∑ i, U.jO (c i) * U.jA (b' i)‖ < 1 := by
  have e : H (U.jA a') - ∑ i, U.jO (c i) * U.jA (b' i) =
      (H (U.jA a) - ∑ i, U.jO (c i) * U.jA (b i)) - H (U.jA (a - a')) +
        ∑ i, U.jO (c i) * U.jA (b i - b' i) := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine norm_add_lt_one_of_isUltrametricDist (by
    rw [sub_eq_add_neg]
    exact norm_add_lt_one_of_isUltrametricDist h (by rw [norm_neg, hH]; exact (norm_ofAdjoinRange_le U _).trans_lt ha)) ?_
  refine norm_sum_lt_one_of_isUltrametricDist _ _ fun i _ => ?_
  exact lt_of_le_of_lt (norm_mul_le _ _) (by
    calc ‖U.jO (c i)‖ * ‖U.jA (b i - b' i)‖ ≤ 1 * ‖U.jA (b i - b' i)‖ :=
          mul_le_mul_of_nonneg_right (norm_ofBoundedSeries_le_one U (c i)) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact (norm_ofAdjoinRange_le U _).trans_lt (hb i))
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.InitialSpans
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_map_subtype_eq_of_norm_coeff_le_one {ι : Type*} (G : MvPolynomial ι P) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G0 : MvPolynomial ι (normValuationSubring P), G0.map (normValuationSubring P).subtype = G := by
  classical
  refine ⟨∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, mem_normValuationSubring_iff.2 (hG I)⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.map_monomial]; rfl

lemma exists_coeff_ne_zero_norm_maximal {ι : Type*} {r : ℕ} (c : Fin r → MvPolynomial ι P)
    (h : ∃ i, c i ≠ 0) : ∃ i0 I0, (c i0).coeff I0 ≠ 0 ∧ ∀ i I, ‖(c i).coeff I‖ ≤ ‖(c i0).coeff I0‖ := by
  classical
  obtain ⟨i1, hi1⟩ := h
  set s := Finset.univ.sigma (fun i => (c i).support)
  have hs : s.Nonempty := by
    obtain ⟨I1, hI1⟩ := (MvPolynomial.ne_zero_iff.1 hi1)
    exact ⟨⟨i1, I1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hI1⟩⟩
  obtain ⟨⟨i0, I0⟩, hmem, hmax⟩ := Finset.exists_max_image s (fun p => ‖(c p.1).coeff p.2‖) hs
  refine ⟨i0, I0, MvPolynomial.mem_support_iff.1 (Finset.mem_sigma.1 hmem).2, fun i I => ?_⟩
  by_cases hI : (c i).coeff I = 0
  · rw [hI, norm_zero]; exact norm_nonneg _
  · exact hmax ⟨i, I⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hI⟩)

lemma algebraicIndependent_reduction_of_norm_coeff_le {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffsNormLeOne (z i))
    (hc : ∀ (G : MvPolynomial ι P) I, ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval z G)‖) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (z i)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro Gb hGb
  obtain ⟨G0, rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
  obtain ⟨hint, hred⟩ := reduction_aeval hz G0
  rw [← hred] at hGb
  have hlt := (reduction_eq_zero_iff hint).1 hGb
  ext I
  obtain ⟨J, hJ⟩ := hc (G0.map (normValuationSubring P).subtype) I
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff_norm_lt_one]
  rw [MvPolynomial.coeff_map] at hJ
  exact lt_of_le_of_lt hJ (hlt J)

lemma exists_norm_coeff_le_of_algebraicIndependent_reduction {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffsNormLeOne (z i))
    (hind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (z i))) (G : MvPolynomial ι P) (I) :
    ∃ J, ‖G.coeff I‖ ≤ ‖coeff J (MvPolynomial.aeval z G)‖ := by
  classical
  by_cases hG : G = 0
  · exact ⟨0, by simp [hG]⟩
  obtain ⟨_, I0, hI0, hmax⟩ := exists_coeff_ne_zero_norm_maximal (fun _ : Fin 1 => G) ⟨0, hG⟩
  set c0 := G.coeff I0
  have hle : ∀ K, ‖(c0⁻¹ • G).coeff K‖ ≤ 1 := fun K => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax 0 K) (norm_nonneg _)
  obtain ⟨G0, hG0⟩ := exists_map_subtype_eq_of_norm_coeff_le_one _ hle
  obtain ⟨hint, hred⟩ := reduction_aeval hz G0
  have hne : G0.map (IsLocalRing.residue (normValuationSubring P)) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.coeff I0) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff_norm_lt_one] at h1
    have e : ((G0.coeff I0 : normValuationSubring P) : P) = 1 := by
      have h2 := congrArg (MvPolynomial.coeff I0) hG0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hI0] at h2
      exact h2
    rw [e, norm_one] at h1; exact lt_irrefl _ h1
  have hne2 : reduction (MvPolynomial.aeval z (G0.map (normValuationSubring P).subtype)) ≠ 0 := by
    rw [hred]; exact fun h0 => hne ((injective_iff_map_eq_zero _).1 hind _ h0)
  obtain ⟨J, hJ⟩ := exists_norm_coeff_eq_one_of_reduction_ne_zero hint hne2
  refine ⟨J, ?_⟩
  rw [hG0, map_smul, MvPowerSeries.coeff_smul, norm_mul, norm_inv] at hJ
  have hc0 : 0 < ‖c0‖ := norm_pos_iff.2 hI0
  have : ‖coeff J (MvPolynomial.aeval z G)‖ = ‖c0‖ := by
    field_simp at hJ; linarith
  rw [this]; exact hmax 0 I

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, CoeffsNormLeOne (f i)) :
    CoeffsNormLeOne (∑ i ∈ s, f i) ∧ reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun I => by simp, by simp [reduction_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨coeffsNormLeOne_add (hf a) ih.1, by rw [reduction_add (hf a) ih.1, ih.2]⟩

lemma linearIndependentOverPolynomials_of_reduction {n r : ℕ} {ξ : Fin n → MvPowerSeries (Fin m) P} (hξ : ∀ i, CoeffsNormLeOne (ξ i))
    {zz : Fin r → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffsNormLeOne (zz i))
    (hind : LinearIndependentOverPolynomials (F := Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun i => reduction (ξ i)) (fun i => reduction (zz i))) :
    LinearIndependentOverPolynomials (F := P) ξ zz := by
  classical
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i0, I0, hI0, hmax⟩ := exists_coeff_ne_zero_norm_maximal c hne
  set c0 := (c i0).coeff I0
  have hle : ∀ i K, ‖(c0⁻¹ • c i).coeff K‖ ≤ 1 := fun i K => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax i K) (norm_nonneg _)
  choose G0 hG0 using fun i => exists_map_subtype_eq_of_norm_coeff_le_one _ (hle i)
  have hsum : ∑ i, MvPolynomial.aeval ξ ((G0 i).map (normValuationSubring P).subtype) * zz i = 0 := by
    simp only [hG0, map_smul, smul_mul_assoc]
    rw [← Finset.smul_sum, hc, smul_zero]
  have hterm : ∀ i, CoeffsNormLeOne (MvPolynomial.aeval ξ ((G0 i).map (normValuationSubring P).subtype) * zz i) := fun i =>
    coeffsNormLeOne_mul (reduction_aeval hξ (G0 i)).1 (hz i)
  have hr := (reduction_sum Finset.univ _ hterm).2
  rw [hsum, reduction_zero] at hr
  have h2 : ∑ i, MvPolynomial.aeval (fun j => reduction (ξ j)) ((G0 i).map (IsLocalRing.residue (normValuationSubring P))) *
      reduction (zz i) = 0 := by
    rw [hr]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [reduction_mul (reduction_aeval hξ (G0 i)).1 (hz i), (reduction_aeval hξ (G0 i)).2]
  have h3 := hind _ h2 i0
  have h4 := congrArg (MvPolynomial.coeff I0) h3
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff_norm_lt_one] at h4
  have e : (((G0 i0).coeff I0 : normValuationSubring P) : P) = 1 := by
    have h5 := congrArg (MvPolynomial.coeff I0) (hG0 i0)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hI0] at h5
    exact h5
  rw [e, norm_one] at h4; exact lt_irrefl _ h4

end

section
variable {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]

lemma linearIndependentOverPolynomials_subtype_iff (A : Subalgebra F R) {n r : ℕ} (ξA : Fin n → A) (y : Fin r → A) :
    LinearIndependentOverPolynomials (F := F) (fun i => (ξA i : R)) (fun i => (y i : R)) ↔ LinearIndependentOverPolynomials (F := F) ξA y := by
  have key : ∀ c : Fin r → MvPolynomial (Fin n) F,
      A.val (∑ i, MvPolynomial.aeval ξA (c i) * y i) =
        ∑ i, MvPolynomial.aeval (fun i => (ξA i : R)) (c i) * (y i : R) := by
    intro c; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_aeval_eq_aeval_comp]; rfl
  constructor
  · intro h c hc; apply h c; rw [← key, hc, map_zero]
  · intro h c hc; apply h c; apply Subtype.val_injective
    have := key c; rw [hc] at this; simpa using this

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

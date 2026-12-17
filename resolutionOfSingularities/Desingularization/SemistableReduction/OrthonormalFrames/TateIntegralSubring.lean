import Desingularization.SemistableReduction.OrthonormalFrames.IsometricConjugates
import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionMultiplicativity
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.PerfectClosureApproximation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖t i‖ ≤ M) : ‖∑ i ∈ s, t i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}

noncomputable def monomialValue (w : Fin m → H) (I : Fin m →₀ ℕ) : H := I.prod fun j e => w j ^ e

lemma norm_monomialValue_le_one {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖monomialValue w I‖ ≤ 1 := by
  unfold monomialValue Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw j)

lemma evalAt_eq_tsum (w : Fin m → H) (c : MvPowerSeries (Fin m) H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w c = ∑' I, coeff I c * monomialValue w I := rfl

lemma tendsToZeroCofinite_coeff_mul_monomialValue {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) {c : MvPowerSeries (Fin m) H}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : TendsToZeroCofinite fun I => coeff I c * monomialValue w I :=
  tendsToZeroCofinite_mul_of_bounded hc (B := 1) (norm_monomialValue_le_one hw)

lemma summable_coeff_mul_monomialValue {w : Fin m → H} (hw : ∀ j, ‖w j‖ ≤ 1) {c : MvPowerSeries (Fin m) H}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : Summable fun I => coeff I c * monomialValue w I :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_coeff_mul_monomialValue hw hc)

noncomputable def truncate (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) H) :
    MvPolynomial (Fin m) H := ∑ I ∈ S, MvPolynomial.monomial I (coeff I c)

lemma coeff_truncate (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) H) (J : Fin m →₀ ℕ) :
    (truncate S c).coeff J = if J ∈ S then coeff J c else 0 := by
  classical
  unfold truncate
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma eval_truncate (w : Fin m → H) (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) H) :
    MvPolynomial.eval w (truncate S c) = ∑ I ∈ S, coeff I c * monomialValue w I := by
  unfold truncate
  rw [map_sum]
  simp [MvPolynomial.eval_monomial, monomialValue]

variable (P : Subfield H) (w : Fin m → H)

lemma norm_coeff_le_norm_evalAt (hG : AffinoidFrames.IsGaussVariables P w) {c : MvPowerSeries (Fin m) H} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hP : ∀ I, coeff I c ∈ P) (I0 : Fin m →₀ ℕ) : ‖coeff I0 c‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum w c‖ := by
  classical
  by_contra hlt
  push Not at hlt
  set ev := Desingularization.NonarchimedeanAnalysis.evalTsum w c
  set ε := (‖ev‖ + ‖coeff I0 c‖) / 2 with hε
  have hε1 : ‖ev‖ < ε := by rw [hε]; linarith
  have hε2 : ε < ‖coeff I0 c‖ := by rw [hε]; linarith
  have hεpos : 0 < ε := (norm_nonneg _).trans_lt hε1
  set S := (hc ε hεpos).toFinset ∪ {I0}
  have hS : ∀ I ∉ S, ‖coeff I c * monomialValue w I‖ ≤ ε := by
    intro I hI
    have : I ∉ (hc ε hεpos).toFinset := fun h => hI (Finset.mem_union_left _ h)
    rw [Set.Finite.mem_toFinset] at this
    simp only [Set.mem_ofPred_eq, not_le] at this
    rw [norm_mul]
    calc ‖coeff I c‖ * ‖monomialValue w I‖ ≤ ‖coeff I c‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_monomialValue_le_one hG.1 I) (norm_nonneg _)
      _ ≤ ε := by rw [mul_one]; exact this.le
  have htail := norm_tsum_sub_sum_le (summable_coeff_mul_monomialValue hG.1 hc) S hεpos.le hS
  have hgauss := hG.2 (truncate S c) (fun J => by
    rw [coeff_truncate]; split_ifs
    · exact hP J
    · exact P.zero_mem) I0
  rw [coeff_truncate, if_pos (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
    eval_truncate] at hgauss
  have h1 : ‖∑ I ∈ S, coeff I c * monomialValue w I‖ ≤ ε := by
    have e : ∑ I ∈ S, coeff I c * monomialValue w I = ev - (ev - ∑ I ∈ S, coeff I c * monomialValue w I) := by ring
    rw [e]
    exact (norm_sub_le_max _ _).trans (max_le hε1.le htail)
  linarith

lemma eq_of_evalAt_eq (hG : AffinoidFrames.IsGaussVariables P w) {c c' : MvPowerSeries (Fin m) H} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hc' : Desingularization.NonarchimedeanAnalysis.IsRestricted c') (hP : ∀ I, coeff I c ∈ P) (hP' : ∀ I, coeff I c' ∈ P)
    (h : Desingularization.NonarchimedeanAnalysis.evalTsum w c = Desingularization.NonarchimedeanAnalysis.evalTsum w c') : c = c' := by
  have h0 : Desingularization.NonarchimedeanAnalysis.evalTsum w (c - c') = 0 := by rw [evalAt_sub_of_isRestricted hG.1 hc hc', h, sub_self]
  ext I
  have := norm_coeff_le_norm_evalAt P w hG (isRestricted_sub hc hc') (fun I => by
    rw [map_sub]; exact P.sub_mem (hP I) (hP' I)) I
  rw [h0, norm_zero, map_sub] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}

noncomputable def tateIntegralSubring (P : Subfield H) (w : Fin m → H) (hw : ∀ j, ‖w j‖ ≤ 1) : Subring H where
  carrier := {y | AffinoidFrames.MemTateAlgebra P w 1 y}
  one_mem' := by
    classical
    refine ⟨1, ?_, fun I => ?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one w⟩
    · simpa using (Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C (σ := Fin m) (1 : H))
    · rw [coeff_one]; split_ifs
      · exact ⟨P.one_mem, by simp⟩
      · exact ⟨P.zero_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc, hcP, rfl⟩ ⟨c', hc', hcP', rfl⟩
    refine ⟨c * c', isRestricted_mul hc hc', fun I => ?_, evalAt_mul_of_isRestricted hw hc hc'⟩
    rw [coeff_mul]
    refine ⟨P.sum_mem fun x _ => P.mul_mem (hcP _).1 (hcP' _).1,
      norm_sum_le_of_forall_le _ _ zero_le_one fun x _ => ?_⟩
    rw [norm_mul]
    exact mul_le_one₀ (hcP _).2 (norm_nonneg _) (hcP' _).2
  zero_mem' := by
    refine ⟨0, fun δ hδ => by simp [not_le.2 hδ], fun I => ⟨by simp [P.zero_mem], by simp⟩,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero w⟩
  add_mem' := by
    rintro a b ⟨c, hc, hcP, rfl⟩ ⟨c', hc', hcP', rfl⟩
    refine ⟨c + c', isRestricted_add hc hc', fun I => ?_, evalAt_add_of_isRestricted hw hc hc'⟩
    rw [map_add]
    exact ⟨P.add_mem (hcP I).1 (hcP' I).1,
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcP I).2 (hcP' I).2)⟩
  neg_mem' := by
    rintro a ⟨c, hc, hcP, rfl⟩
    refine ⟨-c, isRestricted_neg hc, fun I => ?_, ?_⟩
    · rw [map_neg, norm_neg]; exact ⟨P.neg_mem (hcP I).1, (hcP I).2⟩
    · have := evalAt_sub_of_isRestricted hw (Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C (σ := Fin m) (0 : H)) hc
      rw [map_zero, zero_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, zero_sub] at this
      exact this

end
end Desingularization.SemistableReduction.AffinoidFrames.PerfectClosureApproximation

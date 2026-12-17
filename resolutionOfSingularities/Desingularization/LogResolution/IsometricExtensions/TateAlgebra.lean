import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma IsRestricted.hasBoundedCoeffs {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  set S := (hf 1 one_pos).toFinset
  refine ⟨1 + ∑ I ∈ S, ‖coeff I f‖, fun I => ?_⟩
  have h0 : 0 ≤ ∑ I ∈ S, ‖coeff I f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hI : I ∈ S
  · have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI
    linarith
  · have : ¬ (1 ≤ ‖coeff I f‖) := by simpa [S] using hI
    linarith

lemma isRestricted_add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) :=
  fun ε hε => ((hf ε hε).union (hg ε hε)).subset fun I hI => by
    simp only [Set.mem_ofPred_eq, map_add, Set.mem_union] at hI ⊢
    by_contra h; push Not at h
    have := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
    exact absurd hI (not_le.2 (lt_of_le_of_lt this (max_lt h.1 h.2)))

lemma isRestricted_neg {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := fun ε hε =>
  (hf ε hε).subset fun I hI => by simpa using hI

lemma isRestricted_sub {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - g) := by
  rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ P) := fun ε hε =>
  Set.finite_empty.subset fun I hI => by simp at hI; linarith

lemma isRestricted_smul (a : P) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (a • f) := by
  intro ε hε
  by_cases ha : a = 0
  · subst ha; rw [zero_smul]; exact isRestricted_zero ε hε
  · refine (hf (ε / ‖a‖) (div_pos hε (norm_pos_iff.2 ha))).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, coeff_smul, norm_mul] at hI ⊢
    rw [div_le_iff₀ (norm_pos_iff.2 ha), mul_comm]; exact hI

lemma isRestricted_coe (p : MvPolynomial σ P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (p : MvPowerSeries σ P) := fun ε hε =>
  p.support.finite_toSet.subset fun I hI => by
    simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
    simp only [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h; rw [h, norm_zero] at hI; linarith

lemma isRestricted_C (a : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (C a : MvPowerSeries σ P) := by
  have := isRestricted_coe (σ := σ) (MvPolynomial.C a); simpa using this

lemma isRestricted_X (m : σ) : Desingularization.NonarchimedeanAnalysis.IsRestricted (X m : MvPowerSeries σ P) := by
  have := isRestricted_coe (σ := σ) (P := P) (MvPolynomial.X m); simpa using this

lemma isRestricted_one : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries σ P) := by simpa using isRestricted_C (σ := σ) (1 : P)

lemma isRestricted_mul {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f * g) := by
  classical
  obtain ⟨A, hA⟩ := IsRestricted.hasBoundedCoeffs hf
  obtain ⟨B, hB⟩ := IsRestricted.hasBoundedCoeffs hg
  intro ε hε
  have hA' : 0 < max A 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine (((hf (ε / max B 1) (by positivity)).prod (hg (ε / max A 1) (by positivity))).image
    fun x => x.1 + x.2).subset ?_
  intro I hI
  have hI' : ε ≤ ‖coeff I (f * g)‖ := hI
  rw [coeff_mul] at hI'
  obtain ⟨x, hx, hxI⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨(0, I), Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)⟩ (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff x.1 f * coeff x.2 g)
  have h1 := hI'.trans hxI
  rw [norm_mul] at h1
  refine ⟨x, ⟨?_, ?_⟩, (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)⟩
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hB']
    calc ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := h1
      _ ≤ ‖coeff x.1 f‖ * max B 1 :=
        mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (norm_nonneg _)
  · simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hA']
    calc ε ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := h1
      _ ≤ max A 1 * ‖coeff x.2 g‖ := mul_le_mul_of_nonneg_right ((hA _).trans (le_max_left _ _)) (norm_nonneg _)
      _ = ‖coeff x.2 g‖ * max A 1 := mul_comm _ _

def tateAlgebra (σ : Type) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Subalgebra P (MvPowerSeries σ P) where
  carrier := {f | Desingularization.NonarchimedeanAnalysis.IsRestricted f}
  mul_mem' := isRestricted_mul
  add_mem' := isRestricted_add
  algebraMap_mem' a := by
    show Desingularization.NonarchimedeanAnalysis.IsRestricted (algebraMap P (MvPowerSeries σ P) a)
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; exact isRestricted_C a

lemma isRestricted_formalPartialDeriv (b : σ) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  intro ε hε
  have := (hf ε hε).preimage (f := fun I => I + Finsupp.single b 1)
    (fun x _ y _ h => add_right_cancel h)
  refine this.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hI ⊢
  exact hI.trans (norm_coeff_formalPartialDeriv_le b f I)

lemma exists_mvPolynomial_norm_coeff_sub_lt {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial σ P, (∀ I, ‖coeff I (f - (p : MvPowerSeries σ P))‖ < ε) ∧
      ∀ I, ‖coeff I (p : MvPowerSeries σ P)‖ ≤ ‖coeff I f‖ := by
  classical
  set S := (hf ε hε).toFinset
  have hc : ∀ I, coeff I ((∑ J ∈ S, MvPolynomial.monomial J (coeff J f) : MvPolynomial σ P) :
      MvPowerSeries σ P) = if I ∈ S then coeff I f else 0 := by
    intro I
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨∑ J ∈ S, MvPolynomial.monomial J (coeff J f), fun I => ?_, fun I => ?_⟩
  · rw [map_sub, hc]
    split_ifs with hI
    · simpa using hε
    · rw [sub_zero]; simpa [S] using hI
  · rw [hc]; split_ifs <;> simp

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

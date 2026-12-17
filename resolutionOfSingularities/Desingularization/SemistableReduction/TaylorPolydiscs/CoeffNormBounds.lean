import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullDefs
import Desingularization.CompleteValuedFields.SupNormMul
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffNormLe (r : ℝ) (f : MvPowerSeries σ P) : Prop := ∀ I, ‖coeff I f‖ ≤ r

lemma CoeffNormLe.mono {r s : ℝ} {f : MvPowerSeries σ P} (h : CoeffNormLe r f) (hrs : r ≤ s) : CoeffNormLe s f :=
  fun I => (h I).trans hrs

lemma CoeffNormLe.isBdd {r : ℝ} {f : MvPowerSeries σ P} (h : CoeffNormLe r f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨r, h⟩

lemma coeffNormLe_zero {r : ℝ} (hr : 0 ≤ r) : CoeffNormLe r (0 : MvPowerSeries σ P) := fun I => by simpa using hr

lemma coeffNormLe_one : CoeffNormLe 1 (1 : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma CoeffNormLe.add {r : ℝ} {f g : MvPowerSeries σ P} (hf : CoeffNormLe r f) (hg : CoeffNormLe r g) : CoeffNormLe r (f + g) :=
  fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma CoeffNormLe.neg {r : ℝ} {f : MvPowerSeries σ P} (hf : CoeffNormLe r f) : CoeffNormLe r (-f) :=
  fun I => by rw [map_neg, norm_neg]; exact hf I

lemma CoeffNormLe.mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {f g : MvPowerSeries σ P} (hf : CoeffNormLe r f)
    (hg : CoeffNormLe s g) : CoeffNormLe (r * s) (f * g) := by
  classical
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hr hs hf hg

lemma CoeffNormLe.smul (c : P) {r : ℝ} {f : MvPowerSeries σ P} (hf : CoeffNormLe r f) : CoeffNormLe (‖c‖ * r) (c • f) :=
  fun I => by
    rw [coeff_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (hf I) (norm_nonneg _)

lemma coeffNormLe_sum {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 ≤ r) (f : ι → MvPowerSeries σ P)
    (h : ∀ i ∈ s, CoeffNormLe r (f i)) : CoeffNormLe r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_zero hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffNormLe_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ P)
    (h : ∀ i ∈ s, CoeffNormLe 1 (f i)) : CoeffNormLe 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (h a (Finset.mem_insert_self _ _)).mul zero_le_one zero_le_one
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma CoeffNormLe.pow {f : MvPowerSeries σ P} (h : CoeffNormLe 1 f) (n : ℕ) : CoeffNormLe 1 (f ^ n) := by
  induction n with
  | zero => simpa using coeffNormLe_one
  | succ n ih => rw [pow_succ]; simpa using ih.mul zero_le_one zero_le_one h

lemma coeffNormLe_aeval {ι : Type} [Fintype ι] {x : ι → MvPowerSeries σ P} (hx : ∀ a, CoeffNormLe 1 (x a))
    (G : MvPolynomial ι P) {r : ℝ} (hr : 0 ≤ r) (hG : ∀ I, ‖G.coeff I‖ ≤ r) :
    CoeffNormLe r (MvPolynomial.aeval x G) := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine coeffNormLe_sum _ hr _ fun I _ => ?_
  have h1 : CoeffNormLe 1 (∏ i, x i ^ I i) := coeffNormLe_prod _ _ fun i _ => (hx i).pow _
  rw [← Algebra.smul_def]
  exact (h1.smul (G.coeff I)).mono (by simpa using hG I)

lemma norm_coeff_mul_lt_one [DecidableEq σ] {f g : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ < 1)
    (hg : CoeffNormLe 1 g) (J : σ →₀ ℕ) : ‖coeff J (f * g)‖ < 1 := by
  rw [coeff_mul]
  obtain ⟨q, -, hq⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal J) ⟨(0, J), by simp⟩ (fun q => coeff q.1 f * coeff q.2 g)
  refine lt_of_le_of_lt hq ?_
  rw [norm_mul]
  calc ‖coeff q.1 f‖ * ‖coeff q.2 g‖ ≤ ‖coeff q.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

end

lemma exists_nonneg_lt_one_upper_bound {ι : Type*} (t : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ t, f i < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i ∈ t, f i ≤ r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, zero_lt_one, by simp⟩
  | insert a t ha ih =>
    obtain ⟨r, hr0, hr1, hr⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max r (f a), le_max_of_le_left hr0, max_lt hr1 (h a (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_max_right _ _
    · exact (hr i hi).trans (le_max_left _ _)

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_norm_coeff_eq_one_of_normalized_relation {x : Fin m → MvPowerSeries (Fin m) P} (hx : ReductionsAlgIndependent x)
    {w : MvPowerSeries (Fin m) P} (hw : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs w) (hw1 : Desingularization.NonarchimedeanAnalysis.supNorm w = 1)
    (n : ℕ) (G : ℕ → MvPolynomial (Fin m) P) (hG1 : ∀ i, ∀ I, ‖(G i).coeff I‖ ≤ 1)
    (hex : ∃ i, i < n ∧ ∃ I, ‖(G i).coeff I‖ = 1)
    (hrel : ∑ i ∈ Finset.range n, MvPolynomial.aeval x (G i) * w ^ i = 0) :
    ∃ I, ‖coeff I w‖ = 1 := by
  classical
  by_contra hno
  push Not at hno
  have hlt : ∀ I, ‖coeff I w‖ < 1 := fun I => lt_of_le_of_ne (hw1 ▸ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hw I) (hno I)
  have hwB : CoeffNormLe 1 w := fun I => (hlt I).le
  have hxB : ∀ a, CoeffNormLe 1 (x a) := hx.1
  obtain ⟨A, hA⟩ : ∃ A : ℕ → MvPowerSeries (Fin m) P, ∀ i, A i = MvPolynomial.aeval x (G i) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hA] at hrel
  have hAB : ∀ i, CoeffNormLe 1 (A i) := fun i => hA i ▸ coeffNormLe_aeval hxB (G i) zero_le_one (hG1 i)
  have hi₀ : Nat.find hex < n ∧ ∃ I, ‖(G (Nat.find hex)).coeff I‖ = 1 := Nat.find_spec hex
  have hlow : ∀ i < Nat.find hex, ∀ I, ‖(G i).coeff I‖ < 1 := by
    intro i hi I
    have h1 := Nat.find_min hex hi
    push Not at h1
    exact lt_of_le_of_ne (hG1 i I) (h1 (hi.trans hi₀.1) I)
  generalize Nat.find hex = i₀ at hi₀ hlow
  obtain ⟨r, hr0, hr1, hr⟩ := exists_nonneg_lt_one_upper_bound ((Finset.range i₀).sigma fun i => (G i).support)
    (fun q => ‖(G q.1).coeff q.2‖)
    (fun q hq => hlow q.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hq).1) q.2)
  have hGr : ∀ i < i₀, ∀ I, ‖(G i).coeff I‖ ≤ r := by
    intro i hi I
    by_cases hI : I ∈ (G i).support
    · exact hr ⟨i, I⟩ (Finset.mem_sigma.2 ⟨Finset.mem_range.2 hi, hI⟩)
    · have : (G i).coeff I = 0 := by simpa [MvPolynomial.mem_support_iff] using hI
      rw [this, norm_zero]; exact hr0
  obtain ⟨k, hk⟩ : ∃ k, n = i₀ + (k + 1) := ⟨n - i₀ - 1, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ j ∈ Finset.range k, A (i₀ + (j + 1)) * w ^ j := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i ∈ Finset.range i₀, A i * w ^ i := ⟨_, rfl⟩
  have hsplit : ∑ i ∈ Finset.range n, A i * w ^ i = T + w ^ i₀ * (A i₀ + w * R) := by
    rw [hk, Finset.sum_range_add, Finset.sum_range_succ', hR, hT, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    have : ∀ j ∈ Finset.range k, A (i₀ + (j + 1)) * w ^ (i₀ + (j + 1)) =
        w ^ i₀ * (w * (A (i₀ + (j + 1)) * w ^ j)) := fun j _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [add_zero]
    ring
  have hCoeffNormLe : CoeffNormLe r T := hT ▸ coeffNormLe_sum _ hr0 _ fun i hi => by
    exact ((hA i ▸ coeffNormLe_aeval hxB (G i) hr0 (hGr i (Finset.mem_range.1 hi))).mul hr0
      zero_le_one (hwB.pow i)).mono (le_of_eq (mul_one r))
  have hRB : CoeffNormLe 1 R := hR ▸ coeffNormLe_sum _ zero_le_one _ fun j _ => by
    simpa using (hAB _).mul zero_le_one zero_le_one (hwB.pow j)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = A i₀ + w * R := ⟨_, rfl⟩
  have hYB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Y := hY ▸ ((hAB i₀).add (by simpa using hwB.mul zero_le_one zero_le_one hRB)).isBdd
  have heq : w ^ i₀ * Y = -T := by
    rw [hsplit, ← hY] at hrel
    linear_combination hrel
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm Y ≤ r := by
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (w ^ i₀ * Y) = Desingularization.NonarchimedeanAnalysis.supNorm Y := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hw _) hYB, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hw, hw1, one_pow, one_mul]
    rw [← h1, heq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hr0 hCoeffNormLe
  have hwR : ∀ J, ‖coeff J (w * R)‖ < 1 := norm_coeff_mul_lt_one hlt hRB
  obtain ⟨I₀, hI₀⟩ := hi₀.2
  obtain ⟨J, hJ⟩ := hx.2 (G i₀) I₀
  rw [hI₀, ← hA] at hJ
  have hYJ : ‖coeff J Y‖ < 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hYB J).trans_lt (hsup.trans_lt hr1)
  have hc : coeff J (A i₀) = coeff J Y - coeff J (w * R) := by rw [hY, map_add]; ring
  have h2 : ‖coeff J (A i₀)‖ < 1 := by
    rw [hc, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hYJ (by rw [norm_neg]; exact hwR J))
  exact absurd hJ (not_le.2 h2)

theorem exists_norm_coeff_eq_one_of_aeval_relation {x : Fin m → MvPowerSeries (Fin m) P} (hx : ReductionsAlgIndependent x)
    {w : MvPowerSeries (Fin m) P} (hw : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs w) (hw1 : Desingularization.NonarchimedeanAnalysis.supNorm w = 1) (n : ℕ)
    (G : ℕ → MvPolynomial (Fin m) P) (hne : ∃ i < n, G i ≠ 0)
    (hrel : ∑ i ∈ Finset.range n, MvPolynomial.aeval x (G i) * w ^ i = 0) :
    ∃ I, ‖coeff I w‖ = 1 := by
  classical
  have htne : ((Finset.range n).sigma fun i => (G i).support).Nonempty := by
    obtain ⟨i, hi, hGi⟩ := hne
    obtain ⟨I, hI⟩ := MvPolynomial.ne_zero_iff.1 hGi
    exact ⟨⟨i, I⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hi, MvPolynomial.mem_support_iff.2 hI⟩⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ (fun q => ‖(G q.1).coeff q.2‖) htne
  have hc : (G q.1).coeff q.2 ≠ 0 := MvPolynomial.mem_support_iff.1 (Finset.mem_sigma.1 hq).2
  have hcpos : 0 < ‖(G q.1).coeff q.2‖ := norm_pos_iff.2 hc
  refine exists_norm_coeff_eq_one_of_normalized_relation hx hw hw1 n
    (fun i => if i < n then ((G q.1).coeff q.2)⁻¹ • G i else 0) ?_ ?_ ?_
  · intro i I
    split_ifs with hi
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hcpos, mul_one]
      by_cases hI : I ∈ (G i).support
      · exact hmax ⟨i, I⟩ (Finset.mem_sigma.2 ⟨Finset.mem_range.2 hi, hI⟩)
      · have : (G i).coeff I = 0 := by simpa [MvPolynomial.mem_support_iff] using hI
        rw [this, norm_zero]; exact hcpos.le
    · simp
  · refine ⟨q.1, Finset.mem_range.1 (Finset.mem_sigma.1 hq).1, q.2, ?_⟩
    rw [if_pos (Finset.mem_range.1 (Finset.mem_sigma.1 hq).1), MvPolynomial.coeff_smul, smul_eq_mul,
      norm_mul, norm_inv, inv_mul_cancel₀ hcpos.ne']
  · have : ∑ i ∈ Finset.range n, MvPolynomial.aeval x
        (if i < n then ((G q.1).coeff q.2)⁻¹ • G i else 0) * w ^ i =
        ((G q.1).coeff q.2)⁻¹ • ∑ i ∈ Finset.range n, MvPolynomial.aeval x (G i) * w ^ i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos (Finset.mem_range.1 hi), map_smul, smul_mul_assoc]
    rw [this, hrel, smul_zero]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

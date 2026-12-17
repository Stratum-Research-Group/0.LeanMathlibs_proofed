import Desingularization.LogResolution.AdditivePolynomials.AffinoidGenerationOfDecomposition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mem_valuationSubring_iff_norm_le_one {x : E} : x ∈ (NormedField.valuation (K := E)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

lemma isReduction_map_residue {σ : Type} (G : MvPolynomial σ (NormedField.valuation (K := E)).valuationSubring) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((MvPolynomial.map (algebraMap _ E) G : MvPolynomial σ E) : MvPowerSeries σ E)
      (MvPolynomial.map (IsLocalRing.residue _) G) := fun I =>
  ⟨G.coeff I, by simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map], by
    simp [MvPolynomial.coeff_map]⟩

end

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isIntegral_X_of_monic_eval_eq_zero [CompleteSpace P] {K' : Subfield P} {AA CC : Subring P} {M : ℕ} {x : Fin M → P}
    (haff : IsAffinoidGenerated K' AA x) (hCA : ∀ y ∈ CC, y ∈ AA)
    (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (I_eq : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
      ‖evalCoeffField K' x G‖ < 1)
    (Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
      ∃ y ∈ CC, ‖evalCoeffField K' x G - y‖ < 1)
    (a : Fin M) (f : Polynomial P) (hmon : f.Monic) (hcoef : ∀ i, f.coeff i ∈ CC ∧ ‖f.coeff i‖ ≤ 1)
    (hroot : f.eval (x a) = 0) :
    IsIntegral Cb (MvPolynomial.X a : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) := by
  classical
  set Ov := (NormedField.valuation (K := K')).valuationSubring
  have hIC : ∀ Gb ∈ I, Gb ∈ Cb := fun Gb h => by
    obtain ⟨G, hR, hn⟩ := (I_eq Gb).1 h
    exact (Cb_eq Gb).2 ⟨G, hR, 0, CC.zero_mem, by simpa using hn⟩
  have happ : ∀ i : ℕ, ∃ (F : Finset (Fin M →₀ ℕ)) (c : (Fin M →₀ ℕ) → P),
      (∀ K, c K ∈ K' ∧ ‖c K‖ ≤ ‖f.coeff i‖) ∧ ‖f.coeff i - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K‖ ≤ 1 / 2 :=
    fun i => Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.exists_norm_sub_sum_monomialEval_le K' AA x haff _ (hCA _ (hcoef i).1) (1 / 2) (by norm_num)
  choose F c hc hap using happ
  let Go : ℕ → MvPolynomial (Fin M) Ov := fun i => ∑ K ∈ F i,
    MvPolynomial.monomial K ⟨⟨c i K, (hc i K).1⟩, mem_valuationSubring_iff_norm_le_one.2 ((hc i K).2.trans (hcoef i).2)⟩
  let ev : MvPolynomial (Fin M) Ov → P := fun G => evalCoeffField K' x (MvPolynomial.map (algebraMap Ov K') G)
  have hev : ∀ i, ev (Go i) = ∑ K ∈ F i, c i K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
    intro i
    simp only [ev, evalCoeffField, Go, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_monomial]
    rfl
  have hGbC : ∀ i, MvPolynomial.map (IsLocalRing.residue Ov) (Go i) ∈ Cb := fun i =>
    (Cb_eq _).2 ⟨_, isReduction_map_residue (Go i), f.coeff i, (hcoef i).1, by
      show ‖ev (Go i) - f.coeff i‖ < 1
      rw [hev, norm_sub_rev]; exact lt_of_le_of_lt (hap i) (by norm_num)⟩
  set d := f.natDegree with hd
  have hfe : f.eval (x a) = x a ^ d + ∑ i ∈ Finset.range d, f.coeff i * x a ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_mul, add_comm]
  have hd1 : d ≠ 0 := by
    intro h0
    have h1 := hfe
    rw [hroot, h0] at h1
    simp at h1
  let Ho : MvPolynomial (Fin M) Ov :=
    MvPolynomial.X a ^ d + ∑ i ∈ Finset.range d, Go i * MvPolynomial.X a ^ i
  have hevH : ev Ho = x a ^ d + ∑ i ∈ Finset.range d, ev (Go i) * x a ^ i := by
    simp only [ev, evalCoeffField, Ho, map_add, map_pow, map_sum, map_mul, MvPolynomial.map_X,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul]
  have hHn : ‖ev Ho‖ < 1 := by
    have h0 := hfe
    rw [hroot] at h0
    have : ev Ho = ∑ i ∈ Finset.range d, (ev (Go i) - f.coeff i) * x a ^ i := by
      rw [hevH]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination (-1 : P) * h0
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) fun i _ => ?_) (by norm_num)
    rw [norm_mul, norm_pow]
    have hx1 : ‖x a‖ ≤ 1 := (haff.1 a).2
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)).trans ?_
    rw [hev, norm_sub_rev]; exact hap i
  have hHI : MvPolynomial.map (IsLocalRing.residue Ov) Ho ∈ I := (I_eq _).2 ⟨_, isReduction_map_residue Ho, hHn⟩
  let gb : ℕ → Cb := fun i => ⟨_, hGbC i⟩
  let hb : Cb := ⟨_, hIC _ hHI⟩
  let p : Polynomial Cb := Polynomial.X ^ d +
    (∑ i ∈ Finset.range d, Polynomial.C (gb i) * Polynomial.X ^ i - Polynomial.C hb)
  refine ⟨p, Polynomial.monic_X_pow_add ?_, ?_⟩
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C]
    rw [Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.1 hi; omega),
      if_neg (by omega), sub_zero]
  · simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hal : ∀ z : Cb, algebraMap Cb (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) z = z := fun z => rfl
    simp only [hal, gb, hb, Ho, map_add, map_pow, map_sum, map_mul, MvPolynomial.map_X]
    ring

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

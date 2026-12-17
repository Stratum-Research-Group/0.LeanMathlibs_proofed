import Desingularization.SemistableReduction.TaylorPolydiscs.LimitSubfield
open scoped Topology
open Filter Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)
  {j : ℕ}

def monomialEval {R : Type*} [CommRing R] (y : Fin j → R) (I : Fin j →₀ ℕ) : R := I.prod fun m e => y m ^ e

lemma monomial_eq_monomialEval {E : Type*} [NormedField E] (y : Fin j → E) (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I = monomialEval y I := rfl

lemma Ultralimit.coe_monomialEval_apply (xR : Fin j → D.R) (I : Fin j →₀ ℕ) (a : ι) :
    ((monomialEval xR I : D.R) : ∀ a, H a) a = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => (xR m : ∀ a, H a) a) I := by
  simp [monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_apply]

lemma Ultralimit.toLimit_monomialEval (xR : Fin j → D.R) (I : Fin j →₀ ℕ) :
    D.φ (monomialEval xR I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (xR m)) I := by
  simp [monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]

def Ultralimit.vecOfBounded (x : ∀ a, Fin j → H a) (C : ℝ) (hx : ∀ a m, ‖x a m‖ ≤ C) : Fin j → D.R :=
  fun m => D.mkBounded (fun a => x a m) ⟨C, fun a => hx a m⟩

@[simp] lemma Ultralimit.vecOfBounded_apply (x : ∀ a, Fin j → H a) (C : ℝ) (hx : ∀ a m, ‖x a m‖ ≤ C) (m : Fin j) (a : ι) :
    ((D.vecOfBounded x C hx m : D.R) : ∀ a, H a) a = x a m := rfl

variable {Om : ∀ a, Subfield (H a)} {l : ℝ} {x : ∀ a, Fin j → H a}

lemma Ultralimit.norm_coeff_mul_pow_degree_le_of_mem_limitSubfield (hl : ∀ a m, ‖x a m‖ ≤ l) (hg : ∀ a, IsGaussPoint (Om a) l (x a))
    (s : Finset (Fin j →₀ ℕ)) (c : (Fin j →₀ ℕ) → D.S) (hc : ∀ I ∈ s, c I ∈ D.limitSubfield Om) {I₀ : Fin j →₀ ℕ}
    (hI₀ : I₀ ∈ s) :
    ‖c I₀‖ * l ^ I₀.degree ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.vecOfBounded x l hl m)) I‖ := by
  classical
  have hw : ∀ I, ∃ w ∈ D.boundedFamiliesIn Om, I ∈ s → D.φ w = c I := fun I => by
    by_cases hI : I ∈ s
    · obtain ⟨w, hw, he⟩ := D.mem_limitSubfield.1 (hc I hI); exact ⟨w, hw, fun _ => he⟩
    · exact ⟨0, (D.boundedFamiliesIn Om).zero_mem, fun h => absurd h hI⟩
  choose w hwm hwe using hw
  set E : D.R := ∑ I ∈ s, w I * monomialEval (D.vecOfBounded x l hl) I
  have hE : D.φ E = ∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.vecOfBounded x l hl m)) I := by
    simp only [E, map_sum, map_mul, Ultralimit.toLimit_monomialEval]
    exact Finset.sum_congr rfl fun I hI => by rw [hwe I hI]
  have hEa : ∀ a, ((E : D.R) : ∀ a, H a) a = ∑ I ∈ s, (w I : ∀ a, H a) a * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (x a) I := fun a => by
    simp only [E]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [Subring.coe_mul, Pi.mul_apply, Ultralimit.coe_monomialEval_apply]; rfl
  have hga : ∀ a, ‖(w I₀ : ∀ a, H a) a‖ * l ^ I₀.degree ≤ ‖((E : D.R) : ∀ a, H a) a‖ := fun a => by
    let F : MvPolynomial (Fin j) (H a) := ∑ I ∈ s, MvPolynomial.monomial I ((w I : ∀ a, H a) a)
    have hcoeff : ∀ J, F.coeff J = if J ∈ s then (w J : ∀ a, H a) a else 0 := fun J => by
      simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
    have hmem : ∀ J, F.coeff J ∈ Om a := fun J => by
      rw [hcoeff]; split_ifs
      · exact hwm J a
      · exact (Om a).zero_mem
    have h := (hg a).2 F hmem I₀
    rw [hcoeff, if_pos hI₀] at h
    rw [hEa]
    convert h using 2
    simp only [F, map_sum, MvPolynomial.eval_monomial]
    rfl
  rw [← hE, ← hwe I₀ hI₀]
  exact le_of_tendsto_of_tendsto' ((D.lim (w I₀)).mul_const _) (D.lim E) hga

lemma Ultralimit.norm_coeff_mul_pow_degree_le_of_mem_closure (hl0 : 0 ≤ l) (hl : ∀ a m, ‖x a m‖ ≤ l) (hg : ∀ a, IsGaussPoint (Om a) l (x a))
    (s : Finset (Fin j →₀ ℕ)) (c : (Fin j →₀ ℕ) → D.S)
    (hc : ∀ I ∈ s, c I ∈ (D.limitSubfield Om).topologicalClosure) {I₀ : Fin j →₀ ℕ} (hI₀ : I₀ ∈ s) :
    ‖c I₀‖ * l ^ I₀.degree ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.vecOfBounded x l hl m)) I‖ := by
  classical
  set y := fun m => D.φ (D.vecOfBounded x l hl m) with hydef
  have hy : ∀ m, ‖y m‖ ≤ l := fun m => D.norm_toLimit_le_of_eventually (Eventually.of_forall fun a => hl a m)
  set K := ∑ I ∈ s, l ^ I.degree with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => pow_nonneg hl0 _
  have hd0 : 0 ≤ l ^ I₀.degree := pow_nonneg hl0 _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden : 0 < K + l ^ I₀.degree + 1 := by linarith
  set δ := ε / (K + l ^ I₀.degree + 1) with hδdef
  have hδ : 0 < δ := div_pos hε hden
  have happ : ∀ I, ∃ c' : D.S, (I ∈ s → c' ∈ D.limitSubfield Om ∧ ‖c I - c'‖ < δ) := fun I => by
    by_cases hI : I ∈ s
    · obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 (hc I hI) δ hδ
      exact ⟨b, fun _ => ⟨hb, by rwa [← dist_eq_norm]⟩⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c' hc' using happ
  have h1 := D.norm_coeff_mul_pow_degree_le_of_mem_limitSubfield hl hg s c' (fun I hI => (hc' I hI).1) hI₀
  have h2 : ‖∑ I ∈ s, c' I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I - ∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ δ * K := by
    rw [← Finset.sum_sub_distrib, hKdef, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => ?_)
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_mul (hc' I hI).2.le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hl0 hy I) (norm_nonneg _) hδ.le
  have h3 : ‖c I₀‖ ≤ ‖c' I₀‖ + δ := by
    have := norm_sub_norm_le (c I₀) (c' I₀); linarith [(hc' I₀ hI₀).2]
  have h4 : ‖∑ I ∈ s, c' I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ + δ * K := by
    have := norm_sub_norm_le (∑ I ∈ s, c' I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I) (∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I); linarith
  have h5 : δ * K + δ * l ^ I₀.degree + δ = ε := by
    have : δ * (K + l ^ I₀.degree + 1) = ε := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  calc ‖c I₀‖ * l ^ I₀.degree ≤ (‖c' I₀‖ + δ) * l ^ I₀.degree := mul_le_mul_of_nonneg_right h3 hd0
    _ = ‖c' I₀‖ * l ^ I₀.degree + δ * l ^ I₀.degree := by ring
    _ ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ + ε := by linarith

theorem Ultralimit.isGaussPoint_toLimit_vecOfBounded (hl0 : 0 ≤ l) (hx : ∀ a m, ‖x a m‖ = l) (hg : ∀ a, IsGaussPoint (Om a) l (x a)) :
    IsGaussPoint (D.limitSubfield Om).topologicalClosure l (fun m => D.φ (D.vecOfBounded x l (fun a m => (hx a m).le) m)) := by
  classical
  refine ⟨fun m => D.norm_toLimit_of_norm_const fun a => hx a m, fun F hF I => ?_⟩
  have hev : MvPolynomial.eval (fun m => D.φ (D.vecOfBounded x l (fun a m => (hx a m).le) m)) F =
      ∑ J ∈ F.support, F.coeff J * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.vecOfBounded x l (fun a m => (hx a m).le) m)) J := by
    conv_lhs => rw [F.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial]; rfl
  rw [hev]
  by_cases hI : I ∈ F.support
  · exact D.norm_coeff_mul_pow_degree_le_of_mem_closure hl0 _ hg F.support F.coeff (fun J _ => hF J) hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero, zero_mul]; exact norm_nonneg _

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

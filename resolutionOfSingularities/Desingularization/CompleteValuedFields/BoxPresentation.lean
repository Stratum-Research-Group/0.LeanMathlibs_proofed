import Desingularization.CompleteValuedFields.SubstApproxCoeffBound
import Desingularization.CompleteValuedFields.UltrametricSeminorm

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

section
variable {P : Type u} [CommRing P] {n : ℕ}

lemma monomial_one_eq_prod_X_pow (I : Fin n →₀ ℕ) :
    (monomial I (1 : P) : MvPowerSeries (Fin n) P) = ∏ i, X i ^ I i := by
  classical
  have key : ∀ s : Finset (Fin n), ∏ i ∈ s, (X i : MvPowerSeries (Fin n) P) ^ I i =
      monomial (∑ i ∈ s, Finsupp.single i (I i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_eq_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial,
        one_mul]
  rw [key, Finsupp.univ_sum_single]

noncomputable def boxExponents (p N : ℕ) (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (p ^ N)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_boxExponents {p N : ℕ} (I : Fin n →₀ ℕ) : I ∈ boxExponents p N n ↔ IsInBox p N I := by
  simp only [boxExponents, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa using hf i
  · intro h
    exact ⟨I, fun i => h i, by simp⟩

instance instDecidablePredIsInBox (p N : ℕ) : DecidablePred (IsInBox (n := n) p N) :=
  fun I => by unfold IsInBox; infer_instance

noncomputable def truncBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) : MvPowerSeries (Fin n) P :=
  ∑ I ∈ boxExponents p N n, monomial I (coeff I f)

lemma coeff_truncBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) (J : Fin n →₀ ℕ) :
    coeff J (truncBox p N f) = if IsInBox p N J then coeff J f else 0 := by
  classical
  simp only [truncBox, map_sum, coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp only [mem_boxExponents]

lemma coeffEqOnBox_truncBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) : CoeffEqOnBox p N (truncBox p N f) f := fun J hJ => by
  rw [coeff_truncBox, if_pos hJ]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] (v : Valuation K ℝ≥0) {n : ℕ} (Θ : K →ₐ[k] MvPowerSeries (Fin n) P) (p : ℕ)

def HasBoxPresentationLE (N : ℕ) (c : ℝ) (f : MvPowerSeries (Fin n) P) : Prop :=
  ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P), (∀ s, ‖a s‖ * v (h s) ≤ c) ∧
    CoeffEqOnBox p N f (∑ s, a s • Θ (h s))

variable {v Θ p}

lemma HasBoxPresentationLE.mono {N : ℕ} {c c' : ℝ} {f : MvPowerSeries (Fin n) P} (h : HasBoxPresentationLE v Θ p N c f)
    (hc : c ≤ c') : HasBoxPresentationLE v Θ p N c' f := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, fun s => (hc' s).trans hc, he⟩

lemma HasBoxPresentationLE.congr {N : ℕ} {c : ℝ} {f g : MvPowerSeries (Fin n) P} (h : HasBoxPresentationLE v Θ p N c f)
    (hfg : CoeffEqOnBox p N g f) : HasBoxPresentationLE v Θ p N c g := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, hc', hfg.trans he⟩

lemma HasBoxPresentationLE.of_level_le {N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') {c : ℝ} {f : MvPowerSeries (Fin n) P}
    (h : HasBoxPresentationLE v Θ p N' c f) : HasBoxPresentationLE v Θ p N c f := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, hc', he.mono hp hN⟩

lemma HasBoxPresentationLE.zero (N : ℕ) (c : ℝ) : HasBoxPresentationLE v Θ p N c 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simpa using CoeffEqOnBox.refl p N 0⟩

lemma HasBoxPresentationLE.add {N : ℕ} {c : ℝ} {f g : MvPowerSeries (Fin n) P} (hf : HasBoxPresentationLE v Θ p N c f)
    (hg : HasBoxPresentationLE v Θ p N c g) : HasBoxPresentationLE v Θ p N c (f + g) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  obtain ⟨r', h', a', hc', he'⟩ := hg
  refine ⟨r + r', Fin.append h h', Fin.append a a', fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa using hc s
    · simpa using hc' s
  · rw [Fin.sum_univ_add]
    simpa using he.add he'

lemma HasBoxPresentationLE.smul {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (hf : HasBoxPresentationLE v Θ p N c f) (b : P) :
    HasBoxPresentationLE v Θ p N (‖b‖ * c) (b • f) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  refine ⟨r, h, fun s => b * a s, fun s => ?_, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc s) (norm_nonneg _)
  · have hs := he.smul b
    rw [Finset.smul_sum] at hs
    simpa [smul_smul] using hs

lemma HasBoxPresentationLE.smul_generator (N : ℕ) (b : P) (g : K) : HasBoxPresentationLE v Θ p N (‖b‖ * v g) (b • Θ g) :=
  ⟨1, fun _ => g, fun _ => b, fun _ => le_rfl, by simpa using CoeffEqOnBox.refl p N (b • Θ g)⟩

lemma HasBoxPresentationLE.mul {N : ℕ} {c d : ℝ} {f g : MvPowerSeries (Fin n) P} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hf : HasBoxPresentationLE v Θ p N c f) (hg : HasBoxPresentationLE v Θ p N d g) : HasBoxPresentationLE v Θ p N (c * d) (f * g) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  obtain ⟨r', h', a', hc', he'⟩ := hg
  let e := (finProdFinEquiv : Fin r × Fin r' ≃ Fin (r * r'))
  refine ⟨r * r', fun t => h (e.symm t).1 * h' (e.symm t).2,
    fun t => a (e.symm t).1 * a' (e.symm t).2, fun t => ?_, ?_⟩
  · rw [norm_mul, map_mul, NNReal.coe_mul]
    calc ‖a (e.symm t).1‖ * ‖a' (e.symm t).2‖ * ((v (h (e.symm t).1) : ℝ) * v (h' (e.symm t).2))
        = (‖a (e.symm t).1‖ * v (h (e.symm t).1)) * (‖a' (e.symm t).2‖ * v (h' (e.symm t).2)) := by
          ring
      _ ≤ c * d := mul_le_mul (hc _) (hc' _) (by positivity) hc0
  · refine (he.mul he').trans ?_
    have key : (∑ t, (a (e.symm t).1 * a' (e.symm t).2) •
        Θ (h (e.symm t).1 * h' (e.symm t).2)) =
        (∑ s, a s • Θ (h s)) * ∑ s, a' s • Θ (h' s) := by
      rw [← Fintype.sum_equiv e (fun x : Fin r × Fin r' => (a x.1 * a' x.2) • Θ (h x.1 * h' x.2))
        _ (fun x => by simp), Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, smul_mul_smul_comm]
    rw [key]
    exact CoeffEqOnBox.refl _ _ _

end

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

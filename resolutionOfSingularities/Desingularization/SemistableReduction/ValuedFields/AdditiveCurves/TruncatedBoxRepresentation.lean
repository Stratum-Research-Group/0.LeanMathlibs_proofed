import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoxContraction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UltrametricOrthogonality
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries

section
variable {P : Type u} [CommRing P] {n : ℕ}

lemma monomial_eq_prod (I : Fin n →₀ ℕ) :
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

noncomputable def boxFamily (p N : ℕ) (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (p ^ N)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_box {p N : ℕ} (I : Fin n →₀ ℕ) : I ∈ boxFamily p N n ↔ box p N I := by
  simp only [boxFamily, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa using hf i
  · intro h
    exact ⟨I, fun i => h i, by simp⟩

instance instDecidablePredBox (p N : ℕ) : DecidablePred (box (n := n) p N) :=
  fun I => by unfold box; infer_instance

noncomputable def truncatedBox (p N : ℕ) (f : MvPowerSeries (Fin n) P) : MvPowerSeries (Fin n) P :=
  ∑ I ∈ boxFamily p N n, monomial I (coeff I f)

lemma coeff_truncate (p N : ℕ) (f : MvPowerSeries (Fin n) P) (J : Fin n →₀ ℕ) :
    coeff J (truncatedBox p N f) = if box p N J then coeff J f else 0 := by
  classical
  simp only [truncatedBox, map_sum, coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp only [mem_box]

lemma equiv_truncate (p N : ℕ) (f : MvPowerSeries (Fin n) P) : BoxEquiv p N (truncatedBox p N f) f := fun J hJ => by
  rw [coeff_truncate, if_pos hJ]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] (v : Valuation K ℝ≥0) {n : ℕ} (Θ : K →ₐ[k] MvPowerSeries (Fin n) P) (p : ℕ)

def Representation (N : ℕ) (c : ℝ) (f : MvPowerSeries (Fin n) P) : Prop :=
  ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P), (∀ s, ‖a s‖ * v (h s) ≤ c) ∧
    BoxEquiv p N f (∑ s, a s • Θ (h s))

variable {v Θ p}

lemma Representation.mono {N : ℕ} {c c' : ℝ} {f : MvPowerSeries (Fin n) P} (h : Representation v Θ p N c f)
    (hc : c ≤ c') :
    Representation v Θ p N c' f := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, fun s => (hc' s).trans hc, he⟩

lemma Representation.congr {N : ℕ} {c : ℝ} {f g : MvPowerSeries (Fin n) P} (h : Representation v Θ p N c f)
    (hfg : BoxEquiv p N g f) : Representation v Θ p N c g := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, hc', hfg.trans he⟩

lemma Representation.lower_level {N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') {c : ℝ} {f : MvPowerSeries (Fin n) P}
    (h : Representation v Θ p N' c f) : Representation v Θ p N c f := by
  obtain ⟨r, h, a, hc', he⟩ := h
  exact ⟨r, h, a, hc', he.mono hp hN⟩

lemma Representation.zero (N : ℕ) (c : ℝ) : Representation v Θ p N c 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simpa using BoxEquiv.refl p N 0⟩

lemma Representation.add {N : ℕ} {c : ℝ} {f g : MvPowerSeries (Fin n) P} (hf : Representation v Θ p N c f)
    (hg : Representation v Θ p N c g) : Representation v Θ p N c (f + g) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  obtain ⟨r', h', a', hc', he'⟩ := hg
  refine ⟨r + r', Fin.append h h', Fin.append a a', fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa using hc s
    · simpa using hc' s
  · rw [Fin.sum_univ_add]
    simpa using he.add he'

lemma Representation.smul {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (hf : Representation v Θ p N c f) (b : P) :
    Representation v Θ p N (‖b‖ * c) (b • f) := by
  obtain ⟨r, h, a, hc, he⟩ := hf
  refine ⟨r, h, fun s => b * a s, fun s => ?_, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc s) (norm_nonneg _)
  · have key := he.smul b
    rw [Finset.smul_sum] at key
    simpa [smul_smul] using key

lemma Representation.single (N : ℕ) (b : P) (g : K) : Representation v Θ p N (‖b‖ * v g) (b • Θ g) :=
  ⟨1, fun _ => g, fun _ => b, fun _ => le_rfl, by simpa using BoxEquiv.refl p N (b • Θ g)⟩

lemma Representation.mul {N : ℕ} {c d : ℝ} {f g : MvPowerSeries (Fin n) P} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hf : Representation v Θ p N c f) (hg : Representation v Θ p N d g) : Representation v Θ p N (c * d) (f * g) := by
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
    have key : (∑ t, (a (e.symm t).1 * a' (e.symm t).2) • Θ (h (e.symm t).1 * h' (e.symm t).2)) =
        (∑ s, a s • Θ (h s)) * ∑ s, a' s • Θ (h' s) := by
      rw [← Fintype.sum_equiv e (fun x : Fin r × Fin r' => (a x.1 * a' x.2) • Θ (h x.1 * h' x.2))
        _ (fun x => by simp), Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, smul_mul_smul_comm]
    rw [key]
    exact BoxEquiv.refl _ _ _

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes

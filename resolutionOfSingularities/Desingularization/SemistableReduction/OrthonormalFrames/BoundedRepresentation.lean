import Desingularization.SemistableReduction.OrthonormalFrames.PowerSpanMonomials
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p : ℕ} {n : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

def IsBoundedRepresentation (η : K →ₐ[k] P) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (p D : ℕ) (f : MvPowerSeries (Fin n) P)
    (C : ℝ) : Prop :=
  ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ C) ∧
    Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p D (∑ s, a s • Φ (h s)) f

lemma IsBoundedRepresentation.mono {D : ℕ} {f : MvPowerSeries (Fin n) P} {C C' : ℝ} (h : IsBoundedRepresentation η Φ p D f C) (hC : C ≤ C') :
    IsBoundedRepresentation η Φ p D f C' := by
  obtain ⟨r, g, a, h1, h2⟩ := h
  exact ⟨r, g, a, fun s => (h1 s).trans hC, h2⟩

lemma isBoundedRepresentation_one (D : ℕ) : IsBoundedRepresentation η Φ p D 1 1 :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => by simp, by
    intro I _; simp⟩

lemma IsBoundedRepresentation.mul {D : ℕ} {f g : MvPowerSeries (Fin n) P} {C C' : ℝ} (hf : IsBoundedRepresentation η Φ p D f C)
    (hg : IsBoundedRepresentation η Φ p D g C') (hC : 0 ≤ C) : IsBoundedRepresentation η Φ p D (f * g) (C * C') := by
  obtain ⟨r, h, a, h1, h2⟩ := hf
  obtain ⟨r', h', a', h1', h2'⟩ := hg
  refine ⟨r * r', fun s => h (finProdFinEquiv.symm s).1 * h' (finProdFinEquiv.symm s).2,
    fun s => a (finProdFinEquiv.symm s).1 * a' (finProdFinEquiv.symm s).2, fun s => ?_, ?_⟩
  · rw [norm_mul, map_mul, norm_mul]
    have e1 := h1 (finProdFinEquiv.symm s).1
    have e2 := h1' (finProdFinEquiv.symm s).2
    calc ‖a (finProdFinEquiv.symm s).1‖ * ‖a' (finProdFinEquiv.symm s).2‖ *
          (‖η (h (finProdFinEquiv.symm s).1)‖ * ‖η (h' (finProdFinEquiv.symm s).2)‖)
        = (‖a (finProdFinEquiv.symm s).1‖ * ‖η (h (finProdFinEquiv.symm s).1)‖) *
          (‖a' (finProdFinEquiv.symm s).2‖ * ‖η (h' (finProdFinEquiv.symm s).2)‖) := by ring
      _ ≤ C * C' := mul_le_mul e1 e2 (by positivity) hC
  · have : (∑ s : Fin (r * r'), (a (finProdFinEquiv.symm s).1 * a' (finProdFinEquiv.symm s).2) •
        Φ (h (finProdFinEquiv.symm s).1 * h' (finProdFinEquiv.symm s).2)) =
        (∑ s, a s • Φ (h s)) * (∑ s, a' s • Φ (h' s)) := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun s => ?_
      simp only [map_mul, smul_mul_smul_comm]
    rw [this]
    exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.mul h2 h2'

lemma isBoundedRepresentation_pow {D : ℕ} {f : MvPowerSeries (Fin n) P} {C : ℝ} (hf : IsBoundedRepresentation η Φ p D f C) (hC : 0 ≤ C) (e : ℕ) :
    IsBoundedRepresentation η Φ p D (f ^ e) (C ^ e) := by
  induction e with
  | zero => simpa using isBoundedRepresentation_one D
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hf (pow_nonneg hC e)

lemma isBoundedRepresentation_prod {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) P) (C : ι → ℝ)
    (hf : ∀ i ∈ s, IsBoundedRepresentation η Φ p D (f i) (C i)) (hC : ∀ i ∈ s, 0 ≤ C i) :
    IsBoundedRepresentation η Φ p D (∏ i ∈ s, f i) (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isBoundedRepresentation_one D
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hC i (Finset.mem_insert_of_mem hi)))
      (hC a (Finset.mem_insert_self _ _))

variable (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
include vc

lemma isBoundedRepresentation_X (D : ℕ) (m : Fin n) {c : ℝ} (hc : 1 < c) : IsBoundedRepresentation η Φ p D (X m) c := by
  obtain ⟨r, h, a, h1, h2⟩ := vc.gen D m c hc
  exact ⟨r, h, a, h1, fun I hI => h2 I hI⟩

lemma isBoundedRepresentation_monomial (D : ℕ) (I : Fin n →₀ ℕ) {c : ℝ} (hc : 1 < c) :
    IsBoundedRepresentation η Φ p D (monomial I 1) (c ^ ∑ m, I m) := by
  classical
  have key : ∀ d : Fin n →₀ ℕ, (monomial d (1 : P) : MvPowerSeries (Fin n) P) =
      d.prod fun s e => (X s : MvPowerSeries (Fin n) P) ^ e := by
    intro d
    induction d using Finsupp.induction with
    | zero => simp
    | single_add a b f ha hb ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ← ih,
        Finsupp.prod_single_index (by simp), X_pow_eq, monomial_mul_monomial, one_mul]
  have e1 : (monomial I (1 : P) : MvPowerSeries (Fin n) P) = ∏ m, X m ^ I m := by
    rw [key, Finsupp.prod_fintype _ _ (by simp)]
  rw [e1, ← Finset.prod_pow_eq_pow_sum]
  exact isBoundedRepresentation_prod _ _ _ (fun m _ => isBoundedRepresentation_pow (isBoundedRepresentation_X vc D m hc) (by linarith) _)
    (fun m _ => pow_nonneg (by linarith) _)

end
end Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans

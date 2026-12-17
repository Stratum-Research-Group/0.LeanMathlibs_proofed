import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.CoeffsNormLeOne
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
open Polynomial Matrix

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {M P : Type u} [Field M] [Field P] (φ : M →+* P)

structure IsDerivationOn (N : Subfield M) (d : M → P) : Prop where
  add : ∀ x ∈ N, ∀ y ∈ N, d (x + y) = d x + d y
  mul : ∀ x ∈ N, ∀ y ∈ N, d (x * y) = φ x * d y + φ y * d x

variable {φ} {N : Subfield M} {d : M → P}

lemma IsDerivationOn.map_zero (h : IsDerivationOn φ N d) : d 0 = 0 := by
  have := h.add 0 N.zero_mem 0 N.zero_mem; simpa using this

lemma IsDerivationOn.map_one (h : IsDerivationOn φ N d) : d 1 = 0 := by
  have := h.mul 1 N.one_mem 1 N.one_mem; simp at this; linear_combination this

lemma IsDerivationOn.map_neg (h : IsDerivationOn φ N d) {x : M} (hx : x ∈ N) : d (-x) = -d x := by
  have := h.add x hx (-x) (N.neg_mem hx); rw [add_neg_cancel, h.map_zero] at this
  linear_combination -this

lemma IsDerivationOn.map_inv (h : IsDerivationOn φ N d) {x : M} (hx : x ∈ N) (hx0 : x ≠ 0) :
    d x⁻¹ = -(d x) / (φ x) ^ 2 := by
  have h1 := h.mul x hx x⁻¹ (N.inv_mem hx)
  rw [mul_inv_cancel₀ hx0, h.map_one] at h1
  have hφ : φ x ≠ 0 := (map_ne_zero φ).2 hx0
  rw [map_inv₀] at h1
  have h2 : φ x * (φ x)⁻¹ = 1 := mul_inv_cancel₀ hφ
  rw [eq_div_iff (pow_ne_zero 2 hφ)]
  linear_combination (-φ x) * h1 - (d x) * h2

lemma IsDerivationOn.map_pow (h : IsDerivationOn φ N d) {x : M} (hx : x ∈ N) (n : ℕ) :
    d (x ^ n) = (n : P) * φ x ^ (n - 1) * d x := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h.mul _ (N.pow_mem hx n) _ hx, ih, _root_.map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

lemma IsDerivationOn.map_sum (h : IsDerivationOn φ N d) {ι : Type*} (s : Finset ι) (f : ι → M) (hf : ∀ i ∈ s, f i ∈ N) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h.add _ (hf a (Finset.mem_insert_self a s)) _ (N.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma IsDerivationOn.eq_zero_of_mem_closure (h : IsDerivationOn φ N d) {S : Set M} (hS : S ⊆ N) (h0 : ∀ s ∈ S, d s = 0) :
    ∀ x ∈ Subfield.closure S, d x = 0 := by
  have hle : Subfield.closure S ≤ N := (Subfield.closure_le).2 hS
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx => exact h0 x hx
  | one => exact h.map_one
  | add x y hx hy ihx ihy => rw [h.add x (hle hx) y (hle hy), ihx, ihy, add_zero]
  | neg x hx ihx => rw [h.map_neg (hle hx), ihx, neg_zero]
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, _root_.inv_zero, h.map_zero]
    · rw [h.map_inv (hle hx) hx0, ihx]; simp
  | mul x y hx hy ihx ihy => rw [h.mul x (hle hx) y (hle hy), ihx, ihy]; simp

lemma IsDerivationOn.map_eval (h : IsDerivationOn φ N d) {x : M} (hx : x ∈ N) (q : M[X]) (hq : ∀ n, q.coeff n ∈ N)
    (hq0 : ∀ n, d (q.coeff n) = 0) : d (q.eval x) = φ (q.derivative.eval x) * d x := by
  rw [eval_eq_sum_range, derivative_eval, h.map_sum _ _ fun n _ => N.mul_mem (hq n) (N.pow_mem hx n)]
  rw [Polynomial.sum_over_range' _ (fun n => by simp) _ (Nat.lt_succ_self _)]
  rw [_root_.map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h.mul _ (hq n) _ (N.pow_mem hx n), hq0 n, mul_zero, add_zero, h.map_pow hx]
  simp only [map_mul, _root_.map_pow, map_natCast]; ring

lemma IsDerivationOn.eq_zero_of_separable_over (h : IsDerivationOn φ N d) {F : Subfield M} (hFN : F ≤ N)
    (hF : ∀ b ∈ F, d b = 0) {x : M} (hx : x ∈ N) (q : M[X]) (hq : ∀ n, q.coeff n ∈ F)
    (h1 : q.eval x = 0) (h2 : q.derivative.eval x ≠ 0) : d x = 0 := by
  have := h.map_eval hx q (fun n => hFN (hq n)) (fun n => hF _ (hq n))
  rw [h1, h.map_zero] at this
  have hφ : φ (q.derivative.eval x) ≠ 0 := (map_ne_zero φ).2 h2
  exact (mul_eq_zero.1 this.symm).resolve_left hφ

end

section
variable {k M P : Type u} [Field k] [Field M] [Algebra k M] [Field P] {φ : M →+* P}
  {B : IntermediateField k M}

theorem derivation_eq_zero_of_isSeparatingTranscendenceBasisOver {σ : Type} {y : σ → M} (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) {N : Subfield M}
    (hBN : ∀ b ∈ B, b ∈ N) (hyN : ∀ s, y s ∈ N) {d : M → P} (h : IsDerivationOn φ N d)
    (hdB : ∀ b ∈ B, d b = 0) (hdy : ∀ s, d (y s) = 0) : ∀ x ∈ N, d x = 0 := by
  set F := IntermediateField.adjoin B (Set.range y) with hFdef
  have hS : Set.range (algebraMap B M) ∪ Set.range y ⊆ N := by
    rintro _ (⟨b, rfl⟩ | ⟨s, rfl⟩)
    · exact hBN b b.2
    · exact hyN s
  have hFN : F.toSubfield ≤ N := by
    rw [IntermediateField.adjoin_toSubfield]; exact (Subfield.closure_le).2 hS
  have hFk : ∀ b ∈ F.toSubfield, d b = 0 := by
    rw [IntermediateField.adjoin_toSubfield]
    refine h.eq_zero_of_mem_closure hS ?_
    rintro _ (⟨b, rfl⟩ | ⟨s, rfl⟩)
    · exact hdB b b.2
    · exact hdy s
  intro x hx
  have hs : IsSeparable F x := hsep.2 x
  refine h.eq_zero_of_separable_over hFN hFk hx ((minpoly F x).map (algebraMap F M)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]; exact (Polynomial.coeff (minpoly F x) n).2
  · rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval F x
  · rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval F x)

variable {m : ℕ}

def derivMatrix (y : Fin m → M) (δ : Fin m → M → P) : Matrix (Fin m) (Fin m) P := Matrix.of fun b l => δ l (y b)

variable {y : Fin m → M} {δ : Fin m → M → P}

theorem exists_derivation_eq_sum_mul (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) (hδ : ∀ l, IsDerivationOn φ ⊤ (δ l)) (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivMatrix y δ).det ≠ 0) {N : Subfield M} (hBN : ∀ b ∈ B, b ∈ N) (hyN : ∀ s, y s ∈ N)
    {e : M → P} (he : IsDerivationOn φ N e) (heB : ∀ b ∈ B, e b = 0) :
    ∃ w : Fin m → P, ∀ x ∈ N, e x = ∑ l, w l * δ l x := by
  set A := derivMatrix y δ with hAdef
  set w := A⁻¹ *ᵥ (fun b => e (y b)) with hw
  have hAw : A *ᵥ w = fun b => e (y b) := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  refine ⟨w, fun x hx => ?_⟩
  have hd : IsDerivationOn φ N (fun x => e x - ∑ l, w l * δ l x) := by
    constructor
    · intro x hx y hy
      rw [he.add x hx y hy]
      simp only [(hδ _).add x trivial y trivial, mul_add, Finset.sum_add_distrib]; ring
    · intro x hx y hy
      rw [he.mul x hx y hy]
      simp only [(hδ _).mul x trivial y trivial, mul_add, Finset.sum_add_distrib, mul_sub,
        Finset.mul_sum]
      ring_nf
  have := derivation_eq_zero_of_isSeparatingTranscendenceBasisOver hsep hBN hyN hd (fun b hb => by simp [heB b hb, hδB _ b hb])
    (fun s => by
      have := congrFun hAw s
      simp only [Matrix.mulVec, dotProduct, hAdef, derivMatrix, Matrix.of_apply] at this
      simp only [sub_eq_zero]; rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _) x hx
  exact sub_eq_zero.1 this

noncomputable def gradientCoords (y : Fin m → M) (δ : Fin m → M → P) (f : M) : Fin m → P := ((derivMatrix y δ).transpose)⁻¹ *ᵥ fun l => δ l f

lemma sum_gradientCoords_mul_eq (hA : (derivMatrix y δ).det ≠ 0) (f : M) (l : Fin m) :
    δ l f = ∑ b, gradientCoords y δ f b * δ l (y b) := by
  have hU : IsUnit ((derivMatrix y δ).transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hA
  have h : (derivMatrix y δ).transpose *ᵥ gradientCoords y δ f = fun l => δ l f := by
    rw [gradientCoords, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have := congrFun h l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, derivMatrix, Matrix.of_apply] at this
  rw [← this]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem derivationOn_eq_sum_gradientCoords_mul (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) (hδ : ∀ l, IsDerivationOn φ ⊤ (δ l)) (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivMatrix y δ).det ≠ 0) {N : Subfield M} (hBN : ∀ b ∈ B, b ∈ N) (hyN : ∀ s, y s ∈ N)
    {e : M → P} (he : IsDerivationOn φ N e) (heB : ∀ b ∈ B, e b = 0) {f : M} (hf : f ∈ N) :
    e f = ∑ b, gradientCoords y δ f b * e (y b) := by
  obtain ⟨w, hw⟩ := exists_derivation_eq_sum_mul hsep hδ hδB hA hBN hyN he heB
  rw [hw f hf]
  simp only [sum_gradientCoords_mul_eq hA f, Finset.mul_sum, hw _ (hyN _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open MvPolynomial
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ} (t : Fin n → K) (d : Fin n → Derivation F K K)

theorem derivation_aeval (hd : ∀ i j, d i (t j) = if i = j then t j else 0) (i : Fin n) (G : MvPolynomial (Fin n) F) :
    d i (aeval t G) = t i * aeval t (pderiv i G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, mul_add]
  | mul_X G j ih =>
    rw [map_mul, aeval_X, Derivation.leibniz, ih, hd, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, aeval_X, pderiv_X]
    by_cases h : i = j
    · subst h; simp; ring
    · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]; simp; ring

theorem totalDegree_pderiv_lt (i : Fin n) (G : MvPolynomial (Fin n) F) (h0 : 0 < G.totalDegree) :
    (pderiv i G).totalDegree < G.totalDegree := by
  rw [totalDegree, Finset.sup_lt_iff h0]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ G.support := mem_support_iff.2 (left_ne_zero_of_mul hm)
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem algebraicIndependent_of_derivation (p : ℕ) [hp : Fact p.Prime] [CharP F p] [PerfectRing F p]
    (hd : ∀ i j, d i (t j) = if i = j then t j else 0) (ht0 : ∀ i, t i ≠ 0) : AlgebraicIndependent F t := by
  have : CharP K p := .of_ringHom_of_ne_zero (algebraMap F K) p hp.out.ne_zero
  by_contra hcon
  rw [algebraicIndependent_iff] at hcon
  push Not at hcon
  obtain ⟨G₀, hG₀, hG₀0⟩ := hcon
  obtain ⟨G, ⟨hG0, hG⟩, hmin⟩ := WellFounded.has_min (measure (fun G : MvPolynomial (Fin n) F => G.totalDegree)).wf
    {G | G ≠ 0 ∧ aeval t G = 0} ⟨G₀, hG₀0, hG₀⟩
  have HF : ∀ F' : MvPolynomial (Fin n) F, F' ≠ 0 → aeval t F' = 0 → G.totalDegree ≤ F'.totalDegree :=
    fun F' h1 h2 => not_lt.1 (hmin F' ⟨h1, h2⟩)
  have H : ∀ s : Finset K, LinearIndepOn F id (s : Set K) → LinearIndepOn F (fun x => x ^ p) (s : Set K) := by
    intro s hs
    apply hs.map_of_injective_injective (frobeniusEquiv F p).symm (frobenius K p).toAddMonoidHom
    case hc =>
      intro r m
      change ((frobeniusEquiv F p).symm r • m) ^ p = r • m ^ p
      rw [Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow_p, ← Algebra.smul_def]
    all_goals simp [frobenius]
  obtain ⟨i, σ, hσ, hpi⟩ := exists_mem_support_not_dvd_of_forall_totalDegree_le p hp.out H HF hG0 hG
  have hσi : σ i ≠ 0 := fun h => hpi (h ▸ dvd_zero p)
  have hdeg : 0 < G.totalDegree := by
    refine lt_of_lt_of_le (Nat.pos_of_ne_zero hσi) (le_trans ?_ (le_totalDegree hσ))
    exact Finset.single_le_sum (f := fun j => σ j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hσi)
  have h1 := derivation_aeval t d hd i G
  rw [hG, map_zero] at h1
  have h2 : aeval t (pderiv i G) = 0 := (mul_eq_zero.1 h1.symm).resolve_left (ht0 i)
  have h3 : pderiv i G ≠ 0 := by
    intro h0
    have h4 := coeff_pderiv (i := i) G (σ - Finsupp.single i 1)
    have hle : Finsupp.single i 1 ≤ σ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hσi)
    rw [h0, MvPolynomial.coeff_zero_apply, tsub_add_cancel_of_le hle] at h4
    have h5 : ((((σ - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) : F) + 1) = ((σ i : ℕ) : F) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hσi)]
    rw [h5] at h4
    rcases mul_eq_zero.1 h4.symm with h6 | h6
    · exact (mem_support_iff.1 hσ) h6
    · exact hpi ((CharP.cast_eq_zero_iff F p _).1 h6)
  exact absurd (HF _ h3 h2) (not_le.2 (totalDegree_pderiv_lt i G hdeg))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

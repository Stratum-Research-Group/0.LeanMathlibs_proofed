import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Dehomogenization

section
variable {κ : Type u} [Field κ] {σ τ : Type*}

lemma totalDegree_aeval_le_of_totalDegree_le_one (g : σ → MvPolynomial τ κ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (P : MvPolynomial σ κ) : (aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hs)
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  calc s i * (g i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = s i := mul_one _

noncomputable def dehomogenize (e : ℕ) : MvPolynomial (Option (Fin e)) κ →ₐ[κ] MvPolynomial (Fin e) κ :=
  aeval (fun o => Option.elim o 1 X)

lemma totalDegree_dehomogenize_le (e : ℕ) (P : MvPolynomial (Option (Fin e)) κ) :
    (dehomogenize e P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_aeval_le_of_totalDegree_le_one
  intro o
  cases o with
  | none => simp
  | some i => simp [totalDegree_X]

lemma exists_isHomogeneous_dehomogenize_eq (e : ℕ) (q : MvPolynomial (Fin e) κ) (n : ℕ) (hq : q.totalDegree ≤ n) :
    ∃ Q : MvPolynomial (Option (Fin e)) κ, Q.IsHomogeneous n ∧ dehomogenize e Q = q := by
  refine ⟨∑ s ∈ q.support, X none ^ (n - Finsupp.degree s) * rename some (monomial s (coeff s q)),
    ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro s hs
    have h1 : Finsupp.degree s ≤ n := le_trans (le_totalDegree hs) hq
    have := (isHomogeneous_X_pow (R := κ) (none : Option (Fin e)) (n - Finsupp.degree s)).mul
      ((isHomogeneous_monomial (coeff s q) (d := s) rfl).rename_isHomogeneous (f := some))
    rwa [Nat.sub_add_cancel h1] at this
  · rw [map_sum]
    conv_rhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ((fun o : Option (Fin e) => Option.elim o (1 : MvPolynomial (Fin e) κ) X) ∘ some) = X := by
      funext i; rfl
    simp only [dehomogenize, map_mul, map_pow, aeval_X, aeval_rename]
    rw [this, aeval_X_left_apply]
    show (1 : MvPolynomial (Fin e) κ) ^ _ * _ = _
    rw [one_pow, one_mul]

lemma homogeneousComponent_mul_of_isHomogeneous {ν : Type*} (c g : MvPolynomial ν κ) (k M : ℕ) (hg : g.IsHomogeneous k) :
    homogeneousComponent M (c * g) =
      if k ≤ M then homogeneousComponent (M - k) c * g else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have hterm : ∀ i, homogeneousComponent M (homogeneousComponent i c * g) =
      if M = i + k then homogeneousComponent i c * g else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i c).mul hg)
  simp_rw [hterm]
  split_ifs with hkM
  · have hiff : ∀ i, (M = i + k) ↔ (i = M - k) := fun i => by omega
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [homogeneousComponent_eq_zero, zero_mul]
      simp only [Finset.mem_range, not_lt] at hmem
      omega
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega)]

end

end Desingularization.NonarchimedeanAnalysis.Dehomogenization

import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoordinateFrame
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeightedDigits
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem digits_injective (b : ℕ) : ∀ (M : ℕ) (d d' : Fin M → ℕ), (∀ l, d l < b) → (∀ l, d' l < b) →
    ∑ l, d l * b ^ (l : ℕ) = ∑ l, d' l * b ^ (l : ℕ) → d = d'
  | 0, d, d', _, _, _ => funext fun l => l.elim0
  | M + 1, d, d', hd, hd', h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e : ∀ f : Fin (M + 1) → ℕ, ∑ l : Fin M, f l.succ * (b ^ (l : ℕ) * b) =
        b * ∑ l : Fin M, f l.succ * b ^ (l : ℕ) := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, e] at h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0), Nat.mod_eq_of_lt (hd' 0)]
        using this
    have h1 : ∑ l : Fin M, d l.succ * b ^ (l : ℕ) = ∑ l : Fin M, d' l.succ * b ^ (l : ℕ) := by
      have := congrArg (· / b) h
      rwa [Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hd 0),
        Nat.div_eq_of_lt (hd' 0), zero_add, zero_add] at this
    have := digits_injective b M (fun l => d l.succ) (fun l => d' l.succ) (fun l => hd _)
      (fun l => hd' _) h1
    funext l
    exact Fin.cases h0 (fun l => congrFun this l) l

variable {M : ℕ}

theorem weight_eq (N : ℕ) (α : Fin M →₀ ℕ) : weight N α = ∑ l, α l * (N + 1) ^ (l : ℕ) :=
  Finsupp.sum_fintype _ _ (by simp)

theorem weight_injective {N : ℕ} {α β : Fin M →₀ ℕ} (hα : α.degree ≤ N) (hβ : β.degree ≤ N)
    (h : weight N α = weight N β) : α = β := by
  rw [weight_eq, weight_eq] at h
  have := digits_injective (N + 1) M α β
    (fun l => Nat.lt_succ_of_le ((Finsupp.le_degree l α).trans hα))
    (fun l => Nat.lt_succ_of_le ((Finsupp.le_degree l β).trans hβ)) h
  exact Finsupp.ext fun l => congrFun this l

theorem degree_le_of_mem {κ : Type u} [CommRing κ] {G : MvPolynomial (Fin M) κ} {β : Fin M →₀ ℕ}
    (h : β ∈ G.support) : β.degree ≤ G.totalDegree := le_totalDegree h

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeightedDigits

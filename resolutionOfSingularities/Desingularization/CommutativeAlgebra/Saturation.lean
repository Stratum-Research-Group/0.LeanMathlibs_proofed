import Mathlib

open scoped BigOperators

namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation

variable {r : ℕ}

def saturation (M : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∃ n : ℕ, 0 < n ∧ n • a ∈ M}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : (n * m) • (a + b) = m • (n • a) + n • (m • b) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    rw [this]; exact M.add_mem (M.nsmul_mem ha m) (M.nsmul_mem hb n)

theorem mem_saturation {M : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} :
    a ∈ saturation M ↔ ∃ n : ℕ, 0 < n ∧ n • a ∈ M :=
  Iff.rfl

theorem le_saturation (M : AddSubmonoid (Fin r → ℤ)) : M ≤ saturation M :=
  fun a ha => ⟨1, one_pos, by simpa using ha⟩

theorem mem_saturation_of_nsmul_mem (M : AddSubmonoid (Fin r → ℤ)) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ saturation M → a ∈ saturation M := by
  rintro a n hn ⟨m, hm, h⟩
  exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_smul]; exact h⟩

theorem fg_saturation (M : AddSubmonoid (Fin r → ℤ)) (hM : M.FG) : (saturation M).FG := by
  classical
  obtain ⟨G, hG, -⟩ := hM.exists_minimal_closure_eq
  set B : ℤ := ∑ g ∈ G, ∑ i, |g i| with hBdef
  let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
  have hGenMem : ∀ g ∈ G, g ∈ M := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  let generators := G ∪ box.filter (fun x ↦ x ∈ saturation M)
  refine (AddSubmonoid.fg_iff _).2 ⟨↑generators, le_antisymm ?_ ?_, generators.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_saturation M (hGenMem x h)
    · exact (Finset.mem_filter.1 h).2
  · rintro a ⟨n, hn, ha⟩
    rw [← hG, AddSubmonoid.mem_closure_finset] at ha
    obtain ⟨f, -, hf⟩ := ha
    have hfi : ∀ i, ∑ g ∈ G, (f g : ℤ) * g i = (n : ℤ) * a i := by
      intro i
      have := congrFun hf i
      simpa only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply] using this
    set b : Fin r → ℤ := a - ∑ g ∈ G, (f g / n) • g with hb
    have h2 : ∀ g, ((f g % n : ℕ) : ℤ) = (f g : ℤ) - n * ((f g / n : ℕ) : ℤ) := by
      intro g
      rw [eq_sub_iff_add_eq]
      exact_mod_cast Nat.mod_add_div (f g) n
    have hbi : ∀ i, (n : ℤ) * b i = ∑ g ∈ G, ((f g % n : ℕ) : ℤ) * g i := by
      intro i
      have h1 : b i = a i - ∑ g ∈ G, ((f g / n : ℕ) : ℤ) * g i := by
        simp only [hb, Pi.sub_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply,
          Pi.natCast_apply]
      rw [h1, mul_sub, ← hfi i, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      rw [h2]; ring
    have hnb : n • b = ∑ g ∈ G, (f g % n) • g := by
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply]
      exact hbi i
    have hbM : b ∈ saturation M :=
      ⟨n, hn, by rw [hnb]; exact sum_mem fun g hg => nsmul_mem (hGenMem g hg) _⟩
    have hbox : b ∈ box := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc, ← abs_le]
      have hle : (n : ℤ) * |b i| ≤ (n : ℤ) * B := by
        calc (n : ℤ) * |b i| = |(n : ℤ) * b i| := by rw [abs_mul, Nat.abs_cast]
        _ = |∑ g ∈ G, ((f g % n : ℕ) : ℤ) * g i| := by rw [hbi]
        _ ≤ ∑ g ∈ G, |((f g % n : ℕ) : ℤ) * g i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g ∈ G, (n : ℤ) * |g i| := by
            apply Finset.sum_le_sum
            intro g _
            rw [abs_mul, Nat.abs_cast]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact_mod_cast (Nat.mod_lt _ hn).le
        _ = (n : ℤ) * ∑ g ∈ G, |g i| := by rw [Finset.mul_sum]
        _ ≤ (n : ℤ) * B := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro g _
            exact Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
      exact le_of_mul_le_mul_left hle (by exact_mod_cast hn)
    have hab : a = ∑ g ∈ G, (f g / n) • g + b := by rw [hb]; abel
    rw [hab]
    refine add_mem (sum_mem fun g hg => nsmul_mem (AddSubmonoid.subset_closure ?_) _)
      (AddSubmonoid.subset_closure ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ hg)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hbox, hbM⟩))

end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation

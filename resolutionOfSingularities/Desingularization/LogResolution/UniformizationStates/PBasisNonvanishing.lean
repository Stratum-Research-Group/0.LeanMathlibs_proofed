import Desingularization.LogResolution.UniformizationStates.PBasisStabilization
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem ne_zero_of_isPBasis {K : Type u} [Field K] {n : ℕ} {τ : Fin n → K} (hτ : IsPBasis τ) (hq : 1 < ringExpChar K)
    (i : Fin n) : τ i ≠ 0 := by
  classical
  intro h0
  obtain ⟨a, -, hu⟩ := hτ 0
  let e : Fin n → Fin (ringExpChar K) := fun j => if j = i then ⟨1, hq⟩ else ⟨0, by omega⟩
  have hpos : ringExpChar K ≠ 0 := by omega
  have he : (∏ j, τ j ^ ((e j : Fin (ringExpChar K)) : ℕ)) = 0 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [e, h0]
  have h1 : (0 : K) = ∑ I, (∏ j, τ j ^ (I j : ℕ)) * (fun I => if I = e then (1 : K) else 0) I ^ ringExpChar K := by
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro b _ hb
      simp [hb, zero_pow hpos]
    · intro h
      exact absurd (Finset.mem_univ e) h
  have h2 : (0 : K) = ∑ I : Fin n → Fin (ringExpChar K), (∏ j, τ j ^ (I j : ℕ)) *
      (fun _ => (0 : K)) I ^ ringExpChar K := by
    simp [zero_pow hpos]
  have := congrFun ((hu _ h1).trans (hu _ h2).symm) e
  simp at this

end Desingularization.LogResolution.AlgClosedValuedFields

import Mathlib
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PthPowerCoefficients

section
variable (p : ℕ) {K : Type*} [Field K]

def LinearIndependentOverPthPowers {m : ℕ} (b : Fin m → K) : Prop := ∀ a : Fin m → K, ∑ i, b i * a i ^ p = 0 → ∀ i, a i = 0

def HasBoundedPthPowerCoefficients (v : Valuation K ℝ≥0) : Prop :=
  ∀ (m : ℕ) (b : Fin m → K), LinearIndependentOverPthPowers p b →
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : Fin m → K) (i : Fin m), c * v (a i) ^ p ≤ v (∑ j, b j * a j ^ p)
end

lemma sum_mul_pow_eq_sum_mul_sum_pow {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ} {ι : Type*}
    [Fintype ι] (T : ι → K) (β : Fin m → ι → K) (b : Fin m → K)
    (hβ : ∀ j, b j = ∑ I, T I * β j I ^ p) (a : Fin m → K) :
    ∑ j, b j * a j ^ p = ∑ I, T I * (∑ j, β j I * a j) ^ p := by
  simp_rw [hβ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow]; ring

theorem hasBoundedPthPowerCoefficients_of_components {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (v : Valuation K NNReal) {D : ℕ} (t : Fin D → K)
    (ht : ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p)
    (C : NNReal) (hC : 0 < C)
    (hbd : ∀ (a : (Fin D → Fin p) → K) (I : Fin D → Fin p),
      C * v (a I) ^ p ≤ v (∑ J, (∏ i, t i ^ (J i : ℕ)) * a J ^ p)) : HasBoundedPthPowerCoefficients p v := by
  intro m b hb
  set T : (Fin D → Fin p) → K := fun I => ∏ i, t i ^ (I i : ℕ) with hT
  choose β hβ using fun j => (ht (b j)).exists
  let f : (Fin m → K) →ₗ[K] ((Fin D → Fin p) → K) :=
    (Matrix.of fun I j => β j I).mulVecLin
  have hf : ∀ a I, f a I = ∑ j, β j I * a j := by
    intro a I; simp [f, Matrix.mulVec, dotProduct]
  have hS : ∀ a : Fin m → K, ∑ j, b j * a j ^ p = ∑ I, T I * f a I ^ p := by
    intro a
    rw [sum_mul_pow_eq_sum_mul_sum_pow p T β b hβ a]
    simp only [hf]
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have h0 : ∑ j, b j * a j ^ p = 0 := by
      rw [hS a, ha]; simp [zero_pow (Fact.out : p.Prime).ne_zero]
    funext i; exact hb a h0 i
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  set γ : Fin m → (Fin D → Fin p) → K := fun i I => g (fun J => if I = J then 1 else 0) i with hγ
  have hrec : ∀ a i, a i = ∑ I, f a I * γ i I := by
    intro a i
    have h1 : g (f a) = a := by
      have := congrArg (fun φ => φ a) hg; simpa using this
    conv_lhs => rw [← h1]
    rw [LinearMap.pi_apply_eq_sum_univ g (f a)]
    simp [γ, Finset.sum_apply]
  set G : ℝ≥0 := 1 + ∑ i, ∑ I, v (γ i I) with hG
  have hG1 : 1 ≤ G := le_self_add
  have hGpos : 0 < G ^ p := pow_pos (lt_of_lt_of_le one_pos hG1) _
  have hγG : ∀ i I, v (γ i I) ≤ G := by
    intro i I
    calc v (γ i I) ≤ ∑ I', v (γ i I') :=
          Finset.single_le_sum (f := fun I' => v (γ i I')) (fun _ _ => bot_le) (Finset.mem_univ I)
      _ ≤ ∑ i', ∑ I', v (γ i' I') :=
          Finset.single_le_sum (f := fun i' => ∑ I', v (γ i' I')) (fun _ _ => bot_le) (Finset.mem_univ i)
      _ ≤ G := le_add_self
  refine ⟨C / G ^ p, div_pos hC hGpos, ?_⟩
  intro a i
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_max_image Finset.univ (fun I => v (f a I * γ i I))
    Finset.univ_nonempty
  have hai : v (a i) ≤ v (f a I₀) * G := by
    rw [hrec a i]
    refine le_trans (Valuation.map_sum_le v (fun I hI => hI₀ I hI)) ?_
    rw [map_mul]
    gcongr
    exact hγG i I₀
  have hb0 := hbd (f a) I₀
  rw [← hS a] at hb0
  rw [div_mul_eq_mul_div, div_le_iff₀ hGpos]
  calc C * v (a i) ^ p ≤ C * (v (f a I₀) * G) ^ p := by gcongr
    _ = C * v (f a I₀) ^ p * G ^ p := by rw [mul_pow, mul_assoc]
    _ ≤ v (∑ j, b j * a j ^ p) * G ^ p := by gcongr

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PthPowerCoefficients

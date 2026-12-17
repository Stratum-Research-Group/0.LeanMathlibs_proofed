import Desingularization.SemistableReduction.StableCharts.ScaledTruncatedLineSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

noncomputable def translateFun (f : L) : Ω :=
  axisSeries A ((z' : Ω) * a j) (Classical.choose (exists_mul_eq_of_mem_localSubalgebra A f)) /
    axisSeries A ((z' : Ω) * a j) (Classical.choose (Classical.choose_spec (exists_mul_eq_of_mem_localSubalgebra A f)))

include hG hz in
theorem axisSeries_ne_zero_of_mem_localSubalgebra {d : L} (hd : (d : Ω) ∈ A.Sg) (hd0 : (d : Ω) ≠ 0) : axisSeries A ((z' : Ω) * a j) d ≠ 0 := by
  intro h
  have := nnnorm_axisSeries_of_mem_localSubalgebra A hG z' j hz hd
  rw [h, nnnorm_zero] at this
  exact hd0 (nnnorm_eq_zero.mp this.symm)

theorem mul_mem_localSubalgebra {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) : ((f * g : L) : Ω) ∈ A.Sg := by
  push_cast; exact mul_mem hf hg

theorem add_mem_localSubalgebra {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) : ((f + g : L) : Ω) ∈ A.Sg := by
  push_cast; exact add_mem hf hg

include hG hz in
theorem translateFun_eq_div {f n d : L} (hn : (n : Ω) ∈ A.Sg) (hd : (d : Ω) ∈ A.Sg) (hd0 : (d : Ω) ≠ 0) (hfd : f * d = n) :
    translateFun A z' j f (a := a) = axisSeries A ((z' : Ω) * a j) n / axisSeries A ((z' : Ω) * a j) d := by
  obtain ⟨hn', hd', hd0', hfd'⟩ := Classical.choose_spec (Classical.choose_spec (exists_mul_eq_of_mem_localSubalgebra A f))
  unfold translateFun
  set n' := Classical.choose (exists_mul_eq_of_mem_localSubalgebra A f)
  set d' := Classical.choose (Classical.choose_spec (exists_mul_eq_of_mem_localSubalgebra A f))
  have hkey : n * d' = n' * d := by rw [← hfd, show n' = f * d' from hfd'.symm]; ring
  have e1 := axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hn hd'
  have e2 := axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hn' hd
  rw [hkey, e2] at e1
  rw [div_eq_div_iff (axisSeries_ne_zero_of_mem_localSubalgebra A hG z' j hz hd' hd0') (axisSeries_ne_zero_of_mem_localSubalgebra A hG z' j hz hd hd0)]
  rw [e1]

theorem one_mem_localSubalgebra : ((1 : L) : Ω) ∈ A.Sg := by simp

theorem axisSeries_mul_algebraMap (c : k) : axisSeries A ((z' : Ω) * a j) (algebraMap k L c) = algebraMap k Ω c := axisSeries_algebraMap A _ c

noncomputable def translateAlgHom : L →ₐ[k] Ω where
  toFun := translateFun A z' j (a := a)
  map_one' := by
    rw [translateFun_eq_div A hG z' j hz (one_mem_localSubalgebra A) (one_mem_localSubalgebra A) (by simp) (mul_one 1)]
    exact div_self (axisSeries_ne_zero_of_mem_localSubalgebra A hG z' j hz (one_mem_localSubalgebra A) (by simp))
  map_mul' f g := by
    obtain ⟨n₁, d₁, hn₁, hd₁, h₁, e₁⟩ := exists_mul_eq_of_mem_localSubalgebra A f
    obtain ⟨n₂, d₂, hn₂, hd₂, h₂, e₂⟩ := exists_mul_eq_of_mem_localSubalgebra A g
    have h12 : ((d₁ * d₂ : L) : Ω) ≠ 0 := by push_cast; exact mul_ne_zero h₁ h₂
    rw [translateFun_eq_div A hG z' j hz (mul_mem_localSubalgebra A hn₁ hn₂) (mul_mem_localSubalgebra A hd₁ hd₂) h12
        (by rw [← e₁, ← e₂]; ring), translateFun_eq_div A hG z' j hz hn₁ hd₁ h₁ e₁, translateFun_eq_div A hG z' j hz hn₂ hd₂ h₂ e₂,
      axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hn₁ hn₂, axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hd₁ hd₂]
    rw [div_mul_div_comm]
  map_zero' := by
    have h0 : ((0 : L) : Ω) ∈ A.Sg := by simp
    rw [translateFun_eq_div A hG z' j hz h0 (one_mem_localSubalgebra A) (by simp) (zero_mul 1)]
    have : (0 : L) = algebraMap k L 0 := by simp
    rw [this, axisSeries_mul_algebraMap, map_zero, zero_div]
  map_add' f g := by
    obtain ⟨n₁, d₁, hn₁, hd₁, h₁, e₁⟩ := exists_mul_eq_of_mem_localSubalgebra A f
    obtain ⟨n₂, d₂, hn₂, hd₂, h₂, e₂⟩ := exists_mul_eq_of_mem_localSubalgebra A g
    have h12 : ((d₁ * d₂ : L) : Ω) ≠ 0 := by push_cast; exact mul_ne_zero h₁ h₂
    have hn : ((n₁ * d₂ + n₂ * d₁ : L) : Ω) ∈ A.Sg := add_mem_localSubalgebra A (mul_mem_localSubalgebra A hn₁ hd₂) (mul_mem_localSubalgebra A hn₂ hd₁)
    rw [translateFun_eq_div A hG z' j hz hn (mul_mem_localSubalgebra A hd₁ hd₂) h12 (by rw [← e₁, ← e₂]; ring),
      translateFun_eq_div A hG z' j hz hn₁ hd₁ h₁ e₁, translateFun_eq_div A hG z' j hz hn₂ hd₂ h₂ e₂,
      axisSeries_add_of_mem_localSubalgebra A hG z' j hz (mul_mem_localSubalgebra A hn₁ hd₂) (mul_mem_localSubalgebra A hn₂ hd₁), axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hn₁ hd₂,
      axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hn₂ hd₁, axisSeries_mul_of_mem_localSubalgebra A hG z' j hz hd₁ hd₂]
    have s1 := axisSeries_ne_zero_of_mem_localSubalgebra A hG z' j hz hd₁ h₁
    have s2 := axisSeries_ne_zero_of_mem_localSubalgebra A hG z' j hz hd₂ h₂
    field_simp
  commutes' c := by
    have hc : ((algebraMap k L c : L) : Ω) ∈ A.Sg := by
      simp
    rw [translateFun_eq_div A hG z' j hz hc (one_mem_localSubalgebra A) (by simp) (mul_one _), axisSeries_mul_algebraMap]
    have : (1 : L) = algebraMap k L 1 := by simp
    rw [this, axisSeries_mul_algebraMap, map_one, div_one]

theorem translateAlgHom_apply (f : L) : translateAlgHom A hG z' j hz f = translateFun A z' j f (a := a) := rfl

theorem translateAlgHom_of_mem_localSubalgebra {f : L} (hf : (f : Ω) ∈ A.Sg) : translateAlgHom A hG z' j hz f = axisSeries A ((z' : Ω) * a j) f := by
  rw [translateAlgHom_apply, translateFun_eq_div A hG z' j hz hf (one_mem_localSubalgebra A) (by simp) (mul_one f)]
  have : (1 : L) = algebraMap k L 1 := by simp
  rw [this, axisSeries_mul_algebraMap, map_one, div_one]

theorem nnnorm_translateAlgHom (f : L) : ‖translateAlgHom A hG z' j hz f‖₊ = ‖(f : Ω)‖₊ := by
  obtain ⟨n, d, hn, hd, h0, e⟩ := exists_mul_eq_of_mem_localSubalgebra A f
  rw [translateAlgHom_apply, translateFun_eq_div A hG z' j hz hn hd h0 e, nnnorm_div, nnnorm_axisSeries_of_mem_localSubalgebra A hG z' j hz hn, nnnorm_axisSeries_of_mem_localSubalgebra A hG z' j hz hd]
  rw [← e]; push_cast; rw [nnnorm_mul, mul_div_cancel_right₀ _ (nnnorm_ne_zero_iff.mpr h0)]

end
end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows

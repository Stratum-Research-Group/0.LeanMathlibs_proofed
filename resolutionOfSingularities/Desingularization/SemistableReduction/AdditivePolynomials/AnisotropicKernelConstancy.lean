import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.FrobeniusRootCoefficients

open MvPolynomial Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

lemma exists_degree_eq_totalDegree {σ : Type} {κ : Type u} [Field κ] (g : MvPolynomial σ κ)
    (hg : g ≠ 0) : ∃ n ∈ g.support, n.degree = g.totalDegree := by
  have hs : g.support.Nonempty := support_nonempty.2 hg
  obtain ⟨n, hn, h⟩ := Finset.exists_mem_eq_sup g.support hs (fun s => s.sum fun _ e => e)
  exact ⟨n, hn, by rw [totalDegree, h]; rfl⟩

theorem polyMapToAnisotropicKernelConstant {p : ℕ} [hp : Fact p.Prime] : PolyMapToAnisotropicKernelConstant.{u} p := by
  intro κ _ _ r d α hA σ f hf h0
  by_contra hne
  set N := Finset.univ.sup (fun l => p ^ d l * (f l).totalDegree) with hNdef
  have hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => p ^ d l * (f l).totalDegree) (Finset.mem_univ l)
  obtain ⟨l₀, hl₀⟩ : ∃ l, f l ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨l₁, -, hl₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩
    (fun l => p ^ d l * (f l).totalDegree)
  have hpos0 : 0 < p ^ d l₀ * (f l₀).totalDegree :=
    Nat.mul_pos (pow_pos hp.out.pos _) (totalDegree_pos_of_constantCoeff_eq_zero _ (h0 l₀) hl₀)
  have hN1 : N = p ^ d l₁ * (f l₁).totalDegree := hl₁
  have hf1 : f l₁ ≠ 0 := by
    intro h; rw [h, totalDegree_zero, mul_zero] at hN1; have := hN l₀; omega
  obtain ⟨n, hn, hdeg⟩ := exists_degree_eq_totalDegree (f l₁) hf1
  have hm : (p ^ d l₁ • n).degree = N := by rw [map_nsmul, hdeg, hN1, smul_eq_mul]
  have key := coeff_additivePolyEval_of_le_degree d α f h0 N hN (p ^ d l₁ • n) hm.ge
  rw [hf, MvPolynomial.coeff_zero_apply] at key
  have hx := congrFun (hA _ key.symm) l₁
  rw [frobeniusRootCoeff_smul] at hx
  exact (mem_support_iff.1 hn) hx

end Desingularization.SemistableReduction.AdditivePolynomials

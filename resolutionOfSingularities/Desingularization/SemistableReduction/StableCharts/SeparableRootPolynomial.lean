import Desingularization.SemistableReduction.StableCharts.CoefficientNormIntegrality
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem exists_polynomial_root_derivative_ne_zero (A : FormalFlow L) (f : L) :
    ∃ G : Polynomial L, (∀ n, ∃ p : MvPolynomial (Fin A.D) k, G.coeff n = MvPolynomial.aeval A.tt p) ∧
      G.eval f = 0 ∧ (derivative G).eval f ≠ 0 := by
  classical
  set tt' : Fin A.D → Ω := fun i => ((A.tt i : L) : Ω) with htt'
  set M := IntermediateField.adjoin k (Set.range tt') with hM
  have hs : (minpoly M (f : Ω)).Separable := A.sepAlg f
  set mp := minpoly M (f : Ω) with hmp
  have hroot : aeval (f : Ω) mp = 0 := minpoly.aeval M (f : Ω)
  have hder : aeval (f : Ω) (derivative mp) ≠ 0 := hs.aeval_derivative_ne_zero hroot
  have hrep : ∀ n, ∃ r ∈ Algebra.adjoin k (Set.range tt'), ∃ s ∈ Algebra.adjoin k (Set.range tt'),
      s ≠ 0 ∧ ((mp.coeff n : M) : Ω) = r / s := by
    intro n
    obtain ⟨r, hr, s, hs', he⟩ := (mem_adjoin_iff_div).1 (mp.coeff n).2
    by_cases h0 : s = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      rw [he, h0, div_zero, zero_div]
    · exact ⟨r, hr, s, hs', h0, he⟩
  choose r hr s hsm hs0 hrs using hrep
  set T := Finset.range (mp.natDegree + 1)
  set d : Ω := ∏ n ∈ T, s n with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => hs0 n
  set GΩ : Polynomial Ω := C d * mp.map M.val.toRingHom with hGΩ
  have hcoef : ∀ n, GΩ.coeff n ∈ Algebra.adjoin k (Set.range tt') := by
    intro n
    rw [hGΩ, coeff_C_mul, coeff_map]
    by_cases hn : n ∈ T
    · change d * ((mp.coeff n : M) : Ω) ∈ _
      rw [hrs n, hd, ← Finset.mul_prod_erase T s hn]
      have : (s n * ∏ m ∈ T.erase n, s m) * (r n / s n) = r n * ∏ m ∈ T.erase n, s m := by
        calc (s n * ∏ m ∈ T.erase n, s m) * (r n / s n) = (∏ m ∈ T.erase n, s m) * (s n * (r n / s n)) := by ring
          _ = (∏ m ∈ T.erase n, s m) * r n := by rw [mul_div_cancel₀ _ (hs0 n)]
          _ = _ := mul_comm _ _
      rw [this]
      exact mul_mem (hr n) (prod_mem fun m _ => hsm m)
    · have : mp.coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        simp only [T, Finset.mem_range, not_lt] at hn; omega
      rw [this, map_zero, mul_zero]; exact zero_mem _
  have hp : ∀ n, ∃ p : MvPolynomial (Fin A.D) k, MvPolynomial.aeval tt' p = GΩ.coeff n := by
    intro n
    have := hcoef n
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose p hpe using hp
  set GLp : Polynomial L := ∑ n ∈ Finset.range (GΩ.natDegree + 1), monomial n (MvPolynomial.aeval A.tt (p n))
    with hGLp
  have hval : ∀ q : MvPolynomial (Fin A.D) k, ((MvPolynomial.aeval A.tt q : L) : Ω) = MvPolynomial.aeval tt' q :=
    fun q => MvPolynomial.comp_aeval_apply (f := A.tt) L.val q
  have hcoefL : ∀ n, GLp.coeff n = MvPolynomial.aeval A.tt (p n) := by
    intro n
    rw [hGLp, finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · have h1 : GΩ.coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        simp only [Finset.mem_range, not_lt] at hn; omega
      apply Subtype.ext
      rw [hval, hpe, h1]; rfl
  have hmap : GLp.map L.val.toRingHom = GΩ := by
    ext n; rw [coeff_map, hcoefL]; exact (hval (p n)).trans (hpe n)
  have hevL : ∀ q : Polynomial L, ((q.eval f : L) : Ω) = (q.map L.val.toRingHom).eval (f : Ω) := fun q => by
    rw [eval_map]; exact (Polynomial.eval₂_at_apply L.val.toRingHom f).symm
  refine ⟨GLp, fun n => ⟨p n, hcoefL n⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [hevL, hmap, hGΩ, eval_mul, eval_C, eval_map, ZeroMemClass.coe_zero]
    change d * aeval (f : Ω) mp = 0
    rw [hroot, mul_zero]
  · intro h0
    have : (((derivative GLp).eval f : L) : Ω) = 0 := by rw [h0]; rfl
    rw [hevL, ← derivative_map, hmap, hGΩ, derivative_C_mul, eval_mul, eval_C, derivative_map, eval_map] at this
    exact hder ((mul_eq_zero.1 this).resolve_left hd0)

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows

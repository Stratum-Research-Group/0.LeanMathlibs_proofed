import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationIntegerPolynomials
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem exists_poly_simpleRoot_coord (A : FormalFlow L) (f : L) :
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

theorem exists_ne_zero_norm_mul_le_one (S : Finset k) : ∃ c : k, c ≠ 0 ∧ ∀ a ∈ S, ‖algebraMap k Ω (c * a)‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a S _ ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    rcases le_total ‖algebraMap k Ω (c * a)‖ 1 with h | h
    · refine ⟨c, hc0, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact h
      · exact hc b hb
    · have hca : c * a ≠ 0 := by
        intro h0; rw [h0, map_zero, norm_zero] at h; exact absurd h (by norm_num)
      refine ⟨(c * a)⁻¹ * c, mul_ne_zero (inv_ne_zero hca) hc0, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [mul_assoc, inv_mul_cancel₀ hca, map_one, norm_one]
      · rw [mul_assoc, map_mul, norm_mul, map_inv₀, norm_inv]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ h) (norm_nonneg _) (hc b hb)

theorem exists_map_eq_of_norm_coeff_le_one {σ : Type*} (p : MvPolynomial σ k) (h : ∀ d, ‖algebraMap k Ω (p.coeff d)‖ ≤ 1) :
    ∃ q : MvPolynomial σ (groundValuationRing k (normValuation Ω)), MvPolynomial.map (algebraMap (groundValuationRing k (normValuation Ω)) k) q = p := by
  refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
  obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 ha)
  exact ⟨⟨p.coeff d, by
    show ‖algebraMap k Ω (p.coeff d)‖₊ ≤ 1
    exact_mod_cast h d⟩, rfl⟩

theorem exists_poly_simpleRoot_coord_integral (A : FormalFlow L) (f : L) :
    ∃ G : Polynomial L, (∀ n, ∃ p : MvPolynomial (Fin A.D) (groundValuationRing k (normValuation Ω)), G.coeff n = MvPolynomial.aeval A.tt p) ∧
      G.eval f = 0 ∧ (derivative G).eval f ≠ 0 := by
  classical
  obtain ⟨G, hpG, hGf, hG'f⟩ := exists_poly_simpleRoot_coord A f
  choose p hp using hpG
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_norm_mul_le_one (Ω := Ω) ((Finset.range (G.natDegree + 1)).biUnion fun n => (p n).coeffs)
  have hcL : algebraMap k L c ≠ 0 := by simpa using hc0
  refine ⟨C (algebraMap k L c) * G, fun n => ?_, ?_, ?_⟩
  · by_cases hn : n ∈ Finset.range (G.natDegree + 1)
    · obtain ⟨q, hq⟩ := exists_map_eq_of_norm_coeff_le_one (Ω := Ω) (MvPolynomial.C c * p n) (fun d => by
        rw [MvPolynomial.coeff_C_mul]
        by_cases h0 : (p n).coeff d = 0
        · rw [h0, mul_zero, map_zero, norm_zero]; exact zero_le_one
        · exact hc _ (Finset.mem_biUnion.2 ⟨n, hn, MvPolynomial.coeff_mem_coeffs d h0⟩))
      refine ⟨q, ?_⟩
      rw [coeff_C_mul, hp n, ← MvPolynomial.aeval_map_algebraMap k A.tt q, hq, map_mul, MvPolynomial.aeval_C]
    · refine ⟨0, ?_⟩
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range, not_lt] at hn; omega),
        mul_zero, map_zero]
  · rw [eval_mul, hGf, mul_zero]
  · rw [derivative_C_mul, eval_mul, eval_C]; exact mul_ne_zero hcL hG'f

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

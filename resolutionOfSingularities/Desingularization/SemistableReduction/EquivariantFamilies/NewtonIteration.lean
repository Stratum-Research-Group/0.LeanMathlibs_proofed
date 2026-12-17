import Desingularization.SemistableReduction.EquivariantFamilies.TranslatedCoordinates
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)}

noncomputable def newtonIterate (C : MonomialChart (FormalFlows.normValuation Ω) K) (j : Fin C.c) (θ : Ω) (G : Polynomial (MvPolynomial C.CoordinateIndex k)) :
    ℕ → Ω → Ω
  | 0 => fun _ => θ
  | n + 1 => fun b => newtonIterate C j θ G n b - ((derivative (mapCoordinates C G)).eval θ)⁻¹ * (mapTranslatedCoordinates C j G b).eval (newtonIterate C j θ G n b)

variable [IsAlgClosed Ω] {hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)}

theorem norm_newtonIterate_sub_le (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (hstd : C.IsStandardEtale θ G) {b : Ω} (hb : ‖b‖ < 1)
    (n : ℕ) : ‖newtonIterate C j θ G n b - θ‖ ≤ ‖b‖ ∧
      ‖newtonIterate C j θ G n b - translatedPoint C hS j b ⟨θ, mem_localRing_of_isStandardEtale hstd⟩‖ ≤ ‖b‖ ^ (n + 1) := by
  have hθ : ‖θ‖ ≤ 1 := norm_le_one_of_mem_localRing C (mem_localRing_of_isStandardEtale hstd)
  have hz := eval_mapTranslatedCoordinates_translatedPoint_eq_zero (hS := hS) (j := j) hstd hb
  have hzθ : ‖translatedPoint C hS j b ⟨θ, mem_localRing_of_isStandardEtale hstd⟩ - θ‖ < 1 := norm_translatedPoint_sub_lt_one hb _
  have hc := coeffsClose_mapTranslatedCoordinates (j := j) (G := G) htriv hb.le
  have hg := norm_coeff_mapTranslatedCoordinates_le_one (j := j) (G := G) htriv hb.le
  have hzb := norm_root_sub_le_of_coeffsClose hg hc (norm_nonneg _) hb hθ hstd.2.2.1 (norm_eval_derivative_mapCoordinates_eq_one hstd) hz hzθ
  induction n with
  | zero => exact ⟨by simp [newtonIterate], by show ‖θ - _‖ ≤ _; rw [zero_add, pow_one, norm_sub_rev]; exact hzb⟩
  | succ n ih =>
    have h2 : ‖newtonIterate C j θ G (n + 1) b - translatedPoint C hS j b ⟨θ, mem_localRing_of_isStandardEtale hstd⟩‖ ≤ ‖b‖ ^ (n + 2) := by
      refine (norm_newtonStep_sub_root_le hg hc (norm_nonneg _) hb hθ hstd.2.2.1 (norm_eval_derivative_mapCoordinates_eq_one hstd) hz hzθ ih.1).trans ?_
      rw [pow_succ' ‖b‖ (n + 1)]
      exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)
    refine ⟨(norm_sub_le_max_norm_sub _ (translatedPoint C hS j b ⟨θ, mem_localRing_of_isStandardEtale hstd⟩) _).trans (max_le ?_ hzb), h2⟩
    exact h2.trans (pow_le_of_le_one (norm_nonneg _) hb.le (by omega))

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)} [IsAlgClosed Ω] {hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)}

theorem isUniformLimitOfPolynomials_newtonIterate (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (hstd : C.IsStandardEtale θ G) {s₀ : ℝ}
    (hs : s₀ < 1) (n : ℕ) : IsUniformLimitOfPolynomials C.R s₀ (newtonIterate C j θ G n) := by
  have hR : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_localRing C hf
  have hθ : ‖θ‖ ≤ 1 := norm_le_one_of_mem_localRing C (mem_localRing_of_isStandardEtale hstd)
  have hb1 : ∀ n b, ‖b‖ ≤ s₀ → ‖newtonIterate C j θ G n b‖ ≤ 1 := fun n b hb =>
    norm_le_one_of_norm_sub_le_one hθ ((norm_newtonIterate_sub_le (hS := hS) htriv hstd (hb.trans_lt hs) n).1.trans (hb.trans hs.le))
  induction n with
  | zero => exact isUniformLimitOfPolynomials_const (mem_localRing_of_isStandardEtale hstd)
  | succ n ih =>
    have e : newtonIterate C j θ G (n + 1) = fun b => newtonIterate C j θ G n b - ((derivative (mapCoordinates C G)).eval θ)⁻¹ *
        ∑ i ∈ Finset.range (G.natDegree + 1),
          MvPolynomial.aeval (translatedCoordinates C j b) (G.coeff i) * newtonIterate C j θ G n b ^ i := by
      funext b
      change newtonIterate C j θ G n b - _ * (mapTranslatedCoordinates C j G b).eval (newtonIterate C j θ G n b) = _
      rw [eval_eq_sum_range' (n := G.natDegree + 1)
        (Nat.lt_succ_of_le (natDegree_map_le))]
      simp only [coeff_map]
      rfl
    rw [e]
    refine isUniformLimitOfPolynomials_sub ih (isUniformLimitOfPolynomials_mul hR hs.le (isUniformLimitOfPolynomials_const (inv_eval_derivative_mapCoordinates_mem_localRing hstd)) (isUniformLimitOfPolynomials_sum hR _ fun i _ =>
      isUniformLimitOfPolynomials_mul hR hs.le (isUniformLimitOfPolynomials_aeval_translatedCoordinates htriv hs.le _) (isUniformLimitOfPolynomials_pow hR hs.le ih (hb1 n) i)
        fun b hb => (norm_aeval_translatedCoordinates_le htriv _ (hb.trans hs.le)).1) fun _ _ => norm_le_one_of_mem_localRing C (inv_eval_derivative_mapCoordinates_mem_localRing hstd))

theorem isUniformLimitOfPolynomials_translatedPoint_generator (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (hstd : C.IsStandardEtale θ G) {s₀ : ℝ}
    (hs0 : 0 ≤ s₀) (hs : s₀ < 1) : IsUniformLimitOfPolynomials C.R s₀ fun b => translatedPoint C hS j b ⟨θ, mem_localRing_of_isStandardEtale hstd⟩ := by
  refine isUniformLimitOfPolynomials_of_forall_approx fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hs
  refine ⟨newtonIterate C j θ G n, isUniformLimitOfPolynomials_newtonIterate hS htriv hstd hs n, fun b hb => ?_⟩
  rw [norm_sub_rev]
  refine (norm_newtonIterate_sub_le (hS := hS) htriv hstd (hb.trans_lt hs) n).2.trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_
  exact (pow_le_pow_of_le_one hs0 hs.le (Nat.le_succ n)).trans hn.le

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)} [IsAlgClosed Ω]

theorem isUniformLimitOfPolynomials_translatedPoint_of_mem_adjoin (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ < 1) {x : Ω}
    (hx : x ∈ Algebra.adjoin k (insert θ (Set.range C.coordinates))) :
    IsUniformLimitOfPolynomials C.R s₀ fun b => translatedPoint C hS j b ⟨x, adjoin_insert_coordinates_le_localRing hstd hx⟩ := by
  have hR : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_localRing C hf
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · exact isUniformLimitOfPolynomials_translatedPoint_generator htriv hstd hs0 hs
    · refine isUniformLimitOfPolynomials_congr (isUniformLimitOfPolynomials_aeval_translatedCoordinates (j := j) htriv hs.le (MvPolynomial.X i)) fun b hb => ?_
      rw [MvPolynomial.aeval_X]
      exact translatedPoint_coordinates (hb.trans_lt hs) i
  | algebraMap c =>
    refine isUniformLimitOfPolynomials_congr (isUniformLimitOfPolynomials_const (R := C.R) (s₀ := s₀) (C.R.algebraMap_mem c)) fun b _ => ?_
    have e : (⟨algebraMap k Ω c, adjoin_insert_coordinates_le_localRing hstd (Subalgebra.algebraMap_mem _ c)⟩ : C.R) =
      algebraMap k C.R c := rfl
    rw [e, AlgHom.commutes]
  | add x y hx hy ihx ihy =>
    refine isUniformLimitOfPolynomials_congr (isUniformLimitOfPolynomials_add ihx ihy) fun b _ => ?_
    rw [← map_add]; rfl
  | mul x y hx hy ihx ihy =>
    refine isUniformLimitOfPolynomials_congr (isUniformLimitOfPolynomials_mul hR hs.le ihx ihy fun b hb => norm_translatedPoint_le_one (hb.trans_lt hs) _)
      fun b _ => ?_
    rw [← map_mul]; rfl

theorem isUniformLimitOfPolynomials_translatedPoint (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ < 1) (f : C.R) :
    IsUniformLimitOfPolynomials C.R s₀ fun b => translatedPoint C hS j b f := by
  have hR : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_localRing C hf
  obtain ⟨f, hf⟩ := f
  have hf' := hf
  rw [hstd.2.2.2.2] at hf'
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
  have hgR := adjoin_insert_coordinates_le_localRing hstd hg
  have hhR := adjoin_insert_coordinates_le_localRing hstd hh
  have hhi : h⁻¹ ∈ C.R := by
    rw [hstd.2.2.2.2]; exact ⟨1, Subalgebra.one_mem _, h, hh, hh1, by rw [one_div]⟩
  have hh1' : ‖h‖ = 1 := normValuation_eq_one_iff.1 hh1
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1'
  have Ah := isUniformLimitOfPolynomials_translatedPoint_of_mem_adjoin (j := j) hS htriv hstd hs0 hs hh
  obtain ⟨p, hp, hp'⟩ := Ah (1 / 2) (by norm_num)
  have hc : ∀ b, ‖b‖ ≤ s₀ → ‖translatedPoint C hS j b ⟨h, hhR⟩ - h‖ ≤ max (1 / 2) s₀ := fun b hb => by
    have h0 := hp' 0 (by simpa using hs0)
    simp only [translatedPoint_zero] at h0
    change ‖h - p.eval 0‖ ≤ 1 / 2 at h0
    refine (norm_sub_le_max_norm_sub _ (p.eval b) _).trans (max_le ((hp' b hb).trans (le_max_left _ _)) ?_)
    refine (norm_sub_le_max_norm_sub _ (p.eval 0) _).trans (max_le ?_ ?_)
    · exact (norm_eval_sub_eval_le_of_coeffsMem hR hp (hb.trans hs.le) (by simp)).trans (by simpa using le_max_of_le_right hb)
    · rw [norm_sub_rev]; exact h0.trans (le_max_left _ _)
  have Ainv := isUniformLimitOfPolynomials_inv hR hs.le Ah hhi hh1' (le_max_of_le_right hs0) (max_lt (by norm_num) hs) hc
  have Ag := isUniformLimitOfPolynomials_translatedPoint_of_mem_adjoin (j := j) hS htriv hstd hs0 hs hg
  refine isUniformLimitOfPolynomials_congr (isUniformLimitOfPolynomials_mul hR hs.le Ag Ainv fun b hb => norm_translatedPoint_le_one (hb.trans_lt hs) _) fun b _ => ?_
  have e1 : (⟨g / h, hf⟩ : C.R) = ⟨g, hgR⟩ * ⟨h⁻¹, hhi⟩ := Subtype.ext (div_eq_mul_inv g h)
  have e2 : translatedPoint C hS j b ⟨h⁻¹, hhi⟩ = (translatedPoint C hS j b ⟨h, hhR⟩)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have : (⟨h⁻¹, hhi⟩ : C.R) * ⟨h, hhR⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hh0)
    rw [this, map_one]
  rw [e1, map_mul, e2]

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

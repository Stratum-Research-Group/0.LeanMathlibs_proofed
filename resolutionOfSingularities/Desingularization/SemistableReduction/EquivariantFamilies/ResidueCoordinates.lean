import Desingularization.SemistableReduction.EquivariantFamilies.WeightedCoeffEvaluation
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)} [IsAlgClosed Ω]

theorem norm_translatedPoint_eq_of_norm_sub_le (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPoint K u r)
    (hle : ∀ g : C.R, ‖translatedPoint C hS j u g - g‖ ≤ ‖(g : Ω)‖) (g : C.R) :
    ‖translatedPoint C hS j u g‖ = ‖(g : Ω)‖ := by
  refine le_antisymm ?_ (norm_le_norm_translatedPoint_of_isGaussPoint hS htriv hstd hr0 hr hu g)
  have h := norm_sub_le_max_norm_sub (translatedPoint C hS j u g) (g : Ω) 0
  simp only [sub_zero] at h
  exact h.trans (max_le (hle g) le_rfl)

theorem exists_isometric_algHom_extending_localRing {Q : C.R →ₐ[k] Ω} (hQ : ∀ g : C.R, ‖Q g‖ = ‖(g : Ω)‖) :
    ∃ Q' : K →ₐ[k] Ω, (∀ f : C.R, Q' ⟨f, mem_of_mem_localRing C f.2⟩ = Q f) ∧ ∀ z : K, ‖Q' z‖ = ‖(z : Ω)‖ := by
  have hinj : Function.Injective Q := (injective_iff_map_eq_zero Q).2 fun g hg => by
    have h := hQ g
    rw [hg, norm_zero] at h
    exact Subtype.ext (by simpa using (norm_eq_zero.1 h.symm))
  obtain ⟨Q', hQ'⟩ := exists_extension_of_injective C Q hinj
  refine ⟨Q', hQ', fun z => ?_⟩
  obtain ⟨g, h, e⟩ := exists_eq_div C z
  by_cases h0 : (h : Ω) = 0
  · have hz : z = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [hz, map_zero]; simp
  have hzK : z * ⟨h, mem_of_mem_localRing C h.2⟩ = ⟨g, mem_of_mem_localRing C g.2⟩ :=
    Subtype.ext (by change (z : Ω) * h = g; rw [e, div_mul_cancel₀ _ h0])
  have h1 := congrArg Q' hzK
  rw [map_mul, hQ', hQ'] at h1
  have hQh : Q h ≠ 0 := fun e' => h0 (by
    have h2 := hQ h
    rw [e', norm_zero] at h2
    exact norm_eq_zero.1 h2.symm)
  have h3 : Q' z = Q g / Q h := by rw [← h1, mul_div_cancel_right₀ _ hQh]
  rw [h3, norm_div, hQ, hQ, e, norm_div]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)} [IsAlgClosed Ω]

def residueCoordinatesInField (C : MonomialChart (FormalFlows.normValuation Ω) K) (l : Fin C.s) : K := ⟨C.W l, mem_of_mem_localRing C (C.W_mem l)⟩

theorem norm_translatedPoint_sub_lt_of_norm_sub_le (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G)
    (hV : ∀ f : Ω, f ∈ K → f ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin C.r → ℤ,
      ‖f ^ m * ∏ i, C.x i ^ a i‖ = 1)
    (hRs : ∀ e : Ω, e ∈ K → ‖e‖ = 1 → ∃ H : Polynomial (MvPolynomial (Fin C.s) k),
      1 ≤ H.natDegree ∧ ‖MvPolynomial.aeval C.W H.leadingCoeff‖ = 1 ∧
      ‖(H.map (MvPolynomial.aeval C.W).toRingHom).eval e‖ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {u : Ω} (hu : IsGaussPoint K u r)
    (hle : ∀ g : C.R, ‖translatedPoint C hS j u g - g‖ ≤ ‖(g : Ω)‖) (f : C.R) (hf : (f : Ω) ≠ 0) :
    ‖translatedPoint C hS j u f - f‖ < ‖(f : Ω)‖ := by
  by_contra hlt
  have heq : ‖translatedPoint C hS j u f - f‖ = ‖(f : Ω)‖ := le_antisymm (hle f) (not_lt.1 hlt)
  set Q := translatedPoint C hS j u with hQdef
  have hiso := norm_translatedPoint_eq_of_norm_sub_le hS htriv hstd hr0.le hr hu hle
  obtain ⟨Q', hQ', hiso'⟩ := exists_isometric_algHom_extending_localRing (C := C) hiso
  have hfix : ∀ i : C.CoordinateIndex, i ≠ Sum.inr (Sum.inl j) → Q' ⟨C.coordinates i, mem_of_mem_localRing C (coordinates_mem_localRing C i)⟩ = C.coordinates i :=
    fun i hi => by
      rw [hQ' ⟨C.coordinates i, coordinates_mem_localRing C i⟩]
      have h := translatedPoint_coordinates (hS := hS) (j := j) (hu.1.trans_lt hr) i
      rw [h, translatedCoordinates, if_neg hi, add_zero]
  have hfK : (f : Ω) ∈ K := mem_of_mem_localRing C f.2
  have hfp : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hf
  obtain ⟨m, hm, a, ha⟩ := hV f hfK hf
  set e : Ω := (f : Ω) ^ m * ∏ i, C.x i ^ a i with he
  have hxK : ∀ i, C.x i ∈ K := fun i => mem_of_mem_localRing C (C.x_mem i).1
  have heK : e ∈ K := K.mul_mem (pow_mem hfK m)
    (prod_mem fun i _ => K.toSubfield.zpow_mem (hxK i) (a i))
  obtain ⟨H, hd, hlc, hH⟩ := hRs e heK ha
  set d := H.natDegree
  set z : Ω := Q f / f with hz
  have hQf : ‖Q f‖ = ‖(f : Ω)‖ := hiso f
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_div, hQf, div_self hfp.ne']
  have hQe : Q' ⟨e, heK⟩ = e * z ^ m := by
    have e1 : (⟨e, heK⟩ : K) = (⟨f, hfK⟩ : K) ^ m * ∏ i, (⟨C.x i, hxK i⟩ : K) ^ a i :=
      Subtype.ext (by push_cast; rfl)
    have hx : ∀ i, Q' ⟨C.x i, hxK i⟩ = C.x i := fun i => hfix (Sum.inl i) (by simp)
    rw [e1, map_mul, map_pow, map_prod]
    simp only [map_zpow₀, hx]
    rw [hQ' f, hz, he, div_pow]
    field_simp
    rw [hQdef]; ring
  have hW : ∀ l, Q' (residueCoordinatesInField C l) = residueCoordinatesInField C l := fun l => hfix (Sum.inr (Sum.inr l)) (by simp)
  have hHQ : ‖(H.map (MvPolynomial.aeval C.W).toRingHom).eval (e * z ^ m)‖ < 1 := by
    obtain ⟨h1, h2⟩ := algHom_eval₂_aeval_eq_eval_map Q' (residueCoordinatesInField C) hW H ⟨e, heK⟩
    have hWc : (fun l => (residueCoordinatesInField C l : Ω)) = C.W := rfl
    rw [hWc, hQe] at h1
    rw [hWc] at h2
    rw [← h1, hiso', h2]
    exact hH
  obtain ⟨p, hp, hp'⟩ := isUniformLimitOfPolynomials_translatedPoint (j := j) hS htriv hstd hr0.le hr f (‖(f : Ω)‖ / 2) (by positivity)
  set ζ : Polynomial Ω := Polynomial.C (f : Ω)⁻¹ * p with hζ
  have hζK : CoeffsMem K.toSubalgebra ζ :=
    (coeffsMem_C (K.inv_mem hfK)).mul fun i => mem_of_mem_localRing C (hp i)
  have hζu : ‖ζ.eval u - z‖ ≤ 1 / 2 := by
    have h1 := hp' u hu.1.le
    have h2 : ζ.eval u - z = -((Q f - p.eval u) / f) := by
      rw [hζ, eval_mul, eval_C, hz]; field_simp; ring
    rw [h2, norm_neg, norm_div, div_le_iff₀ hfp]; linarith
  have hζ1 : ‖ζ.eval u‖ = 1 := by
    rw [← hz1]; exact norm_eq_of_norm_sub_lt_norm (by rw [hz1]; linarith)
  have hwt : ∀ i, weightedCoeff ζ r i ≤ 1 := fun i => (hu.2 ζ hζK i).trans hζ1.le
  have hex : ∃ i, 1 ≤ i ∧ weightedCoeff ζ r i = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ‖ζ.coeff 0 - 1‖ ≤ 1 / 2 := by
      have h00 := hp' 0 (by simpa using hr0.le)
      simp only [translatedPoint_zero] at h00
      change ‖(f : Ω) - p.eval 0‖ ≤ _ at h00
      have h3 : ζ.coeff 0 - 1 = -(((f : Ω) - p.eval 0) / f) := by
        rw [hζ, coeff_C_mul, coeff_zero_eq_eval_zero]; field_simp; ring
      rw [h3, norm_neg, norm_div, div_le_iff₀ hfp]; linarith
    have hlt1 : ‖(ζ - 1).eval u‖ < 1 := norm_eval_lt_one_of_weightedCoeff_lt_one hr0 (fun i => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [weightedCoeff, pow_zero, mul_one, coeff_sub, Polynomial.coeff_one_zero]; linarith
      · rw [weightedCoeff, coeff_sub, coeff_one, if_neg (by omega), sub_zero]
        exact lt_of_le_of_ne (hwt i) (hno i hi)) hu.1
    have hz1' : ‖z - 1‖ = 1 := by
      have h4 : z - 1 = (Q f - f) / f := by rw [hz]; field_simp
      rw [h4, norm_div, heq, div_self hfp.ne']
    have h5 : ‖(ζ - 1).eval u‖ = 1 := by
      rw [eval_sub, eval_one, ← hz1']
      exact norm_eq_of_norm_sub_lt_norm (by
        rw [hz1', show ζ.eval u - 1 - (z - 1) = ζ.eval u - z by ring]; linarith)
    linarith
  obtain ⟨i₀, hi0, htop⟩ := exists_isLargestIndexOfWeightOne hwt hex
  set hl : ℕ → Ω := fun l => MvPolynomial.aeval C.W (H.coeff l)
  have hW1 : ∀ l, ‖C.W l‖ ≤ 1 := fun l => norm_le_one_of_mem_localRing C (C.W_mem l)
  have hlK : ∀ l, hl l ∈ K := fun l => by
    have h6 := coe_aeval (residueCoordinatesInField C) (H.coeff l)
    change MvPolynomial.aeval C.W (H.coeff l) ∈ K
    rw [show C.W = fun l => (residueCoordinatesInField C l : Ω) from rfl, ← h6]; exact Subtype.prop _
  have he1 : ‖e‖ = 1 := ha
  set Φ : Polynomial Ω := ∑ l ∈ Finset.range (d + 1),
    Polynomial.C (hl l) * (Polynomial.C e * ζ ^ m) ^ l with hΦ
  have htopΦ : IsLargestIndexOfWeightOne Φ r (d * (m * i₀)) := isLargestIndexOfWeightOne_sum_C_mul_pow hr0 htop hi0 he1 hm hl hd
    (fun l => norm_aeval_le_one htriv hW1 _) hlc
  have hΦK : CoeffsMem K.toSubalgebra Φ := coeffsMem_sum _ fun l _ =>
    (coeffsMem_C (hlK l)).mul (coeffsMem_pow ((coeffsMem_C heK).mul (coeffsMem_pow hζK m)) l)
  have hΦu : 1 ≤ ‖Φ.eval u‖ := by
    have h7 := hu.2 Φ hΦK (d * (m * i₀))
    rw [← htopΦ.2]; exact h7
  have hΦeval : Φ.eval u = (H.map (MvPolynomial.aeval C.W).toRingHom).eval (e * ζ.eval u ^ m) := by
    rw [eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le natDegree_map_le), hΦ, eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_pow]
    rfl
  have hHc : ∀ i, ‖(H.map (MvPolynomial.aeval C.W).toRingHom).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact norm_aeval_le_one htriv hW1 _
  have hdiff : ‖Φ.eval u - (H.map (MvPolynomial.aeval C.W).toRingHom).eval (e * z ^ m)‖ ≤ 1 / 2 := by
    rw [hΦeval]
    have hb1 : ‖e * ζ.eval u ^ m‖ ≤ 1 := by rw [norm_mul, norm_pow, he1, hζ1]; simp
    have hb2 : ‖e * z ^ m‖ ≤ 1 := by rw [norm_mul, norm_pow, he1, hz1]; simp
    refine (norm_eval_sub_eval_le_of_norm_coeff_le_one hHc hb1 hb2).trans ?_
    rw [← mul_sub, norm_mul, he1, one_mul]
    exact (norm_pow_sub_pow_le_norm_sub hζ1.le hz1.le m).trans hζu
  have hfin : ‖Φ.eval u‖ < 1 := by
    have h8 := norm_sub_le_max_norm_sub (Φ.eval u) ((H.map (MvPolynomial.aeval C.W).toRingHom).eval (e * z ^ m)) 0
    rw [sub_zero, sub_zero] at h8
    exact h8.trans_lt (max_lt (hdiff.trans_lt (by norm_num)) hHQ)
  linarith

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

import Foliation.AllRanks.Local.Assembly.GeneratorAsUnitTimesMonomial

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing Desingularization.LogRegularModels Compat.Torification

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem mem_A_of_isLinkedToModel {W : Model k D.K} {AK : Subalgebra k D.K} {w : SeminormPoint k D.K} (hL : IsLinkedToModel D W AK w)
    {x : D.K} (hx : x ∈ AK) : (x : E) ∈ D.A := by
  rw [hL.2.2.2.1]; exact Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

theorem isUnit_of_norm_rho_eq_one (C : RationalChart D) (hC : C.IsChart) (a : D.A) (ha : ‖D.ρ a‖ = 1) :
    IsUnit (⟨(a : E), hC.A_subset_R a⟩ : C.R) := by
  by_contra hn
  have := (hC.not_isUnit_iff_norm_toAmbient_lt_one _).1 hn
  rw [hC.toAmbient_A a (hC.A_subset_R a), ha] at this
  exact lt_irrefl _ this

theorem centreLocalRing_le_chart (C : RationalChart D) (hC : C.IsChart) {W : Model k D.K} {AK : Subalgebra k D.K} {w : SeminormPoint k D.K}
    (hL : IsLinkedToModel D W AK w) {R₀ : Subalgebra k D.K} (hR₀ : R₀ ∈ spec AK) (hc : w.HasCenter R₀) :
    ∀ x ∈ R₀, ((x : D.K) : E) ∈ C.R := by
  obtain ⟨p, hp, rfl⟩ := hR₀
  have hle : Desingularization.LogRegularModels.localizationAt AK p ≤ C.R.comap (IntermediateField.val D.K) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hC.A_subset_R ⟨_, mem_A_of_isLinkedToModel hL hx⟩
    · have hbR : (b : D.K) ∈ Desingularization.LogRegularModels.localizationAt AK p := Algebra.subset_adjoin (Or.inl b.2)
      have hbR' : (b : D.K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt AK p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hb0 : (b : D.K) ≠ 0 := fun h0 => hb (by
        have : b = 0 := Subtype.ext h0
        rw [this]; exact p.zero_mem)
      have hmul : w.v (b : D.K) * w.v (b : D.K)⁻¹ = 1 := by
        rw [← w.mul _ (hc.1 hbR) _ (hc.1 hbR'), mul_inv_cancel₀ hb0, w.one]
      have h1 := (hc.2 _ hbR).1
      have h2 := (hc.2 _ hbR').1
      have hv1 : w.v (b : D.K) = 1 := by nlinarith [w.nonneg (b : D.K), w.nonneg (b : D.K)⁻¹]
      let a : D.A := ⟨((b : D.K) : E), mem_A_of_isLinkedToModel hL b.2⟩
      have hna : ‖D.ρ a‖ = 1 := by rw [hL.2.2.2.2.2 a (b : D.K).2]; exact hv1
      obtain ⟨z, hz⟩ := (isUnit_of_norm_rho_eq_one C hC a hna).exists_right_inv
      have hz' : ((b : D.K) : E) * (z : E) = 1 := congrArg Subtype.val hz
      have hb0' : ((b : D.K) : E) ≠ 0 := fun h => hb0 (Subtype.ext h)
      show (((b : D.K)⁻¹ : D.K) : E) ∈ C.R
      rw [IntermediateField.coe_inv, ← eq_inv_of_mul_eq_one_right hz']
      exact z.2
  exact fun x hx => hle hx

theorem w_eq_sum_lat_of_unitMon (C : RationalChart D) (hC : C.IsChart) (hA : C.MonomialCondition) (a : D.A) (u : C.R) (hu : IsUnit u)
    (b : Fin C.r → ℕ) (h : (a : E) = (u : E) * C.monomial b) : D.residueValue a = ∑ i, (b i : ℝ) * C.valuationXPrime i := by
  have hz : (⟨(a : E), hC.A_subset_R a⟩ : C.R) = u * ∏ i, C.monomialParam i ^ b i := Subtype.ext (by
    rw [h]; simp [RationalChart.monomial])
  have hu1 : ‖C.toAmbient u‖ = 1 := le_antisymm (hC.norm_toAmbient_le_one u) (not_lt.1 fun hl => ((hC.not_isUnit_iff_norm_toAmbient_lt_one u).2 hl) hu)
  have hxp0 : ∀ i, ‖C.toAmbient (C.monomialParam i)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (hA.2.2.2.1 i)
  have hρ : D.ρ a = C.toAmbient (u * ∏ i, C.monomialParam i ^ b i) := by rw [← hz, hC.toAmbient_A]
  show -Real.log ‖D.ρ a‖ = _
  rw [hρ, map_mul, norm_mul, hu1, one_mul, map_prod, norm_prod, Real.log_prod (fun i _ => by
    rw [map_pow, norm_pow]; exact pow_ne_zero _ (hxp0 i))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, norm_pow, Real.log_pow]
  simp only [RationalChart.valuationXPrime, addValReal]; ring

theorem lat_combination_injective (C : RationalChart D) (hA : C.MonomialCondition) (b c : Fin C.r → ℤ)
    (h : ∑ i, (b i : ℝ) * C.valuationXPrime i = ∑ i, (c i : ℝ) * C.valuationXPrime i) : b = c := by
  have hlin : LinearIndependent ℤ C.valuationXPrime := hA.2.2.2.2.2.1
  have h0 : ∑ i, (b i - c i) • C.valuationXPrime i = 0 := by
    simp only [zsmul_eq_mul, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  have := Fintype.linearIndependent_iff.1 hlin (fun i => b i - c i) h0 i
  omega

end Foliation.AllRanks.Local.Assembly

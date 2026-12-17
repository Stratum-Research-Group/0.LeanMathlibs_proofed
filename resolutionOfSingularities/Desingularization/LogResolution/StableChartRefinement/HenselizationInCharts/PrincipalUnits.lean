import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundAdjunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}
  {K L : IntermediateField k Ω}

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y - x‖ < ‖x‖ := by rw [hx]; exact h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)
  rw [sub_add_cancel, max_eq_right h1.le] at this
  rw [this, hx]

def principalUnits (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Subgroup Ωˣ where
  carrier := {y | ‖(y : Ω) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' := fun {y z} hy hz => by
    show ‖(y : Ω) * z - 1‖ < 1
    rw [show (y : Ω) * z - 1 = (y - 1) * z + (z - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hz)
    rw [norm_mul, norm_eq_one_of_norm_sub_lt_one norm_one hz, mul_one]; exact hy
  inv_mem' := fun {y} hy => by
    show ‖((y⁻¹ : Ωˣ) : Ω) - 1‖ < 1
    have h0 : (y : Ω) ≠ 0 := y.ne_zero
    rw [Units.val_inv_eq_inv_val, show (y : Ω)⁻¹ - 1 = (1 - y) / y by field_simp, norm_div, norm_eq_one_of_norm_sub_lt_one norm_one hy, div_one,
      norm_sub_rev]; exact hy

theorem norm_prod_zpow_sub_one_lt_one {ι : Type} [Fintype ι] {y : ι → Ω} (hy : ∀ i, ‖y i - 1‖ < 1) (e : ι → ℤ) : ‖∏ i, y i ^ e i - 1‖ < 1 := by
  have h0 : ∀ i, y i ≠ 0 := fun i h => by have := hy i; rw [h] at this; simp at this
  have : (∏ i, Units.mk0 (y i) (h0 i) ^ e i) ∈ principalUnits Ω := prod_mem fun i _ => zpow_mem (hy i) _
  have h2 : ‖((∏ i, Units.mk0 (y i) (h0 i) ^ e i : Ωˣ) : Ω) - 1‖ < 1 := this
  simpa using h2

theorem norm_le_one_on_adjoin_groundUnionSet {H₀ : Finset L} (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ϑ : L →ₐ[k] Ω) (h0 : ∀ f ∈ H₀, ‖ϑ f‖ ≤ 1)
    (hκ1 : ∀ c : L, (c : Ω) ∈ κ → ‖ϑ c‖ ≤ 1) : ∀ f ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ f‖ ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx.elim (hκ1 x) (h0 x)
  | algebraMap c => exact hκ1 _ ((bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c))
  | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem div_mem_centerSubalgebra_of_norm_eq_one {H₀ : Finset L} (ϑ : L →ₐ[k] Ω) {a b : L} (ha : a ∈ Algebra.adjoin k (groundUnionSet κ H₀))
    (hb : b ∈ Algebra.adjoin k (groundUnionSet κ H₀)) (h1 : ‖ϑ b‖ = 1) :
    ϑ (a / b) ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  rw [← AlgHom.map_adjoin]
  exact ⟨ϑ a, ⟨a, ha, rfl⟩, ϑ b, ⟨b, hb, rfl⟩, NNReal.eq h1, map_div₀ ϑ a b⟩

variable (Qb : L →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) (H₀ : Finset L)
  (hG : (R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Qb f) '' groundUnionSet κ H₀)))
include hG

theorem exists_finset_mem_centerSubalgebra_of_centerRing (hle : K ≤ L) (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κ) (hQ : ∀ f : L, (f : Ω) ∈ C.R → Qb f ∈ R₁.R) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) → (∀ f : L, (f : Ω) ∈ C.R → ‖(f : Ω)‖ = 1 → ‖ϑ f‖ = 1) →
      ∀ f : L, (f : Ω) ∈ C.R → ϑ f ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  classical
  obtain ⟨B, hB, hCB⟩ := hC
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin_union
  have hBR : ∀ g ∈ B, g ∈ C.R := fun g hg => by rw [← SetLike.mem_coe, hCB]; exact le_centerSubalgebra B hg
  have hSubsetB : ∀ s ∈ S, s ∈ B := fun s hs => hS ▸ Algebra.subset_adjoin (Or.inr hs)
  choose a ha b hb h1 e using fun s : S => exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG (hQ ⟨s, hle (hB.le_toSubalgebra (hSubsetB s s.2))⟩ (hBR _ (hSubsetB s s.2)))
  refine ⟨Finset.univ.image b, fun ϑ hK hu f hf => ?_⟩
  let T : Subalgebra k Ω := ((centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))).comap ϑ).map L.val
  have hBT : B ≤ T := by
    rw [hS]; refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact ⟨⟨x, hle (hB.le_toSubalgebra (hB.ground_subset x hx))⟩, le_centerSubalgebra _ (Algebra.subset_adjoin ⟨_, Or.inl hx, rfl⟩), rfl⟩
    · refine ⟨a ⟨x, hx⟩ / b ⟨x, hx⟩, ?_, congrArg Subtype.val (e ⟨x, hx⟩).symm⟩
      exact div_mem_centerSubalgebra_of_norm_eq_one ϑ (ha _) (hb _) ((hK _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans (h1 _))
  have hf' : (f : Ω) ∈ centerLocalization (normValuation Ω) B := hCB ▸ hf
  obtain ⟨g, hg, h, hh, hh1, hgh⟩ := hf'
  obtain ⟨g', hg', rfl⟩ := hBT hg
  obtain ⟨h', hh', rfl⟩ := hBT hh
  have : f = g' / h' := Subtype.ext hgh
  rw [this, map_div₀, div_eq_mul_inv]
  exact mul_mem hg' (inv_mem_centerSubalgebra hh' (NNReal.eq (hu h' (hBR _ hh) (congrArg NNReal.toReal hh1))))

theorem exists_finset_monomial_mem_centerSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {ι : Type} [Fintype ι] (e : ι → L) (he : ∀ i, R₁.IsMonomial (Qb (e i))) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) → ∀ β : ι → ℤ, ‖∏ i, ϑ (e i) ^ β i‖ = 1 →
      ∏ i, ϑ (e i) ^ β i ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  classical
  choose U hU hU1 γ hγ using he
  choose xt hxt using fun j => (R₁.mem_of_mem_centerRing (R₁.x_mem j).1 : ∃ f, Qb f = R₁.x j)
  choose Ut hUt using fun i => (R₁.mem_of_mem_centerRing (hU i) : ∃ f, Qb f = U i)
  choose a ha b hb h1 eU using fun i => exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG (f := Ut i) (by rw [show Qb (Ut i) = U i from hUt i]; exact hU i)
  refine ⟨Finset.univ.image b ∪ Finset.univ.image Ut ∪ Finset.univ.image xt, fun ϑ hK β hβ => ?_⟩
  have hx : ∀ j, normValuation Ω (ϑ (xt j)) = normValuation Ω (R₁.x j) := fun j => by
    have := hK (xt j) (by simp)
    rw [show Qb (xt j) = R₁.x j from hxt j] at this; exact NNReal.eq this
  have hu1 : ∀ i, normValuation Ω (ϑ (Ut i)) = 1 := fun i => by
    have := hK (Ut i) (by simp)
    rw [show Qb (Ut i) = U i from hUt i] at this; exact (show normValuation Ω (ϑ (Ut i)) = normValuation Ω (U i) from NNReal.eq this).trans (hU1 i)
  have hum : ∀ i, ϑ (Ut i) ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := fun i => by
    rw [eU i]; exact div_mem_centerSubalgebra_of_norm_eq_one ϑ (ha i) (hb i) ((hK _ (by simp)).trans (h1 i))
  have hx0 : ∀ j, ϑ (xt j) ≠ 0 := fun j h => R₁.monomialCoords_ne_zero j ((map_eq_zero _).1 (by rw [← hx, h, map_zero]))
  have hei : ∀ i, ϑ (e i) = ϑ (Ut i) * laurentMonomial (fun j => ϑ (xt j)) (γ i) := fun i => by
    have : e i = Ut i * ∏ j, xt j ^ γ i j := Qb.toRingHom.injective (by
      show Qb (e i) = Qb _
      rw [hγ i, map_mul, map_prod, show Qb (Ut i) = U i from hUt i]
      simp only [map_zpow₀, show ∀ j, Qb (xt j) = R₁.x j from hxt])
    rw [this, map_mul, map_prod]; simp only [map_zpow₀]; rfl
  have hp : ∏ i, ϑ (e i) ^ β i = (∏ i, ϑ (Ut i) ^ β i) * laurentMonomial (fun j => ϑ (xt j)) (∑ i, β i • γ i) := by
    have hs : laurentMonomial (fun j => ϑ (xt j)) (∑ i, β i • γ i) = ∏ i, laurentMonomial (fun j => ϑ (xt j)) (β i • γ i) := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp [laurentMonomial_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, laurentMonomial_add hx0, ih]
    rw [hs, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hei, mul_zpow, laurentMonomial_zsmul]
  have hz : ∑ i, β i • γ i = 0 := by
    refine R₁.valIndep.2 _ ?_
    have h2 : normValuation Ω (∏ i, ϑ (e i) ^ β i) = 1 := NNReal.eq hβ
    rw [hp, map_mul, map_prod, laurentMonomial, map_prod] at h2
    simpa only [map_zpow₀, hu1, one_zpow, Finset.prod_const_one, one_mul, hx] using h2
  rw [hp, hz, laurentMonomial_zero, mul_one]
  refine prod_mem fun i _ => ?_
  rcases Int.eq_nat_or_neg (β i) with ⟨m, h | h⟩
  · rw [h, zpow_natCast]; exact pow_mem (hum i) m
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (inv_mem_centerSubalgebra (hum i) (hu1 i)) m

theorem exists_finset_residueIntegral (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {M : ℕ} (z : Fin M → Ω) (hz : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K z)
    (hL : L = K ⊔ adjoin k (Set.range z)) (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κ) (hQ : ∀ f : L, (f : Ω) ∈ C.R → Qb f ∈ R₁.R)
    (hx : ∀ i (f : L), (f : Ω) = C.x i → R₁.IsMonomial (Qb f)) (hzm : ∀ i (f : L), (f : Ω) = z i → R₁.IsMonomial (Qb f)) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) → (∀ f : L, (f : Ω) ∈ C.R → ‖ϑ f - f‖ < 1) →
      (∀ i (f : L), (f : Ω) = C.x i → ‖ϑ f / f - 1‖ < 1) → (∀ i (f : L), (f : Ω) = z i → ϑ f = f) →
      (∀ f, ϑ f ∈ closure (L : Set Ω)) →
      Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIntegral (normValuation Ω) ϑ.fieldRange (centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))) := by
  classical
  have hle : K ≤ L := hL ▸ le_sup_left
  have hzL : ∀ i, z i ∈ L := fun i => hL ▸ (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  let e : Fin C.r ⊕ Fin M → L := Sum.elim (fun i => ⟨C.x i, hle (C.mem_of_mem_centerRing (C.x_mem i).1)⟩) fun i => ⟨z i, hzL i⟩
  obtain ⟨H1, h1⟩ := exists_finset_mem_centerSubalgebra_of_centerRing Qb R₁ H₀ hG hle C hC hQ
  obtain ⟨H2, h2⟩ := exists_finset_monomial_mem_centerSubalgebra Qb R₁ H₀ hG hk e (by rintro (i | i); exacts [hx i _ rfl, hzm i _ rfl])
  refine ⟨H₀ ∪ H1 ∪ H2, fun ϑ hK hn hu hv hcl => ?_⟩
  set R := centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))
  have hκC : ∀ c ∈ κ, c ∈ C.R := by
    obtain ⟨B, hB, hCB⟩ := hC
    exact fun c hc => by rw [← SetLike.mem_coe, hCB]; exact le_centerSubalgebra B (hB.ground_subset c hc)
  have hR : ∀ f ∈ R, normValuation Ω f ≤ 1 := centerSubalgebra_le_one (by
    rw [← AlgHom.map_adjoin]; rintro _ ⟨f, hf, rfl⟩
    refine (norm_le_one_on_adjoin_groundUnionSet hk ϑ (fun f hf => ?_) (fun c hc => ?_) f hf : ‖ϑ f‖₊ ≤ 1)
    · rw [hK f (by simp [hf])]; exact (R₁.valuation_le_one (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG (Algebra.subset_adjoin (Or.inr hf))) : ‖Qb f‖₊ ≤ 1)
    · rw [← sub_add_cancel (ϑ c) c]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn c (hκC _ hc)).le (C.valuation_le_one (hκC _ hc) : ‖(c : Ω)‖₊ ≤ 1)))
  have hi : ∀ f ∈ R, normValuation Ω f = 1 → f⁻¹ ∈ R := fun f hf h => inv_mem_centerSubalgebra hf h
  have hCR := h1 ϑ (fun f hf => hK f (by simp [hf])) fun f hf h => norm_eq_one_of_norm_sub_lt_one h (hn f hf)
  have hKi : ∀ f ∈ K, normValuation Ω f ≤ 1 → Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsResidueIntegral (normValuation Ω) R f := fun f hf h => ⟨h,
    CenterLocalizationPSpan.isResidueIntegralOfTower Ω (normValuation Ω) K K R.toSubring C.R.toSubring hR (fun f hf => C.valuation_le_one hf)
      (fun a ha ε hε => ⟨a, ha, by simpa using hε⟩) C.res_int (fun τ hτ => Or.inl ⟨ϑ ⟨τ, hle (C.mem_of_mem_centerRing hτ)⟩, hCR _ hτ, by
        have := hn ⟨τ, hle (C.mem_of_mem_centerRing hτ)⟩ hτ
        rw [norm_sub_rev] at this; exact this⟩) f hf h⟩
  have hLi : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIntegral (normValuation Ω) L R := residueIntegral_sup_adjoin_of_isGaussTuple hz hL hR hi fun h hh β h1 => by
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨n, hn0, α, hα⟩ := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C h hh h0
    have hm0 : laurentMonomial C.x α ≠ 0 := laurentMonomial_ne_zero C.monomialCoords_ne_zero α
    refine IsResidueIntegral.of_pow hR hi hn0 ?_
    have e1 : (h * laurentMonomial z β) ^ n = (h ^ n / laurentMonomial C.x α) * (laurentMonomial C.x α * laurentMonomial z ((n : ℤ) • β)) := by
      rw [laurentMonomial_zsmul, zpow_natCast, mul_pow]; field_simp
    have hw1 : normValuation Ω (h ^ n / laurentMonomial C.x α) = 1 := by
      rw [map_div₀, map_pow, hα, div_self ((Valuation.ne_zero_iff _).2 hm0)]
    have hw2 : ‖laurentMonomial C.x α * laurentMonomial z ((n : ℤ) • β)‖ = 1 := by
      have := congrArg (normValuation Ω) e1
      rw [map_pow, h1, one_pow, map_mul, hw1, one_mul] at this
      exact congrArg NNReal.toReal this.symm
    rw [e1]
    refine IsResidueIntegral.mul hR hi (hKi _ (div_mem (pow_mem hh n) (prod_mem fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _)) hw1.le) ?_
    set m := laurentMonomial C.x α * laurentMonomial z ((n : ℤ) • β)
    have e2 : ∏ i, ϑ (e i) ^ Sum.elim α ((n : ℤ) • β) i = m * ∏ i, (ϑ (e (.inl i)) / C.x i) ^ α i := by
      rw [Fintype.prod_sum_type, mul_right_comm]
      congr 1
      · rw [laurentMonomial, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          rw [← mul_zpow, mul_div_cancel₀ _ (C.monomialCoords_ne_zero i)]; rfl
      · exact Finset.prod_congr rfl fun i _ => by rw [hv i (e (.inr i)) rfl]; rfl
    have hnear := norm_prod_zpow_sub_one_lt_one (fun i => hu i (e (.inl i)) rfl) α
    have hd : ‖∏ i, ϑ (e i) ^ Sum.elim α ((n : ℤ) • β) i - m‖ < 1 := by
      rw [e2, ← mul_sub_one, norm_mul, hw2, one_mul]; exact hnear
    have := IsResidueIntegral.add hR hi (IsResidueIntegral.of_mem hR (h2 ϑ (fun f hf => hK f (by simp [hf])) _ (norm_eq_one_of_norm_sub_lt_one hw2 hd)))
      (IsResidueIntegral.of_lt_one (R := R) (f := m - ∏ i, ϑ (e i) ^ Sum.elim α ((n : ℤ) • β) i) (by rw [norm_sub_rev] at hd; exact hd))
    rwa [add_sub_cancel] at this
  refine CenterLocalizationPSpan.isResidueIntegralOfTower Ω (normValuation Ω) ϑ.fieldRange L R.toSubring R.toSubring hR hR ?_ hLi fun τ hτ => Or.inl ⟨τ, hτ, by simp⟩
  rintro _ ⟨f, rfl⟩ ε hε
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 (hcl f) ε hε
  exact ⟨b, hb, by rw [dist_eq_norm] at hd; exact hd⟩

end Desingularization.LogResolution.PushedBall.GroundAdjunction

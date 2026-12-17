import Desingularization.SemistableReduction.SameTranscendenceDegree.CenterAdjoinCoordinates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem laurentMonomial_mem (F : IntermediateField k Ω) {ι : Type} [Fintype ι] {x : ι → Ω} (hx : ∀ i, x i ∈ F)
    (a : ι → ℤ) : laurentMonomial x a ∈ F :=
  prod_mem fun i _ => zpow_mem (hx i) _

theorem exists_monomialChart_isMonomial_eval_sub {p : ℕ} (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hS : Charts.ChartHasMonicStandardPresentation k Ω w) (hE : ExpansionInCoordinates k Ω w)
    (hP : ExistsReducedPolynomial k Ω w p) (hRec : ExistsGoodChartSmallOfValuationEqOne k Ω w p) (hN : ExchangedFieldIsState k Ω w) (hU : ChartUpDownValueOutsideGroup k Ω w)
    {l K : IntermediateField k Ω} (S : MonomialChart w l) {U u c : Ω} (φ : Polynomial Ω) {j0 e : ℕ}
    {ν : Fin S.r → ℤ} {x' : Fin S.r → Ω} {ζ : Ω} {bq d : ℕ} {v0 v1 g : Ω} {a1 : Fin S.r → ℤ}
    (hl : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l)) (hUt : Transcendental l U) (hRS : SameRatRankResTrdeg w l (l ⊔ k⟮U⟯))
    (hc : c ∈ l) (hu : u = U - c) (hK : K = l ⊔ k⟮U⟯) (hr : 0 < S.r) (hpe : p ∣ e) (he : 0 < e)
    (hζ : ζ = u ^ e / laurentMonomial S.x ν) (hζ1 : w ζ = 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (a : Fin S.r → ℤ) (n : ℤ), x' i = laurentMonomial S.x a * u ^ n)
    (hvi : Desingularization.MultiplicativelyIndependentValues w x')
    (hxi : ∀ i, ∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ S.x i = laurentMonomial x' α * ζ ^ β)
    (hux : ∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ u = laurentMonomial x' α * ζ ^ β)
    (hφdom : ∀ j, φ.coeff j ≠ 0 → ∃ v ∈ S.R, ∃ (α : Fin S.r → ℤ) (β : ℤ), w v = 1 ∧
      φ.coeff j * u ^ j / (φ.coeff j0 * u ^ j0) = v * (laurentMonomial x' α * ζ ^ β) ∧
      ((∀ i, 0 < α i) ∨ (α = 0 ∧ (j : ℤ) - j0 = e * β)))
    (hv1 : v1 ∈ S.R) (hv11 : w v1 = 1) (hφj0 : φ.coeff j0 = v1 * laurentMonomial S.x a1) (hφ0 : φ.coeff j0 ≠ 0)
    (hu0 : u ≠ 0) (hφu : φ.eval u ≠ 0) (hyK : φ.eval u ∈ K)
    (hcnt : rootCount φ (fun τ => w (u - τ) < w u) ≤ d) (hBelow : ExistsGoodChartSmallForSameTrdeg k Ω w l (fun _ d' => p * d' ≤ d))
    (hv0 : v0 ∈ S.R) (hg : g ∈ K) (hgζ : g * ζ ^ bq = ζ ^ bq - v0) (hg1 : w (ζ ^ bq - v0) < 1)
    (A : Subalgebra k Ω) (hA : S.HasMonomialDenominatorsOver A) (Ψ : Finset Ω) (hΨ : ∀ a ∈ Ψ, a ∈ l ∧ S.IsMonomial a) :
    ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {u}) ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧
      C.IsMonomial (φ.eval u) ∧ C.IsMonomial u ∧ C.IsMultipleOfFullMonomial g := by
  classical
  obtain ⟨-, θ, G, hG⟩ := hS l S
  have hθR := mem_localRing_of_isStandardEtale S hG
  obtain ⟨θ1, hθ1, hθθ1, hθ1d, hexp⟩ := hE l S θ G hG
  have hx0 : ∀ i, x' i ≠ 0 := hvi.1
  have hD1 := valuation_le_one_of_mem_adjoinUnitAndCoords (k := k) hw hζ1 (fun i => (hx' i).1)
  have hxD : ∀ i, ∃ z ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω), S.x i = (∏ i, x' i) * z := by
    intro i
    obtain ⟨α, β, hα, hxi⟩ := hxi i
    obtain ⟨z, hz, hz'⟩ := exists_laurentMonomial_mul_zpow_eq_prod_mul (k := k) (ζ := ζ) hx0 α hα β
    exact ⟨z, hz, hxi.trans hz'⟩
  obtain ⟨⟨r0, hr0, hθr⟩, hexpf⟩ := hexp (∏ i, x' i) (adjoinUnitAndCoords ζ x') hD1 (prod_mem_adjoinUnitAndCoords ζ x') hxD
  have hθ1' : w θ1 ≤ 1 := by
    have : θ1 = θ - (θ - θ1) := by ring
    rw [this]; exact Valuation.map_sub_le _ (S.valuation_le_one hθR) hθθ1.le
  have hRp1 := valuation_le_one_of_mem_center_sup_adjoin S hw hζ1 (fun i => (hx' i).1) (S.valuation_le_one hθR) hθ1'
  have hS0 := center_sup_adjoinUnitAndCoords_le_center_sup S ζ θ θ1 x'
  obtain ⟨ψ', L, N, hψ'0, hψ'c, hcnt', hN', s, hs, hψs⟩ :=
    hP S.R (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ1 (Set.range (coordsWithX S 0)))))
      (localizationAtCenterSubalgebra w (adjoinUnitAndCoords ζ x' ⊔ Algebra.adjoin k (insert θ (insert θ1 (Set.range S.coordinates))))) S.r e j0 x' u ζ φ
      hr hpe he hζ1 (fun i => ⟨hx0 i, (hx' i).1⟩) hu0 hφu hφ0 hRp1 hS0 hφdom hexpf
  set l' : IntermediateField k Ω := IntermediateField.adjoin k (insert θ1 (Set.range (coordsWithX S x'))) with hl'
  have hCf' : CoeffsMem l' ψ' := fun n => (sup_le (center_adjoin_coordsWithX_zero_le_adjoin S θ1 x') (adjoin_coords_le_adjoin_coordsWithX S θ1 x')) (hψ'c n)
  have hx'l' : ∀ i, x' i ∈ l' := fun i => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)
  have hyl' : ∀ j, S.y j ∈ l' := fun j => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inl j), rfl⟩)
  have hWl' : ∀ j, S.W j ∈ l' := fun j => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr j), rfl⟩)
  have hθ1l' : θ1 ∈ l' := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  set Lf : IntermediateField k Ω := IntermediateField.adjoin k (insert U (insert θ1 (l : Set Ω))) with hLf
  have hlL : l ≤ Lf := fun f hf => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))
  have hUL : U ∈ Lf := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hθ1L : θ1 ∈ Lf := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have huL : u ∈ Lf := hu ▸ sub_mem hUL (hlL hc)
  have hxL : ∀ i, S.x i ∈ Lf := fun i => hlL (S.mem_field_of_mem_localRing (S.x_mem i).1)
  have hx'L : ∀ i, x' i ∈ Lf := by
    intro i
    obtain ⟨a, n, h⟩ := (hx' i).2
    rw [h]; exact mul_mem (laurentMonomial_mem Lf hxL a) (zpow_mem huL n)
  have hζL : ζ ∈ Lf := by rw [hζ]; exact div_mem (pow_mem huL e) (laurentMonomial_mem Lf hxL ν)
  have hl'L : l' ≤ Lf := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hθ1L
    · rcases i with i | i | i
      · exact hx'L i
      · exact hlL (S.mem_field_of_mem_localRing (S.y_mem i).1)
      · exact hlL (S.mem_field_of_mem_localRing (S.W_mem i))
  have hsup1 : l ⊔ k⟮U⟯ ≤ Lf := sup_le hlL (adjoin_simple_le_iff.2 hUL)
  have hsup2 : l' ⊔ k⟮ζ⟯ ≤ Lf := sup_le hl'L (adjoin_simple_le_iff.2 hζL)
  have hint1 : ∀ a ∈ Lf, IsIntegral (l ⊔ k⟮U⟯ : IntermediateField k Ω) a := by
    refine isIntegral_of_mem_adjoin_of_isIntegral _ _ ?_
    rintro z (rfl | rfl | hz)
    · exact PotentialDecrease.isIntegral_of_mem (PotentialDecrease.mem_sup_adjoin_self l z)
    · refine isIntegral_of_root_specializeCoeffs_of_monic _ G (coordsWithX S 0) hG.1 (Algebra.adjoin_le ?_) hθ1
      rintro z ⟨i, rfl⟩
      rcases i with i | i | i
      · exact zero_mem (l ⊔ k⟮U⟯ : IntermediateField k Ω)
      · exact (le_sup_left : l ≤ l ⊔ k⟮U⟯) (S.mem_field_of_mem_localRing (S.y_mem i).1)
      · exact (le_sup_left : l ≤ l ⊔ k⟮U⟯) (S.mem_field_of_mem_localRing (S.W_mem i))
    · exact PotentialDecrease.isIntegral_of_mem ((le_sup_left : l ≤ l ⊔ k⟮U⟯) hz)
  have hl'F : l' ≤ l' ⊔ k⟮ζ⟯ := le_sup_left
  have hζF : ζ ∈ (l' ⊔ k⟮ζ⟯ : IntermediateField k Ω) := PotentialDecrease.mem_sup_adjoin_self l' ζ
  have hmonF : ∀ (α : Fin S.r → ℤ) (β : ℤ), laurentMonomial x' α * ζ ^ β ∈ (l' ⊔ k⟮ζ⟯ : IntermediateField k Ω) :=
    fun α β => mul_mem (laurentMonomial_mem _ (fun i => hl'F (hx'l' i)) α) (zpow_mem hζF β)
  have htF : ∀ i, S.coordinates i ∈ (l' ⊔ k⟮ζ⟯ : IntermediateField k Ω) := by
    rintro (i | i | i)
    · obtain ⟨α, β, -, h⟩ := hxi i
      show S.x i ∈ _
      rw [h]; exact hmonF α β
    · exact hl'F (hyl' i)
    · exact hl'F (hWl' i)
  have hintT : ∀ a ∈ IntermediateField.adjoin k (insert θ (Set.range S.coordinates)),
      IsIntegral (l' ⊔ k⟮ζ⟯ : IntermediateField k Ω) a := by
    refine isIntegral_of_mem_adjoin_of_isIntegral _ _ ?_
    rintro z (rfl | ⟨i, rfl⟩)
    · refine isIntegral_of_root_specializeCoeffs_of_monic _ G S.coordinates hG.1 (Algebra.adjoin_le ?_) hG.2.2.1
      rintro z ⟨i, rfl⟩; exact htF i
    · exact PotentialDecrease.isIntegral_of_mem (htF i)
  have hint2 : ∀ a ∈ Lf, IsIntegral (l' ⊔ k⟮ζ⟯ : IntermediateField k Ω) a := by
    refine isIntegral_of_mem_adjoin_of_isIntegral _ _ ?_
    rintro z (rfl | rfl | hz)
    · obtain ⟨α, β, -, h⟩ := hux
      have hz : z = u + c := by rw [hu]; ring
      rw [hz]
      refine IsIntegral.add ?_ (hintT c (mem_adjoin_coordinates_of_isStandardEtale S hG hc))
      rw [h]; exact PotentialDecrease.isIntegral_of_mem (hmonF α β)
    · exact PotentialDecrease.isIntegral_of_mem (hl'F hθ1l')
    · exact hintT z (mem_adjoin_coordinates_of_isStandardEtale S hG hz)
  obtain ⟨htr', hvff', hζt, hRS'⟩ := hN l l' Lf U ζ S (coordsWithX S x') x' S.W hl hUt hRS (essFiniteType_adjoin_coordsWithX S θ1 x')
    (fun i => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    (isIntegral_adjoin_root_coordsWithX S hG.1 hθ1 x') hsup1 hsup2 (fun a ha => ⟨hint1 a ha, hint2 a ha⟩) hx'l' hvi hWl'
    S.resIndep
  have hOut := hRec l l' ζ ψ' d htr' hvff' hζt hRS' hζ1 hψ'0 hCf' (hcnt'.trans hcnt) hBelow
  set Rp := localizationAtCenterSubalgebra w (adjoinUnitAndCoords ζ x' ⊔ Algebra.adjoin k (insert θ (insert θ1 (Set.range S.coordinates)))) with hRpdef
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
  have hμ1 : w (∏ i, x' i) < 1 := by
    rw [map_prod]; exact prod_lt_one_of_forall_lt_one hr _ (fun i => (hx' i).1)
  obtain ⟨f0, hf0, P0, hP0, r1, hr1, hv0e⟩ := hexpf v0 hv0 1
  have hf0l' : f0 ∈ l' := center_adjoin_coordsWithX_zero_le_adjoin S θ1 x' hf0
  have hf01 : w f0 ≤ 1 := hRp1 f0 (hS0 ((le_sup_left : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ1 (Set.range (coordsWithX S 0)))) ≤ _) hf0))
  have hP0R : P0 ∈ Rp := hS0 hP0
  have hPr1 : w (P0 + r1) ≤ 1 := Valuation.map_add_le _ (hRp1 _ hP0R) (hRp1 _ hr1)
  set h : Polynomial Ω := X ^ bq - C f0 with hhdef
  have hheval : h.eval ζ = ζ ^ bq - f0 := by simp [hhdef]
  have hsmall : IsSmallIntegralAt w l' ζ h := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hhdef, coeff_sub, coeff_X_pow, coeff_C]
      refine ⟨sub_mem ?_ ?_, Valuation.map_sub_le _ ?_ ?_⟩
      · split_ifs; exacts [one_mem _, zero_mem _]
      · split_ifs; exacts [hf0l', zero_mem _]
      · split_ifs; exacts [by rw [map_one], by rw [map_zero]; exact zero_le]
      · split_ifs; exacts [hf01, by rw [map_zero]; exact zero_le]
    · have : h.eval ζ = (ζ ^ bq - v0) + (∏ i, x' i) * (P0 + r1) := by rw [hheval, hv0e]; ring
      rw [this]
      refine Valuation.map_add_lt _ hg1 ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hμ1 hPr1
  have hζiR : ζ⁻¹ ∈ Rp := le_localizationAtCenterSubalgebra _ ((le_sup_left : adjoinUnitAndCoords ζ x' ≤ _) (inv_unit_mem_adjoinUnitAndCoords ζ x'))
  have hgdec : ∃ s ∈ Rp, ∃ s' ∈ Rp, g = s * h.eval ζ + (∏ i, x' i) * s' := by
    refine ⟨ζ⁻¹ ^ bq, pow_mem hζiR _, -(ζ⁻¹ ^ bq * (P0 + r1)),
      neg_mem (mul_mem (pow_mem hζiR _) (add_mem hP0R hr1)), ?_⟩
    have hg' : g = (ζ ^ bq)⁻¹ * (ζ ^ bq - v0) := by
      rw [← hgζ]; field_simp
    rw [hg', inv_pow, hheval, hv0e]; ring
  have hmon0 : laurentMonomial S.x a1 ≠ 0 := laurentMonomial_ne_zero S.valIndep.1 a1
  have hv10 : v1 ≠ 0 := by intro h0; rw [h0, map_zero] at hv11; exact zero_ne_one hv11
  have hy : φ.eval u = v1 * (laurentMonomial S.x a1 * u ^ (j0 : ℤ) * ζ ^ (-(L : ℤ))) *
      (ψ'.eval ζ + (∏ i, x' i) ^ N * s) := by
    rw [← hψs, hφj0, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp
  have hζmon : ∃ (a : Fin S.r → ℤ) (n : ℤ), ζ = laurentMonomial S.x a * u ^ n :=
    ⟨-ν, e, by rw [hζ, laurentMonomial_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  have hK' : K = l ⊔ k⟮u⟯ := by rw [hK, hu, PotentialDecrease.sup_adjoin_sub_eq hc]
  have hut : Transcendental l u := hu ▸ PotentialDecrease.transcendental_sub hUt hc
  exact hU l l' K S θ θ1 u ζ (φ.eval u) g G x' ψ' h N Rp a1 j0 (-(L : ℤ)) hK' hut hr hG hl' hRpdef
    hθ1 hθθ1 hθ1d ⟨r0, hr0, hθr⟩ hζ1 hx' hζmon hxi hux hyK ⟨v1, hv1, s, hs, hv11, hy⟩ hN' hsmall hg
    hgdec hOut A hA Ψ hΨ

end Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction

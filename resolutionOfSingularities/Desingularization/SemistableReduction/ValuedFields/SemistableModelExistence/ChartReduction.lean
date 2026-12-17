import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ValuationRoot
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem monomial_mem_field (F : IntermediateField k Ω) {ι : Type} [Fintype ι] {x : ι → Ω} (hx : ∀ i, x i ∈ F)
    (a : ι → ℤ) : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a ∈ F :=
  prod_mem fun i _ => zpow_mem (hx i) _

theorem constMonomial_mem_field (F : IntermediateField k Ω) {ι : Type} [Fintype ι] {x : ι → Ω} (hx : ∀ i, x i ∈ F)
    (γ : k) (a : ι → ℤ) {ζ : Ω} (hζ : ζ ∈ F) (β : ℤ) : algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a * ζ ^ β ∈ F :=
  mul_mem (mul_mem (IntermediateField.algebraMap_mem F γ) (monomial_mem_field F hx a)) (zpow_mem hζ β)

theorem exists_chart_reduction {p : ℕ} (hS : ValuationCharts.IsStandardChart k Ω w) (hE : Expansion k Ω w)
    (hP : ExpansionComparison k Ω w p) (hRec : ExpansionRecursion k Ω w p) (hN : RefinedStandardForm k Ω w) (hU : ExpansionDescentCondition k Ω w)
    {l K : IntermediateField k Ω} (S : MonomialChart w l) {U u c : Ω} (Φ : Finset (Polynomial Ω)) {e : ℕ}
    {ν : Fin S.r → ℤ} {γz π' ϖ : k} {x0' : Ω} {x' : Fin S.r → Ω} {ζ : Ω} {bq d : ℕ} {v0 g : Ω}
    (hl : IsValuedFunctionFieldOverGround k (restrict w l)) (hUt : Transcendental l U) (hRS : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮U⟯))
    (hc : c ∈ l) (hu : u = U - c) (hK : K = l ⊔ k⟮U⟯) (hr : 0 < S.r) (hpe : p ∣ e) (he : 0 < e)
    (hγz : γz ≠ 0) (hζ : ζ = u ^ e / (algebraMap k Ω γz * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν)) (hζ1 : w ζ = 1)
    (hπ0 : π' ≠ 0) (hπ1 : w (algebraMap k Ω π') < 1) (hprod : x0' * ∏ i, x' i = algebraMap k Ω π')
    (hx01 : w x0' < 1) (hϖ0 : ϖ ≠ 0) (hϖ1 : w (algebraMap k Ω ϖ) < 1)
    (hx' : ∀ i, w (x' i) < 1 ∧ ∃ (γ : k) (a : Fin S.r → ℤ) (n : ℤ), γ ≠ 0 ∧
      x' i = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n)
    (hvi : IsValueIndependent k w x')
    (hz : ∀ z ∈ insert S.x0 (insert u (Set.range S.x)), ∃ (γ : k) (α : Fin S.r → ℤ) (β : ℤ), γ ≠ 0 ∧
      z = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
      ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g)
    (hφdom : ∀ φ ∈ Φ, ∃ j0, φ.coeff j0 ≠ 0 ∧ ∃ v1 ∈ S.R, w v1 = 1 ∧ ∃ (γ1 : k) (a1 : Fin S.r → ℤ), γ1 ≠ 0 ∧
      φ.coeff j0 = v1 * (algebraMap k Ω γ1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a1) ∧
      ∀ j, φ.coeff j ≠ 0 → ∃ v ∈ S.R, ∃ (γ : k) (α : Fin S.r → ℤ) (β : ℤ), γ ≠ 0 ∧ w v = 1 ∧
        φ.coeff j * u ^ j / (φ.coeff j0 * u ^ j0) = v * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β) ∧
        ((∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) ∨
          (α = 0 ∧ w (algebraMap k Ω γ) = 1 ∧ (j : ℤ) - j0 = e * β)))
    (hu0 : u ≠ 0) (hφu : ∀ φ ∈ Φ, φ.eval u ≠ 0) (hyK : ∀ φ ∈ Φ, φ.eval u ∈ K)
    (hcnt : ∑ φ ∈ Φ, count φ (fun τ => w (u - τ) < w u) ≤ d)
    (hBelow : LiesBelow k Ω w l (fun _ d' => p * d' ≤ d))
    (hv0 : v0 ∈ S.R) (hbq : ∃ i : ℕ, bq = p ^ i) (hg : g ∈ K) (hgζ : g * ζ ^ bq = ζ ^ bq - v0)
    (hg1 : w (ζ ^ bq - v0) < 1)
    (A : Subalgebra (valuationRing k w) Ω) (hA : S.HasDenominatorsOver A) (Ψ : Finset Ω) (hΨ : ∀ a ∈ Ψ, a ∈ l ∧ S.monomial a) :
    ∃ C : MonomialChart w K, C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {u}) ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧
      (∀ φ ∈ Φ, C.monomial (φ.eval u)) ∧ C.monomial u ∧ C.IsContainedInFull g := by
  classical
  obtain ⟨-, θ, G, hG⟩ := hS l S
  have hB0 : ∀ i, G.coeff i ∈ Algebra.adjoin (valuationRing k w) (Set.range (translatedCoordinate S)) := by
    intro i
    refine (Algebra.adjoin_le ?_ : S.base ≤ Algebra.adjoin (valuationRing k w) (Set.range (translatedCoordinate S))) (hG.2.1 i)
    rintro z (rfl | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin ⟨none, rfl⟩
    · exact Algebra.subset_adjoin ⟨some j, rfl⟩
  obtain ⟨Gt, hGt, hGspec⟩ := exists_monic_lift (translatedCoordinate S) G hG.1 hB0
  have hθR := generator_mem S hG
  obtain ⟨θ1, hθ1, hθθ1, hθ1d, hexp⟩ := hE l S θ G hG Gt hGt hGspec
  have hx0 : ∀ i, x' i ≠ 0 := hvi.1
  have hTz1 := torsion_le_one (k := k) (w := w) hζ1 hx01.le (fun i => (hx' i).1)
  have hzD : ∀ z ∈ insert S.x0 (insert u (Set.range S.x)),
      ∃ g ∈ ZeroTypeCondition (k := k) w x0' x' ζ, z = algebraMap k Ω ϖ * g := by
    intro z hz'
    obtain ⟨γ, α, β, -, hzeq, hgT⟩ := hz z hz'
    exact pPrimaryPart_factor hzeq hgT
  obtain ⟨⟨r0, hr0, hθr⟩, hexpf⟩ := hexp ϖ (ZeroTypeCondition (k := k) w x0' x' ζ) hTz1
    (hzD S.x0 (Set.mem_insert _ _))
    (fun i => hzD (S.x i) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have hθ1' : w θ1 ≤ 1 := by
    have : θ1 = θ - (θ - θ1) := by ring
    rw [this]; exact Valuation.map_sub_le _ (S.le_one hθR) hθθ1.le
  set Rp := center w (ZeroTypeCondition (k := k) w x0' x' ζ ⊔ Algebra.adjoin (valuationRing k w) (insert θ (insert θ1 (Set.range (translatedCoordinate S)))))
    with hRpdef
  set S0 := center w (Algebra.adjoin (valuationRing k w) (insert θ1 (Set.range (translatedParameter S 0 0)))) with hS0def
  have hRp1 : ∀ f ∈ Rp, w f ≤ 1 := localRing_le_one S hζ1 hx01.le (fun i => (hx' i).1) (S.le_one hθR) hθ1'
  have hS0 : S0 ⊔ ZeroTypeCondition (k := k) w x0' x' ζ ≤ Rp := baseRing_sup_le S ζ θ θ1 x0' x'
  set l' : IntermediateField k Ω := IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x'))) with hl'
  have hcoef : S0 ⊔ PositiveTypeCondition (k := k) w x0' x' ≤ l'.toSubalgebra.restrictScalars (valuationRing k w) :=
    sup_le (baseRing_le_extension S θ1 x0' x') (pPrimaryPart_le_extension S θ1 x0' x')
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
  have hpsi : ∀ φ : Polynomial Ω, ∃ P : Polynomial Ω, φ ∈ Φ → P ≠ 0 ∧ Coefficients l' P ∧
      p * count P (fun τ => w (ζ - τ) < 1) ≤ count φ (fun τ => w (u - τ) < w u) ∧
      ∃ N : ℕ, ∃ e ∈ S.R, ∃ s ∈ Rp, ∃ (γ : k) (a : Fin S.r → ℤ) (n m : ℤ), γ ≠ 0 ∧ w e = 1 ∧
        φ.eval u = e * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n * ζ ^ m) * (P.eval ζ + algebraMap k Ω ϖ ^ N * s) ∧
        w (algebraMap k Ω ϖ) ^ N < w (P.eval ζ) := by
    intro φ
    by_cases hφ : φ ∈ Φ
    · obtain ⟨j0, hj0, v1, hv1, hv11, γ1, a1, hγ1, hφj0, hrat⟩ := hφdom φ hφ
      obtain ⟨ψ', L, N, hψ'0, hψ'c, hcnt', hN', s, hs, hψs⟩ := hP S.R S0 Rp S.r e j0 x0' x' u ζ ϖ φ
        hr hpe he hϖ0 hϖ1 hζ1 hu0 (hφu φ hφ) hj0 hRp1 hS0 hrat hexpf
      refine ⟨ψ', fun _ => ⟨hψ'0, fun n => hcoef (hψ'c n), hcnt', N, v1, hv1, s, hs, γ1, a1, j0, -(L : ℤ),
        hγ1, hv11, ?_, hN'⟩⟩
      have hv10 : v1 ≠ 0 := by intro h0; rw [h0, map_zero] at hv11; exact zero_ne_one hv11
      have hγ10 : algebraMap k Ω γ1 ≠ 0 := (_root_.map_ne_zero _).2 hγ1
      have hmon0 : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a1 ≠ 0 := monomial_ne_zero (fun i => S.x_ne_zero i) a1
      rw [← hψs, hφj0, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    · exact ⟨1, fun h => absurd h hφ⟩
  choose F hF using hpsi
  set ψ' := Φ.image F with hψ'def
  set Y := Φ.image fun φ => φ.eval u with hYdef
  have hNz : LeadingTermNeZero ψ' := by
    intro P hP
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hP
    exact (hF φ hφ).1
  have hCf' : CoefficientFamily l' ψ' := by
    intro P hP
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hP
    exact (hF φ hφ).2.1
  have hcntψ' : p * count (productOfFactors ψ') (fun τ => w (ζ - τ) < 1) ≤ d := by
    calc p * count (productOfFactors ψ') (fun τ => w (ζ - τ) < 1)
        ≤ p * ∑ φ ∈ Φ, count (F φ) (fun τ => w (ζ - τ) < 1) :=
          Nat.mul_le_mul (le_refl p) (count_image_le Φ F (fun φ hφ => (hF φ hφ).1) _)
      _ = ∑ φ ∈ Φ, p * count (F φ) (fun τ => w (ζ - τ) < 1) := by rw [Finset.mul_sum]
      _ ≤ ∑ φ ∈ Φ, count φ (fun τ => w (u - τ) < w u) := Finset.sum_le_sum fun φ hφ => (hF φ hφ).2.2.1
      _ ≤ d := hcnt
  have hx'l' : ∀ i, x' i ∈ l' := fun i => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ ⟨some (Sum.inl i), rfl⟩)
  have hWl' : ∀ j, S.W j ∈ l' := fun j => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ ⟨some (Sum.inr (Sum.inr j)), rfl⟩)
  have hθ1l' : θ1 ∈ l' := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have htxpl' : ∀ o, translatedParameter S x0' x' o ∈ l' := fun o => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ ⟨o, rfl⟩)
  set Lf : IntermediateField k Ω := IntermediateField.adjoin k (insert U (insert θ1 (l : Set Ω))) with hLf
  have hlL : l ≤ Lf := fun f hf => IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))
  have hUL : U ∈ Lf := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hθ1L : θ1 ∈ Lf := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have huL : u ∈ Lf := hu ▸ sub_mem hUL (hlL hc)
  have hxL : ∀ i, S.x i ∈ Lf := fun i => hlL (S.mem_field (S.x_mem i).1)
  have hx'L : ∀ i, x' i ∈ Lf := by
    intro i
    obtain ⟨γ, a, n, -, h⟩ := (hx' i).2
    rw [h]; exact constMonomial_mem_field Lf hxL γ a huL n
  have hx0'L : x0' ∈ Lf := by
    have hp : (∏ i, x' i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
    have : x0' = algebraMap k Ω π' / ∏ i, x' i := by rw [← hprod, mul_div_cancel_right₀ _ hp]
    rw [this]
    exact div_mem (IntermediateField.algebraMap_mem Lf π') (prod_mem fun i _ => hx'L i)
  have hζL : ζ ∈ Lf := by
    rw [hζ]
    exact div_mem (pow_mem huL e) (mul_mem (IntermediateField.algebraMap_mem Lf γz) (monomial_mem_field Lf hxL ν))
  have hl'L : l' ≤ Lf := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro z (rfl | ⟨o, rfl⟩)
    · exact hθ1L
    · rcases o with _ | (i | (i | i))
      · exact hx0'L
      · exact hx'L i
      · exact hlL (S.mem_field (S.y_mem i).1)
      · exact hlL (S.mem_field (S.W_mem i))
  have hsup1 : l ⊔ k⟮U⟯ ≤ Lf := sup_le hlL (adjoin_simple_le_iff.2 hUL)
  have hsup2 : l' ⊔ k⟮ζ⟯ ≤ Lf := sup_le hl'L (adjoin_simple_le_iff.2 hζL)
  have hint1 : ∀ a ∈ Lf, IsIntegral (l ⊔ k⟮U⟯ : IntermediateField k Ω) a := by
    refine isIntegral_adjoin _ _ ?_
    rintro z (rfl | rfl | hz')
    · exact PotentialDecrease.isIntegral_of_mem (PotentialDecrease.mem_sup_adjoin l z)
    · refine isIntegral_root _ Gt (translatedParameter S 0 0) hGt ?_ hθ1
      rintro (_ | (i | (i | i)))
      · exact zero_mem (l ⊔ k⟮U⟯ : IntermediateField k Ω)
      · exact zero_mem (l ⊔ k⟮U⟯ : IntermediateField k Ω)
      · exact (le_sup_left : l ≤ l ⊔ k⟮U⟯) (S.mem_field (S.y_mem i).1)
      · exact (le_sup_left : l ≤ l ⊔ k⟮U⟯) (S.mem_field (S.W_mem i))
    · exact PotentialDecrease.isIntegral_of_mem ((le_sup_left : l ≤ l ⊔ k⟮U⟯) hz')
  set F2 : IntermediateField k Ω := l' ⊔ k⟮ζ⟯ with hF2
  have hl'F : l' ≤ F2 := le_sup_left
  have hζF : ζ ∈ F2 := PotentialDecrease.mem_sup_adjoin l' ζ
  have hzF : ∀ z ∈ insert S.x0 (insert u (Set.range S.x)), z ∈ F2 := by
    intro z hz'
    obtain ⟨γ, α, β, -, hzeq, -⟩ := hz z hz'
    rw [hzeq]; exact constMonomial_mem_field F2 (fun i => hl'F (hx'l' i)) γ α hζF β
  have htxF : ∀ o, translatedCoordinate S o ∈ F2 := by
    rintro (_ | (i | (i | i)))
    · exact hzF S.x0 (Set.mem_insert _ _)
    · exact hzF (S.x i) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    · exact hl'F (htxpl' (some (Sum.inr (Sum.inl i))))
    · exact hl'F (hWl' i)
  have hintT : ∀ a ∈ IntermediateField.adjoin k (insert θ (Set.range (translatedCoordinate S))), IsIntegral F2 a := by
    refine isIntegral_adjoin _ _ ?_
    rintro z (rfl | ⟨o, rfl⟩)
    · exact isIntegral_root F2 Gt (translatedCoordinate S) hGt htxF (by rw [hGspec]; exact hG.2.2.2.1)
    · exact PotentialDecrease.isIntegral_of_mem (htxF o)
  have hint2 : ∀ a ∈ Lf, IsIntegral F2 a := by
    refine isIntegral_adjoin _ _ ?_
    rintro z (rfl | rfl | hz')
    · have hz : z = u + c := by rw [hu]; ring
      rw [hz]
      exact IsIntegral.add (PotentialDecrease.isIntegral_of_mem (hzF u (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (hintT c (extensionBase_le_adjoin S hG hc))
    · exact PotentialDecrease.isIntegral_of_mem (hl'F hθ1l')
    · exact hintT z (extensionBase_le_adjoin S hG hz')
  obtain ⟨htr', hvff', hζt, hRS'⟩ := hN l l' Lf U ζ S (fun i : S.Index => translatedParameter S x0' x' (some i)) x' S.W hl hUt hRS
    (essFiniteType_extension S θ1 x0' x') (fun i => htxpl' (some i)) (isIntegral_extension S hGt hθ1 hx0 hprod) hsup1 hsup2
    (fun a ha => ⟨hint1 a ha, hint2 a ha⟩) hx'l' hvi hWl' S.resIndep
  obtain ⟨f0, hf0, P0, hP0, r1, hr1, hv0e⟩ := hexpf v0 hv0 1
  have hf0l' : f0 ∈ l' := baseRing_le_extension S θ1 x0' x' hf0
  have hf01 : w f0 ≤ 1 := hRp1 f0 (hS0 ((le_sup_left : S0 ≤ _) hf0))
  have hP0R : P0 ∈ Rp := hS0 hP0
  have hPr1 : w (P0 + r1) ≤ 1 := Valuation.map_add_le _ (hRp1 _ hP0R) (hRp1 _ hr1)
  set h : Polynomial Ω := X ^ bq - C f0 with hhdef
  have hheval : h.eval ζ = ζ ^ bq - f0 := by simp [hhdef]
  have hsmall : HasSmallValuation w l' ζ h := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hhdef, coeff_sub, coeff_X_pow, coeff_C]
      refine ⟨sub_mem ?_ ?_, Valuation.map_sub_le _ ?_ ?_⟩
      · split_ifs; exacts [one_mem _, zero_mem _]
      · split_ifs; exacts [hf0l', zero_mem _]
      · split_ifs; exacts [by rw [map_one], by rw [map_zero]; exact zero_le]
      · split_ifs; exacts [hf01, by rw [map_zero]; exact zero_le]
    · have : h.eval ζ = (ζ ^ bq - v0) + algebraMap k Ω ϖ * (P0 + r1) := by rw [hheval, hv0e]; ring
      rw [this]
      refine Valuation.map_add_lt _ hg1 ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hϖ1 hPr1
  have hrec : ∃ j : ℕ, ∃ a ∈ l', w (ζ ^ p ^ j - a) < 1 := by
    obtain ⟨i, hi⟩ := hbq
    exact ⟨i, f0, hf0l', by rw [← hi, ← hheval]; exact hsmall.2⟩
  have hOut := hRec l l' ζ ψ' d htr' hvff' hζt hRS' hζ1 hrec hNz hCf' hcntψ' hBelow
  have hζiR : ζ⁻¹ ∈ Rp := le_center _ ((le_sup_left : ZeroTypeCondition (k := k) w x0' x' ζ ≤ _) (rootOfUnity_inv_mem ζ x0' x'))
  have hgdec : ∃ s ∈ Rp, ∃ s' ∈ Rp, g = s * h.eval ζ + algebraMap k Ω ϖ * s' := by
    refine ⟨ζ⁻¹ ^ bq, pow_mem hζiR _, -(ζ⁻¹ ^ bq * (P0 + r1)),
      neg_mem (mul_mem (pow_mem hζiR _) (add_mem hP0R hr1)), ?_⟩
    have hg' : g = (ζ ^ bq)⁻¹ * (ζ ^ bq - v0) := by
      rw [← hgζ]; field_simp
    rw [hg', inv_pow, hheval, hv0e]; ring
  have hY : ∀ y ∈ Y, y ∈ K ∧ ∃ P ∈ ψ', ∃ N : ℕ, ∃ e ∈ S.R, ∃ s ∈ Rp, ∃ (γ : k) (a : Fin S.r → ℤ) (n m : ℤ),
      γ ≠ 0 ∧ w e = 1 ∧
      y = e * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n * ζ ^ m) * (P.eval ζ + algebraMap k Ω ϖ ^ N * s) ∧
      w (algebraMap k Ω ϖ) ^ N < w (P.eval ζ) := by
    intro y hy
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨hyK φ hφ, F φ, Finset.mem_image_of_mem _ hφ, (hF φ hφ).2.2.2⟩
  have hζmon : ∃ (γ : k) (a : Fin S.r → ℤ) (n : ℤ), γ ≠ 0 ∧ ζ = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n :=
    ⟨γz⁻¹, -ν, e, inv_ne_zero hγz, by
      rw [hζ, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_neg, map_inv₀, zpow_natCast, div_eq_mul_inv, mul_inv]; ring⟩
  have hK' : K = l ⊔ k⟮u⟯ := by rw [hK, hu, PotentialDecrease.sup_sub hc]
  have hut : Transcendental l u := hu ▸ PotentialDecrease.transcendental_sub hUt hc
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5⟩ := hU l l' K S θ θ1 u ζ g G π' ϖ x0' x' ψ' Y h Rp hK' hut hr hG Gt hGt
    hGspec hπ0 hπ1 hprod hx01 hϖ0 hϖ1 hl' hRpdef hθ1 hθθ1 hθ1d ⟨r0, hr0, hθr⟩ hζ1 hx' hζmon hz hY hsmall hg
    hgdec hOut A hA Ψ hΨ
  exact ⟨C, hC1, hC2, fun φ hφ => hC3 _ (Finset.mem_image_of_mem _ hφ), hC4, hC5⟩

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction

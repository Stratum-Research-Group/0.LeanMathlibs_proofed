import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodChartMonomialMultiple
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction

theorem multipleChartOfValueOutsideGroup_of_toricRefinement {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {p : ℕ} [Fact p.Prime] [CharP k p] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hS : Charts.ChartHasMonicStandardPresentation k Ω w)
    (hX : PerronToricCoordinates k Ω w) (hE : ExpansionInCoordinates k Ω w) (hP : ExistsReducedPolynomial k Ω w p) (hRec : ExistsGoodChartSmallOfValuationEqOne k Ω w p)
    (hN : ExchangedFieldIsState k Ω w) (hU : ChartUpDownValueOutsideGroup k Ω w) (hR : ToricRefinement k Ω w) : MultipleChartOfValueOutsideGroup k Ω w p := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  intro l U a j ψ hLocalUniformization hSt hψ hCf hj hAD hc0 hBelow K hK A hA Ψ hΨ
  subst hK
  obtain ⟨c0, hc0l, hc0⟩ := hc0
  obtain ⟨hmin, hdist⟩ := isMin_and_infDist_eq_of_valuation_ne hc0l hc0
  have hU1 := valuation_lt_one_of_isAdmissibleState hc0l hc0 hSt
  obtain ⟨hl, hUt, hRS, -⟩ := hSt
  obtain ⟨c, hcl, hcρ, hcc⟩ := exists_center_of_valuation_ne hc0l hc0
  obtain ⟨haL, hAlt, -⟩ := hAD
  rw [hdist] at hAlt ⊢
  set u := U - c with hu
  set q := p ^ j with hq
  set a0 := a - c ^ q with ha0
  have hfrob : U ^ q - a = u ^ q - a0 := pow_prime_pow_sub_eq_sub_pow_sub U c a j
  have hut : Transcendental l u := PotentialDecrease.transcendental_sub hUt hcl
  have hu0 : u ≠ 0 := fun h => hut (h ▸ isAlgebraic_zero)
  have hwu : w u = w (U - c0) := hcρ
  have hwu1 : w u < 1 := by
    rcases hcc with h | h
    · rw [hu, h, sub_zero]; exact hU1
    · exact h.2.trans hU1
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos j
  have hwa0 : w a0 = w u ^ q := by
    have : a0 = u ^ q - (U ^ q - a) := by rw [hfrob]; ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [map_pow, hwu]; exact hAlt), map_pow]
  have hwu0 : 0 < w u := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hu0)
  have ha00 : a0 ≠ 0 := by
    intro h; rw [h, map_zero] at hwa0; exact (pow_pos hwu0 q).ne' hwa0.symm
  have ha0l : a0 ∈ l := sub_mem haL (pow_mem hcl q)
  obtain ⟨g1, hg1, h1, hh1, hcgh⟩ := (hA.2.2 c).1 hcl
  obtain ⟨hd, hdA, hd0, hcd⟩ : ∃ hd ∈ A, hd ≠ 0 ∧ c * hd ∈ A := by
    by_cases h0 : h1 = 0
    · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
      rw [hcgh, h0, div_zero, zero_mul]; exact zero_mem _
    · refine ⟨h1, hh1, h0, ?_⟩
      rw [hcgh, div_mul_cancel₀ _ h0]; exact hg1
  have hAl : ∀ f ∈ A, f ∈ l := fun f hf => (hA.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩
  set φ := taylor c ψ with hφdef
  have hφ : φ ≠ 0 := by rwa [Ne, hφdef, taylor_eq_zero]
  have hφeval : φ.eval u = ψ.eval U := by rw [hφdef, taylor_eval, hu, sub_add_cancel]
  let Ψ0 := (insert c (insert hd (insert a0 (Ψ ∪ φ.coeffs)))).filter (· ≠ 0)
  have hΨ0 : ∀ b ∈ Ψ0, b ∈ l ∧ b ≠ 0 := by
    intro b hb
    obtain ⟨hb, hb0⟩ := Finset.mem_filter.1 hb
    refine ⟨?_, hb0⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hcl
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hAl _ hdA
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ha0l
    rcases Finset.mem_union.1 hb with hb | hb
    · exact (hΨ b hb).1
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hb
      exact taylor_coeff_mem_of_coeffsMem l ψ hCf hcl n
  obtain ⟨S, hSden, hSsees⟩ := hLocalUniformization _ hA Ψ0 hΨ0
  have hMonomial : ∀ b, b ≠ 0 → b ∈ insert c (insert hd (insert a0 (Ψ ∪ φ.coeffs))) → S.IsMonomial b :=
    fun b hb0 hb => (hSsees b (Finset.mem_filter.2 ⟨hb, hb0⟩)).1
  have hrS : 0 < S.r := by
    by_contra h0
    have h0 : S.r = 0 := by omega
    obtain ⟨e0, -, he0, α, hα⟩ := hMonomial a0 ha00 (by simp)
    have : w a0 = 1 := by
      rw [hα, map_mul, he0, one_mul, map_prod]
      exact Finset.prod_eq_one fun i _ => absurd i.2 (by omega)
    rw [hwa0] at this
    exact (pow_lt_one₀ zero_le hwu1 hq0.ne').ne this
  have hmono : ∀ n, ∃ v ∈ S.R, w v = 1 ∧ ∃ b : Fin S.r → ℤ, φ.coeff n ≠ 0 → φ.coeff n = v * laurentMonomial S.x b := by
    intro n
    by_cases h0 : φ.coeff n = 0
    · exact ⟨1, one_mem _, map_one w, 0, fun h => absurd h0 h⟩
    · obtain ⟨v, hv, hv1, b, hb⟩ := hMonomial _ h0 (by
        simp only [Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (Or.inr (Or.inr (coeff_mem_coeffs h0)))))
      exact ⟨v, hv, hv1, b, fun _ => by rw [hb]; rfl⟩
  choose vf hvf hvf1 af haf using hmono
  obtain ⟨j0, hj0, hdom⟩ := Finset.exists_max_image φ.support (fun n => w (φ.coeff n * u ^ n))
    (Polynomial.support_nonempty.2 hφ)
  have hφ0 : φ.coeff j0 ≠ 0 := Polynomial.mem_support_iff.1 hj0
  have hxS0 : ∀ i, S.x i ≠ 0 := S.valIndep.1
  have hvf0 : ∀ n, vf n ≠ 0 := fun n h => by have := hvf1 n; rw [h, map_zero] at this; exact zero_ne_one this
  have hratio : ∀ n, φ.coeff n ≠ 0 → φ.coeff n * u ^ n / (φ.coeff j0 * u ^ j0) =
      vf n / vf j0 * (laurentMonomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)) := by
    intro n hn
    rw [haf n hn, haf j0 hφ0]
    exact mul_laurentMonomial_div_eq hxS0 hu0 (hvf0 j0) _ _ n j0
  have hwratio : ∀ n, φ.coeff n ≠ 0 → w (laurentMonomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)) =
      w (φ.coeff n * u ^ n) / w (φ.coeff j0 * u ^ j0) := by
    intro n hn
    rw [← map_div₀, hratio n hn, map_mul w (vf n / vf j0), map_div₀, hvf1, hvf1, div_one, one_mul]
  let Λ : Finset ((Fin S.r → ℤ) × ℤ) :=
    ((Finset.univ.image fun i => ((Pi.single i 1 : Fin S.r → ℤ), (0 : ℤ))) ∪ {((0 : Fin S.r → ℤ), (1 : ℤ))}) ∪
      ((φ.support.filter fun n => w (φ.coeff n * u ^ n) < w (φ.coeff j0 * u ^ j0)).image
        fun n => (af n - af j0, (n : ℤ) - j0))
  have hpos0 : 0 < w (φ.coeff j0 * u ^ j0) := by
    rw [map_mul, map_pow]
    exact mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hφ0)) (pow_pos hwu0 _)
  have hΛ : ∀ b ∈ Λ, w (laurentMonomial S.x b.1 * u ^ b.2) < 1 := by
    intro b hb
    simp only [Λ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_filter] at hb
    rcases hb with (⟨i, rfl⟩ | rfl) | ⟨n, ⟨hn, hlt⟩, rfl⟩
    · simp only [laurentMonomial_single, zpow_zero, mul_one]; exact (S.x_mem i).2
    · simp only [laurentMonomial_zero, zpow_one, one_mul]; exact hwu1
    · rw [hwratio n (Polynomial.mem_support_iff.1 hn)]
      exact (div_lt_one hpos0).2 hlt
  have hRSu : SameRatRankResTrdeg w l (l ⊔ k⟮u⟯) := by rw [hu, PotentialDecrease.sup_adjoin_sub_eq hcl]; exact hRS
  obtain ⟨e, ν, x', ζ, he, hζ, hζ1, hx', hvi, htor⟩ := hX l S u S.essFiniteType hu0 hRSu Λ hΛ
  have hmemΛ1 : ∀ i, ((Pi.single i 1 : Fin S.r → ℤ), (0 : ℤ)) ∈ Λ := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hmemΛ2 : ((0 : Fin S.r → ℤ), (1 : ℤ)) ∈ Λ :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hxi : ∀ i, ∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ S.x i = laurentMonomial x' α * ζ ^ β := by
    intro i
    obtain ⟨α, β, heq, hpos, -⟩ := htor (Pi.single i 1) 0
    exact ⟨α, β, hpos (hmemΛ1 i), by rw [← heq, laurentMonomial_single, zpow_zero, mul_one]⟩
  have hux : ∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ u = laurentMonomial x' α * ζ ^ β := by
    obtain ⟨α, β, heq, hpos, -⟩ := htor 0 1
    exact ⟨α, β, hpos hmemΛ2, by rw [← heq, laurentMonomial_zero, zpow_one, one_mul]⟩
  have hφdom : ∀ n, φ.coeff n ≠ 0 → ∃ v ∈ S.R, ∃ (α : Fin S.r → ℤ) (β : ℤ), w v = 1 ∧
      φ.coeff n * u ^ n / (φ.coeff j0 * u ^ j0) = v * (laurentMonomial x' α * ζ ^ β) ∧
      ((∀ i, 0 < α i) ∨ (α = 0 ∧ (n : ℤ) - j0 = e * β)) := by
    intro n hn
    obtain ⟨α, β, heq, hpos, hone⟩ := htor (af n - af j0) ((n : ℤ) - j0)
    refine ⟨vf n / vf j0, by rw [div_eq_mul_inv]; exact mul_mem (hvf n) (S.inv_mem (hvf j0) (hvf1 j0)),
      α, β, by rw [map_div₀, hvf1, hvf1, div_one], by rw [hratio n hn, heq], ?_⟩
    by_cases hlt : w (φ.coeff n * u ^ n) < w (φ.coeff j0 * u ^ j0)
    · exact Or.inl (hpos (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Polynomial.mem_support_iff.2 hn, hlt⟩))))
    · right
      have heq1 : w (φ.coeff n * u ^ n) = w (φ.coeff j0 * u ^ j0) :=
        le_antisymm (hdom n (Polynomial.mem_support_iff.2 hn)) (not_lt.1 hlt)
      exact hone (by rw [hwratio n hn, heq1, div_self hpos0.ne'])
  obtain ⟨v0, hv0, hv01, ν', hν'⟩ := hMonomial a0 ha00 (by simp)
  change a0 = v0 * laurentMonomial S.x ν' at hν'
  have hmonν'0 : laurentMonomial S.x ν' ≠ 0 := laurentMonomial_ne_zero hxS0 ν'
  have hwmon : w (laurentMonomial S.x ν') = w u ^ q := by rw [← hwa0, hν', map_mul, hv01, one_mul]
  obtain ⟨α, β, heq, -, hone⟩ := htor (-ν') (q : ℤ)
  have hw1 : w (laurentMonomial S.x (-ν') * u ^ (q : ℤ)) = 1 := by
    rw [laurentMonomial_neg, map_mul, map_inv₀, zpow_natCast, map_pow, hwmon]
    exact inv_mul_cancel₀ (pow_pos hwu0 q).ne'
  obtain ⟨hα0, hqeβ⟩ := hone hw1
  rw [hα0, laurentMonomial_zero, one_mul] at heq
  have hβ0 : 0 ≤ β := by
    by_contra hβ
    have h1 : (e : ℤ) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    have h2 : (0 : ℤ) < q := by exact_mod_cast hq0
    omega
  set bq := β.toNat with hbqdef
  have hbq : (bq : ℤ) = β := Int.toNat_of_nonneg hβ0
  have hζbq : ζ ^ bq = u ^ q / laurentMonomial S.x ν' := by
    rw [← zpow_natCast, hbq, ← heq, laurentMonomial_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  have hdvd : e ∣ q := Int.natCast_dvd_natCast.1 ⟨β, hqeβ⟩
  obtain ⟨i, -, hei⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
  have hi : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hei
    have hmν : laurentMonomial S.x ν ∈ l := Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction.laurentMonomial_mem l (fun i => S.mem_field_of_mem_localRing (S.x_mem i).1) ν
    have hmν0 : w (laurentMonomial S.x ν) ≠ 0 := (Valuation.ne_zero_iff w).2 (laurentMonomial_ne_zero hxS0 ν)
    apply hc0 _ hmν
    rw [← hwu]
    rw [hζ, hei, pow_one, map_div₀] at hζ1
    exact ((div_eq_one_iff_eq hmν0).1 hζ1).symm
  have hpe : p ∣ e := by rw [hei]; exact dvd_pow_self p hi
  have hMemSupAdjoin : U ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := PotentialDecrease.mem_sup_adjoin_self l U
  have hlK : l ≤ l ⊔ k⟮U⟯ := le_sup_left
  have huK : u ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := sub_mem hMemSupAdjoin (hlK hcl)
  set g := 1 - a0 / u ^ q with hgdef
  have huq0 : u ^ q ≠ 0 := pow_ne_zero q hu0
  have hgK : g ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) :=
    sub_mem (one_mem _) (div_mem (hlK ha0l) (pow_mem huK q))
  have hgζ : g * ζ ^ bq = ζ ^ bq - v0 := by
    rw [hζbq, hgdef, hν']; field_simp
  have hf : U ^ q - a = u ^ q * g := by rw [hfrob, hgdef]; field_simp
  have hg1 : w (ζ ^ bq - v0) < 1 := by
    rw [← hgζ, map_mul, map_pow, hζ1, one_pow, mul_one]
    have : w g = w (U ^ q - a) / w (u ^ q) := by
      rw [← map_div₀, hf, mul_div_cancel_left₀ _ huq0]
    rw [this, map_pow, hwu]
    exact (div_lt_one (pow_pos (hwu ▸ hwu0) q)).2 hAlt
  have hψU : ψ.eval U ≠ 0 := by
    intro h0
    exact hUt (PotentialDecrease.isIntegral_of_mem_roots hψ hCf ((mem_roots hψ).2 h0)).isAlgebraic
  have hyK : φ.eval u ∈ (l ⊔ k⟮U⟯ : IntermediateField k Ω) := by
    rw [hφeval, eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hlK (hCf i)) (pow_mem hMemSupAdjoin _)
  have hcnt := rootCount_taylor_le_potential (w := w) (c := c) ψ hmin hcρ
  have hΨ0S : ∀ b ∈ Ψ0, b ∈ l ∧ S.IsMonomial b := fun b hb => ⟨(hΨ0 b hb).1, (hSsees b hb).1⟩
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5⟩ := exists_monomialChart_isMonomial_eval_sub (p := p) hw hS hE hP hRec hN hU
    (K := l ⊔ k⟮U⟯) S φ (j0 := j0) (e := e) (ν := ν) (x' := x') (ζ := ζ) (bq := bq)
    (d := potential w l U ψ) (v0 := v0) (v1 := vf j0) (g := g) (a1 := af j0) hl hUt hRS hcl hu rfl hrS hpe he
    hζ hζ1 hx' hvi hxi hux hφdom (hvf j0) (hvf1 j0) (haf j0 hφ0) hφ0 hu0 (hφeval ▸ hψU) hyK hcnt hBelow
    hv0 hgK hgζ hg1 A hSden Ψ0 hΨ0S
  have hrK : 0 < Desingularization.rationalRank (Desingularization.restrict w (l ⊔ k⟮U⟯ : IntermediateField k Ω)) := by
    rw [← hRS.1, ← S.r_eq]; exact hrS
  have hmem0 : ∀ b, b ≠ 0 → b ∈ insert c (insert hd (insert a0 (Ψ ∪ φ.coeffs))) → b ∈ Ψ0 :=
    fun b hb0 hb => Finset.mem_filter.2 ⟨hb, hb0⟩
  obtain ⟨C', hgood, hbeta⟩ := exists_isGoodChart_memMonomialMultiple (ψ := ψ) hR A Ψ C hu hU1 hcc hdA hcd hrK hC1
    (fun b hb => hC2 b (hmem0 b (hΨ b hb).2 (by simp [hb])))
    (fun h0 => hC2 c (hmem0 c h0 (by simp)))
    (hC2 hd (hmem0 hd hd0 (by simp))).1 (hφeval ▸ hC3) hC4 hC5 hf
  refine ⟨C', hgood, ?_⟩
  rw [← hwu]; exact hbeta

end Desingularization.SemistableReduction.GoodCharts

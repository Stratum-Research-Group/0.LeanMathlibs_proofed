import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.IntegralClosurePrimes.IntegralClosurePrimes
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart (La Ls Lb Le : List A) (N i₁ l₁ : ℕ) : Subalgebra A (FractionRing A) :=
  _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls i₁ : Set (FractionRing A)) {g | g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁}
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)

variable {La Ls Lb Le : List A} {N i₁ l₁ : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.getD_mem_of_lt {L : List (FractionRing A)} {n : ℕ} (h : n < L.length) : L.getD n 1 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.firstChart_le_secondBlowupChart : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls i₁ ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral (x : FractionRing A) (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) x) :
    x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart (x : A) : algebraMap A (FractionRing A) x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ :=
  Subalgebra.algebraMap_mem _ x

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_first (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    ∀ c ∈ Ideal.span {x | x ∈ La}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := fun c hc =>
  _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.firstChart_le_secondBlowupChart ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_of_firstGenerators_chart hs0 ha0 ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A)) hi₁).1 c hc)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_second (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) :
    ∀ c ∈ Ideal.span {x | x ∈ Ls}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := fun c hc =>
  _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.firstChart_le_secondBlowupChart ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_of_firstGenerators_chart hs0 ha0 ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A)) hi₁).2 c hc)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_div_mem_secondBlowupChart (g : FractionRing A) (hg : g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁) :
    g * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.div_mem_normalizedBlowupSubalgebra hg

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero {a : A} (h : a ≠ 0) : algebraMap A (FractionRing A) a ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_type_cases (hl₁ : l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length) :
    (∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1) ∨
      ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.getD_mem_of_lt hl₁)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.exists_blowup_generator_of_secondBlowupChart (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) (hl₁ : l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length)
    (hLe : ∀ e ∈ Le, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ Lb})) :
    ∃ x : FractionRing A, x ≠ 0 ∧
      (∀ c ∈ Ideal.span {x | x ∈ Lb}, algebraMap A (FractionRing A) c * x⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∧
      (∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)) [P.IsPrime],
        ∃ b ∈ Lb, ∃ h : algebraMap A (FractionRing A) b * x⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁,
          (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∉ P) ∧
      ((∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧ x = algebraMap A (FractionRing A) b0) ∨
        ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
          x = algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 * e0)) := by
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have hx1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator_ne_zero (N := N) ha0 hs0 hi₁
  have hS : ∀ a : A, algebraMap A (FractionRing A) a ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a
  rcases _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_type_cases hl₁ with ⟨b0, hb0L, hg1⟩ | ⟨e0, he0L, hg1⟩
  · have hb0' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hb0 b0 hb0L)
    have hdiv : ∀ c ∈ Ideal.span {x | x ∈ Lb}, algebraMap A (FractionRing A) c *
        (algebraMap A (FractionRing A) b0)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring) hS fun b hb => ?_
      have e : algebraMap A (FractionRing A) b * (algebraMap A (FractionRing A) b0)⁻¹ =
          (algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹) *
            ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ := by
        rw [← hg1]; field_simp
      rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_div_mem_secondBlowupChart _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inl ⟨b, hb, rfl⟩))
    refine ⟨algebraMap A (FractionRing A) b0, hb0', hdiv,
      fun P _ => ⟨b0, hb0L, hdiv b0 (Ideal.subset_span hb0L), ?_⟩, Or.inl ⟨b0, hb0L, hg1, rfl⟩⟩
    have e1 : (⟨algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) b0)⁻¹,
        hdiv b0 (Ideal.subset_span hb0L)⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = 1 :=
      Subtype.ext (mul_inv_cancel₀ hb0')
    rw [e1]; exact (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top ‹_›)
  · have he0' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (he0 e0 he0L)
    set a := (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1
    set s := (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2
    have ha' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 a hm.1)
    have hs' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hs0 s hm.2)
    set x := algebraMap A (FractionRing A) (a ^ N * s * e0)
    have hx : x = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁ * algebraMap A (FractionRing A) e0 := by
      simp only [x, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator, a, s, map_mul, map_pow]
    have hx0 : x ≠ 0 := by rw [hx]; exact mul_ne_zero hx1 he0'
    have hdiv : ∀ c ∈ Ideal.span {x | x ∈ Lb}, algebraMap A (FractionRing A) c * x⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring) hS fun b hb => ?_
      have e : algebraMap A (FractionRing A) b * x⁻¹ =
          (algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹) *
            ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ := by
        rw [← hg1, hx, mul_inv, mul_assoc]
      rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_div_mem_secondBlowupChart _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inl ⟨b, hb, rfl⟩))
    refine ⟨x, hx0, hdiv, fun P _ => ?_, Or.inr ⟨e0, he0L, hg1, rfl⟩⟩
    by_contra hall
    push Not at hall
    have hJ : ∀ c ∈ Ideal.span {x | x ∈ Lb},
        ∃ h : algebraMap A (FractionRing A) c * x⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁,
          (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∈ P := by
      intro c hc
      refine ⟨hdiv c hc, ?_⟩
      induction hc using Submodule.span_induction with
      | mem y hy => exact hall y hy (hdiv y (Ideal.subset_span hy))
      | zero =>
        have : (⟨algebraMap A (FractionRing A) 0 * x⁻¹, hdiv 0 (Ideal.zero_mem _)⟩ :
            _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = 0 :=
          Subtype.ext (by simp)
        rw [this]; exact P.zero_mem
      | add y z hy hz ihy ihz =>
        have : (⟨algebraMap A (FractionRing A) (y + z) * x⁻¹, hdiv _ (Ideal.add_mem _ hy hz)⟩ :
            _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = ⟨_, hdiv y hy⟩ + ⟨_, hdiv z hz⟩ :=
          Subtype.ext (by simp [add_mul])
        rw [this]; exact P.add_mem ihy ihz
      | smul r y hy ihy =>
        have : (⟨algebraMap A (FractionRing A) (r • y) * x⁻¹, hdiv _ (Ideal.mul_mem_left _ r hy)⟩ :
            _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = ⟨algebraMap A (FractionRing A) r, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart r⟩ * ⟨_, hdiv y hy⟩ :=
          Subtype.ext (by simp [smul_eq_mul, mul_assoc])
        rw [this]; exact P.mul_mem_left _ ihy
    have hbicl := hLe e0 he0L
    have hzeq : algebraMap A (FractionRing A) (a ^ N * e0) * x⁻¹ =
        (algebraMap A (FractionRing A) s)⁻¹ := by
      simp only [x, map_mul, map_pow]; field_simp
    have hzmem : algebraMap A (FractionRing A) (a ^ N * e0) * x⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isIntegral_div_of_mem_integralClosureSet (S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring) hS
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring) hS
          fun b hb => hdiv b (Ideal.subset_span hb)) hbicl)
    have hzP := _root_.Desingularization.FunctorialResolution.LaurentCharts.IntegralClosurePrimes.mem_prime_of_mem_integralClosure P hJ hbicl hzmem
    have e1 : (⟨algebraMap A (FractionRing A) s, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart s⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) * ⟨_, hzmem⟩ = 1 :=
      Subtype.ext (by
        show algebraMap A (FractionRing A) s *
          (algebraMap A (FractionRing A) (a ^ N * e0) * x⁻¹) = 1
        rw [hzeq, mul_inv_cancel₀ hs'])
    exact (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top ‹_›) (e1 ▸ P.mul_mem_left _ hzP)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart_le {T : Subalgebra A (FractionRing A)} (hT : ∀ x : FractionRing A, IsIntegral T x → x ∈ T)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (ha : ∀ c ∈ Ideal.span {x | x ∈ La}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ T)
    (hs : ∀ c ∈ Ideal.span {x | x ∈ Ls}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ T)
    (hg : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁, y * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ T) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ≤ T := by
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls i₁ ≤ T := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le hT ?_ fun g hg => ?_
    · rintro _ ⟨x, rfl⟩; exact T.algebraMap_mem x
    · obtain ⟨a', ha', s', hs', rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_firstGenerators.1 hg
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators_getD hi₁, map_mul, map_mul, mul_inv]
      have e : algebraMap A (FractionRing A) a' * algebraMap A (FractionRing A) s' *
          ((algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ *
            (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹) =
          (algebraMap A (FractionRing A) a' * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹) *
            (algebraMap A (FractionRing A) s' *
              (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹) := by ring
      rw [e]; exact T.mul_mem (ha a' (Ideal.subset_span ha')) (hs s' (Ideal.subset_span hs'))
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le hT h1 hg

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_of_mem_integralClosure {T : Subalgebra A (FractionRing A)} (hT : ∀ x : FractionRing A, IsIntegral T x → x ∈ T)
    {J : Ideal A} {y : FractionRing A} (hJ : ∀ c ∈ J, algebraMap A (FractionRing A) c * y⁻¹ ∈ T)
    {b : A} (hb : b ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J) :
    algebraMap A (FractionRing A) b * y⁻¹ ∈ T :=
  hT _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isIntegral_div_of_mem_integralClosureSet (S := T.toSubring) (fun a => T.algebraMap_mem a) hJ hb)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_firstGenerator_mem_of_mem_integralClosure {T : Subalgebra A (FractionRing A)} (hT : ∀ x : FractionRing A, IsIntegral T x → x ∈ T)
    (ha : ∀ c ∈ Ideal.span {x | x ∈ La}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ T)
    (hs : ∀ c ∈ Ideal.span {x | x ∈ Ls}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ T) {bP : A}
    (hbP : bP ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls})) :
    algebraMap A (FractionRing A) bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ ∈ T := by
  have hd := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_mul (S := T.toSubring)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_pow (S := T.toSubring) (fun a => T.algebraMap_mem a) ha N) hs
  have := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_of_mem_integralClosure hT hd hbP
  rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator, map_mul, map_pow]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generators_div_mem_of_first_type {T : Subalgebra A (FractionRing A)} (hT : ∀ x : FractionRing A, IsIntegral T x → x ∈ T)
    (hs0 : ∀ x ∈ Ls, x ≠ 0) (ha0 : ∀ x ∈ La, x ≠ 0) (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    {b0 : A} (hg1 : algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    {bP : A} (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (hbP : ∀ c ∈ Ideal.span {x | x ∈ Lb}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) bP)⁻¹ ∈ T)
    (hb0 : algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈ T)
    (hLe : ∀ e ∈ Le, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ Lb})) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁, y * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ T := by
  have hx1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator_ne_zero (N := N) ha0 hs0 hi₁
  intro y hy
  rw [← hg1]
  rcases _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.1 hy with ⟨b, hb, rfl⟩ | ⟨e, he, rfl⟩
  · have eq : algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ *
        (algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹)⁻¹ =
        (algebraMap A (FractionRing A) b * (algebraMap A (FractionRing A) bP)⁻¹) *
          (algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹) := by
      rw [mul_inv, inv_inv]; field_simp
    rw [eq]; exact T.mul_mem (hbP b (Ideal.subset_span hb)) hb0
  · have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_of_mem_integralClosure hT hbP (hLe e he)
    have eq : algebraMap A (FractionRing A) e *
        (algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹)⁻¹ =
        (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e) *
          (algebraMap A (FractionRing A) bP)⁻¹ * algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) *
          (algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹) := by
      rw [mul_inv, inv_inv, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator]; simp only [map_mul, map_pow]; field_simp
    rw [eq]; exact T.mul_mem (T.mul_mem h1 (T.algebraMap_mem _)) hb0

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generators_div_mem_of_second_type {T : Subalgebra A (FractionRing A)}
    {e0 : A} (hg1 : algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    (he0 : (algebraMap A (FractionRing A) e0)⁻¹ ∈ T)
    {bP : A} (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (hbP : ∀ c ∈ Ideal.span {x | x ∈ Lb}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) bP)⁻¹ ∈ T)
    (hbPa : algebraMap A (FractionRing A) bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ ∈ T) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁, y * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ T := by
  intro y hy
  rw [← hg1]
  rcases _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.1 hy with ⟨b, hb, rfl⟩ | ⟨e, he, rfl⟩
  · have eq : algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ *
        (algebraMap A (FractionRing A) e0)⁻¹ =
        (algebraMap A (FractionRing A) b * (algebraMap A (FractionRing A) bP)⁻¹) *
          (algebraMap A (FractionRing A) bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹) *
          (algebraMap A (FractionRing A) e0)⁻¹ := by
      field_simp
    rw [eq]; exact T.mul_mem (T.mul_mem (hbP b (Ideal.subset_span hb)) hbPa) he0
  · exact T.mul_mem (T.algebraMap_mem e) he0

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_blowup {e0 : A} (hg1 : algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1) :
    ∀ c ∈ Ideal.span {x | x ∈ Lb},
      algebraMap A (FractionRing A) c *
        (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 * e0))⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring) (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a) fun b hb => ?_
  have e : algebraMap A (FractionRing A) b *
      (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 * e0))⁻¹ =
      (algebraMap A (FractionRing A) b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹) *
        ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ := by
    rw [← hg1, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator, map_mul (algebraMap A (FractionRing A)) _ e0, mul_inv, mul_assoc]
  rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_div_mem_secondBlowupChart _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inl ⟨b, hb, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.inv_secondParameter_mem_secondBlowupChart (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) {e0 : A} (he0L : e0 ∈ Le)
    (hg1 : algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    (hLe : ∀ e ∈ Le, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ Lb})) :
    (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_of_mem_integralClosure _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_blowup hg1) (hLe e0 he0L)
  have ha' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 _ hm.1)
  have he' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (he0 e0 he0L)
  have e : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e0) *
      (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 * e0))⁻¹ =
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ := by
    simp only [map_mul, map_pow]; field_simp
  rwa [e] at h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.inv_mem_secondBlowupChart_of_second_type (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) {e0 : A} (he0L : e0 ∈ Le)
    (hg1 : algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    (hLe : ∀ e ∈ Le, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ Lb}))
    {e : ℕ} (hspanLe : Ideal.span {x | x ∈ Le} = Ideal.span {x | x ∈ Ls} ^ e) :
    (algebraMap A (FractionRing A) e0)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have hsinv := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.inv_secondParameter_mem_secondBlowupChart ha0 hs0 he0 hi₁ he0L hg1 hLe
  have he' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (he0 e0 he0L)
  have hs' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hs0 _ hm.2)
  have hspow : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ^ e ∈ Ideal.span {x | x ∈ Le} := by
    rw [hspanLe]; exact Ideal.pow_mem_pow (Ideal.subset_span (s := {x | x ∈ Ls}) hm.2) e
  have h1 : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ^ e) *
      (algebraMap A (FractionRing A) e0)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (S := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).toSubring) (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a) (fun z hz => by
      rw [hg1]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generator_div_mem_secondBlowupChart _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_secondGenerators.2 (Or.inr ⟨z, hz, rfl⟩))) _ hspow
  have e2 : (algebraMap A (FractionRing A) e0)⁻¹ =
      algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ^ e) * (algebraMap A (FractionRing A) e0)⁻¹ *
        ((algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹) ^ e := by
    rw [map_pow, inv_pow]; field_simp
  rw [e2]; exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ hsinv _)

end

end Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart

import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalCharacters
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.Transfer
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart
import Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.SecondChartRegularity
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.SecondBlowupRegularity
universe u

section

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.exists_regular_parameters_of_associated {R : Type*} [CommRing R] [IsLocalRing R] {r m : ℕ} (l l' : Fin r → R) (z : Fin m → R)
    (hassoc : ∀ D, Associated (l D) (l' D)) (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R)
    (σ : {D : Fin r // ¬ IsUnit (l' D)} → Fin m) (hσ : Function.Injective σ)
    (hσl : ∀ D, Associated (l' D.1) (z (σ D))) :
    ∃ z' : Fin m → R, Ideal.span (Set.range z') = IsLocalRing.maximalIdeal R ∧
      ∃ σ' : {D : Fin r // ¬ IsUnit (l D)} → Fin m, Function.Injective σ' ∧ ∀ D, l D.1 = z' (σ' D) := by
  classical
  have hnu : ∀ D : Fin r, ¬ IsUnit (l D) → ¬ IsUnit (l' D) := fun D h hu => h ((hassoc D).isUnit_iff.2 hu)
  let σ' : {D : Fin r // ¬ IsUnit (l D)} → Fin m := fun D => σ ⟨D.1, hnu D.1 D.2⟩
  have hσ' : Function.Injective σ' := fun D₁ D₂ h => Subtype.ext (by have := congrArg Subtype.val (hσ h); exact this)
  let z' : Fin m → R := fun i => if h : ∃ D, σ' D = i then l (Classical.choose h).1 else z i
  have hz'σ : ∀ D, z' (σ' D) = l D.1 := fun D => by
    have h : ∃ D', σ' D' = σ' D := ⟨D, rfl⟩
    simp only [z', dif_pos h]
    rw [hσ' (Classical.choose_spec h)]
  have hz'a : ∀ i, Associated (z' i) (z i) := fun i => by
    by_cases h : ∃ D, σ' D = i
    · simp only [z', dif_pos h]
      have hD := Classical.choose_spec h
      set D := Classical.choose h
      rw [← hD]
      exact (hassoc D.1).trans (hσl ⟨D.1, hnu D.1 D.2⟩)
    · simp only [z', dif_neg h]; exact Associated.refl _
  refine ⟨z', ?_, σ', hσ', fun D => (hz'σ D).symm⟩
  rw [← hz]
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hz'a i
    have e : z' i = z i * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [SetLike.mem_coe, e]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (hz'a i).symm
    have e : z i = z' i * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [SetLike.mem_coe, e]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.associated_of_map_eq_span {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R] {𝔞 𝔡 : Ideal A} {d : ℕ}
    {a' l' a lam : R} (ha0 : a ≠ 0) (h1 : 𝔞.map (algebraMap A R) = Ideal.span {a'})
    (h2 : 𝔞.map (algebraMap A R) = Ideal.span {a}) (h3 : 𝔡.map (algebraMap A R) = Ideal.span {a' ^ d * l'})
    (h4 : 𝔡.map (algebraMap A R) = Ideal.span {a ^ d * lam}) : Associated lam l' := by
  have haa : Associated a' a := Ideal.span_singleton_eq_span_singleton.1 (h1.symm.trans h2)
  have hdd : Associated (a' ^ d * l') (a ^ d * lam) := Ideal.span_singleton_eq_span_singleton.1 (h3.symm.trans h4)
  have h5 : Associated (a ^ d * l') (a ^ d * lam) := ((haa.pow_pow (n := d)).symm.mul_right l').trans hdd
  exact (Associated.of_mul_left h5 (Associated.refl _) (pow_ne_zero d ha0)).symm

end

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.not_mem_prime_of_isUnit {O : Subalgebra A (FractionRing A)} (P : Ideal O) [P.IsPrime] {y : FractionRing A}
    (hy : y ∈ O) (hyi : y⁻¹ ∈ O) (hy0 : y ≠ 0) : (⟨y, hy⟩ : O) ∉ P := by
  intro h
  have e : (⟨y, hy⟩ : O) * ⟨y⁻¹, hyi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
  exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 (e ▸ P.mul_mem_right _ h))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.exists_mem_ratio_not_mem_prime {O : Subalgebra A (FractionRing A)} (P : Ideal O) [P.IsPrime] {𝔞 𝔟 𝔧 : Ideal A}
    (h𝔧 : 𝔟 = 𝔞 * 𝔧) {a bP : A} (ha' : algebraMap A (FractionRing A) a ≠ 0) (hbP : bP ∈ 𝔟)
    (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (haO : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) a)⁻¹ ∈ O)
    (h𝔟O : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O) (ha : a ∈ 𝔞) :
    ∃ j0 ∈ 𝔧, ∃ h : algebraMap A (FractionRing A) (a * j0) * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O,
      (⟨_, h⟩ : O) ∉ P := by
  by_contra hall
  push Not at hall
  have hmem : ∀ y ∈ 𝔞 * 𝔧, ∃ h : algebraMap A (FractionRing A) y * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O,
      (⟨_, h⟩ : O) ∈ P := by
    intro y hy
    refine Submodule.mul_induction_on hy (fun a' ha'm j hj => ?_) (fun y z hy hz => ?_)
    · have h1 : algebraMap A (FractionRing A) (a' * j) * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O :=
        h𝔟O _ (h𝔧 ▸ Ideal.mul_mem_mul ha'm hj)
      have h2 : algebraMap A (FractionRing A) (a * j) * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O :=
        h𝔟O _ (h𝔧 ▸ Ideal.mul_mem_mul ha hj)
      refine ⟨h1, ?_⟩
      have e : (⟨_, h1⟩ : O) = ⟨_, haO a' ha'm⟩ * ⟨_, h2⟩ := Subtype.ext (by
        show algebraMap A (FractionRing A) (a' * j) * (algebraMap A (FractionRing A) bP)⁻¹ =
          algebraMap A (FractionRing A) a' * (algebraMap A (FractionRing A) a)⁻¹ *
            (algebraMap A (FractionRing A) (a * j) * (algebraMap A (FractionRing A) bP)⁻¹)
        rw [map_mul, map_mul]; field_simp)
      rw [e]; exact P.mul_mem_left _ (hall j hj h2)
    · obtain ⟨h1, h1P⟩ := hy
      obtain ⟨h2, h2P⟩ := hz
      have h3 : algebraMap A (FractionRing A) (y + z) * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O := by
        rw [map_add, add_mul]; exact O.add_mem h1 h2
      refine ⟨h3, ?_⟩
      have e : (⟨_, h3⟩ : O) = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext (by
        show algebraMap A (FractionRing A) (y + z) * (algebraMap A (FractionRing A) bP)⁻¹ =
          algebraMap A (FractionRing A) y * (algebraMap A (FractionRing A) bP)⁻¹ +
            algebraMap A (FractionRing A) z * (algebraMap A (FractionRing A) bP)⁻¹
        rw [map_add, add_mul])
      rw [e]; exact P.add_mem h1P h2P
  obtain ⟨h1, h1P⟩ := hmem bP (h𝔧 ▸ hbP)
  have e : (⟨_, h1⟩ : O) = 1 := Subtype.ext (mul_inv_cancel₀ hbP0)
  exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 (e ▸ h1P))

end

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

section

variable {La Ls Lb Le : List A} {N i₁ l₁ e : ℕ} {𝔞 𝔟 Sj 𝔧 : Ideal A}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.adjoinInv_le_of_integrallyClosed (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (hLb : Ideal.span {x | x ∈ Lb} = 𝔟) (hLe : Ideal.span {x | x ∈ Le} = Sj ^ e)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hbicl : (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * Sj))
    (hebicl : ((𝔞 ^ N * Sj ^ e : Ideal A) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟) (h𝔧 : 𝔟 = 𝔞 * 𝔧)
    {F : FractionRing A} (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (hF0 : F ≠ 0)
    {bP : A} (hbP : bP ∈ 𝔟) (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (h𝔟O : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (hchart : (∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
        algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∨
      ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)) [P.IsPrime]
    (hPs : (⟨algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart _)⟩ :
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∉ P)
    {T : Subalgebra A (FractionRing A)} (hT : ∀ x : FractionRing A, IsIntegral T x → x ∈ T)
    (h𝔟T : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ T)
    (hunit : ∀ y (_ : y ∈ T) (hyO : y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F),
      (⟨y, hyO⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∉ P → y⁻¹ ∈ T) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F ≤ T := by
  have hXO : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have ha' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 _ hm.1)
  have hs' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hs0 _ hm.2)
  have haO : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F :=
    fun c hc => hXO (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_first ha0 hs0 hi₁ c (hLa ▸ hc))
  have haA : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ 𝔞 := hLa ▸ Ideal.subset_span hm.1
  obtain ⟨j0, hj0, hwO, hwP⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.exists_mem_ratio_not_mem_prime P h𝔧 ha' hbP hbP0 haO h𝔟O haA
  have hwT : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) *
      (algebraMap A (FractionRing A) bP)⁻¹ ∈ T := h𝔟T _ (h𝔧 ▸ Ideal.mul_mem_mul haA hj0)
  have hwiT := hunit _ hwT hwO hwP
  have hw0 : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) *
      (algebraMap A (FractionRing A) bP)⁻¹ ≠ 0 := by
    intro h0
    apply hwP
    have : (⟨_, hwO⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) = 0 := Subtype.ext h0
    rw [this]; exact P.zero_mem
  have hj0' : algebraMap A (FractionRing A) j0 ≠ 0 := by
    intro h0; apply hw0; rw [map_mul, h0, mul_zero, zero_mul]
  have haT : ∀ c ∈ Ideal.span {x | x ∈ La}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ T := by
    intro c hc
    have h1 : algebraMap A (FractionRing A) (c * j0) * (algebraMap A (FractionRing A) bP)⁻¹ ∈ T :=
      h𝔟T _ (h𝔧 ▸ Ideal.mul_mem_mul (hLa ▸ hc) hj0)
    have e : algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ =
        algebraMap A (FractionRing A) (c * j0) * (algebraMap A (FractionRing A) bP)⁻¹ *
          (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) *
            (algebraMap A (FractionRing A) bP)⁻¹)⁻¹ := by
      simp only [map_mul]; field_simp
    rw [e]; exact T.mul_mem h1 hwiT
  have hsiT : (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ T := hunit _ (T.algebraMap_mem _) _ hPs
  have hsT : ∀ c ∈ Ideal.span {x | x ∈ Ls}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ T :=
    fun c _ => T.mul_mem (T.algebraMap_mem c) hsiT
  have h𝔟T' : ∀ c ∈ Ideal.span {x | x ∈ Lb}, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) bP)⁻¹ ∈ T := fun c hc => h𝔟T c (hLb ▸ hc)
  have hLe' : ∀ e' ∈ Le, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e' ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ Lb}) := by
    intro e' he'
    rw [hLb]
    exact hebicl (Ideal.mul_mem_mul (Ideal.pow_mem_pow haA N) (hLe ▸ Ideal.subset_span he'))
  have hg : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁, y * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ T := by
    rcases hchart with ⟨b0, hb0L, hg1, hb0O⟩ | ⟨e0, he0L, hg1⟩
    · have hb0' : algebraMap A (FractionRing A) b0 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hb0 b0 hb0L)
      have hzT : algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) bP)⁻¹ ∈ T :=
        h𝔟T b0 (hLb ▸ Ideal.subset_span hb0L)
      have hzO : algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) bP)⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := h𝔟O b0 (hLb ▸ Ideal.subset_span hb0L)
      have hzi : (algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) bP)⁻¹)⁻¹ =
          algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm]
      have hzP := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.not_mem_prime_of_isUnit P hzO (hzi ▸ hb0O) (mul_ne_zero hb0' (inv_ne_zero hbP0))
      have := hunit _ hzT hzO hzP
      rw [hzi] at this
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generators_div_mem_of_first_type hT hs0 ha0 hi₁ hg1 hbP0 h𝔟T' this hLe'
    · have he0' : algebraMap A (FractionRing A) e0 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (he0 e0 he0L)
      have hspanLe : Ideal.span {x | x ∈ Le} = Ideal.span {x | x ∈ Ls} ^ e := by rw [hLe, hLs]
      have hinvX := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.inv_mem_secondBlowupChart_of_second_type ha0 hs0 he0 hi₁ he0L hg1 hLe' hspanLe
      have hP0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.not_mem_prime_of_isUnit P (hXO (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart e0)) (hXO hinvX) he0'
      have he0T := hunit _ (T.algebraMap_mem e0) (hXO (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart e0)) hP0
      have hbPicl : bP ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}) := by
        rw [hLa, hLs]; exact hbicl hbP
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generators_div_mem_of_second_type hg1 he0T hbP0 h𝔟T' (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_firstGenerator_mem_of_mem_integralClosure hT haT hsT hbPicl)
  have hXT : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ≤ T := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart_le hT hi₁ haT hsT hg
  have hFP := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.not_mem_prime_of_isUnit P (hXO hF) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _) hF0
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hXT (hunit F (hXT hF) (hXO hF) hFP)

end

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.exists_localization_iso_normalizedBlowup (O : Subalgebra A (FractionRing A)) (hO : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra O) (𝔟 Sj : Ideal A) {bP : A}
    (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (h𝔟O : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ O)
    (P : Ideal O) [P.IsPrime] {s : A} (hs : s ∈ Sj)
    (hPs : (⟨algebraMap A (FractionRing A) s, O.algebraMap_mem s⟩ : O) ∉ P)
    (hle : ∀ T : Subalgebra A (FractionRing A), _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra T →
      (∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ T) →
      (∀ y (_ : y ∈ T) (hyO : y ∈ O), (⟨y, hyO⟩ : O) ∉ P → y⁻¹ ∈ T) → O ≤ T) :
    ∃ (_ : IsDomain (Localization.Away (algebraMap A (FractionRing A) bP)))
      (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 bP)) (_ : 𝔮.IsPrime),
      ¬ (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 bP)) ≤ 𝔮) ∧
      Nonempty (Localization.AtPrime 𝔮 ≃ₐ[A] Localization.AtPrime P) := by
  haveI hdom : IsDomain (Localization.Away (algebraMap A (FractionRing A) bP)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hbP0)
  have hj' := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 bP hbP0
  have hrange : (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0).range ≤ O := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.range_chartEmbedding_le 𝔟 bP hbP0 O hO h𝔟O
  have hj : Function.Injective (O.val : O →ₐ[A] FractionRing A) := Subtype.val_injective
  let ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 bP →ₐ[A] O :=
    (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0).codRestrict O fun c => hrange (AlgHom.mem_range_self _ c)
  let φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 bP →ₐ[A] Localization.AtPrime P :=
    (IsScalarTower.toAlgHom A O (Localization.AtPrime P)).comp ψ
  have hφ : ∀ c, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding O.val hj P (φ c) = _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0 c := fun c =>
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap O.val hj P (ψ c)
  obtain ⟨𝔮, h𝔮⟩ : ∃ 𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 bP),
      𝔮 = (IsLocalRing.maximalIdeal (Localization.AtPrime P)).comap φ := ⟨_, rfl⟩
  haveI : 𝔮.IsPrime := h𝔮 ▸ Ideal.comap_isPrime _ _
  have mem𝔮 : ∀ c, c ∈ 𝔮 ↔ ¬ IsUnit (φ c) := fun c => by
    rw [h𝔮, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  obtain ⟨χ, hχ, hχloc⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_localization_comparison O.val hj (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0) hj' P 𝔮 φ hφ mem𝔮
  set T := (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0) hj' 𝔮).range
  have hT : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra T := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_localizationEmbedding _ hj' 𝔮 (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_chartEmbedding 𝔟 bP hbP0)
  have h𝔟T : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ T := by
    intro c hc
    obtain ⟨c', hc'⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_chartEmbedding_mul_eq 𝔟 bP hbP0 hc
    refine (AlgHom.mem_range _).mpr ⟨algebraMap _ _ c', ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap, ← hc', mul_inv_cancel_right₀ hbP0]
  have hunit : ∀ y (_ : y ∈ T) (hyO : y ∈ O), (⟨y, hyO⟩ : O) ∉ P → y⁻¹ ∈ T := by
    intro y hyT hyO hyP
    obtain ⟨w, hw⟩ := (AlgHom.mem_range _).mp hyT
    have h1 : χ w = algebraMap O (Localization.AtPrime P) ⟨y, hyO⟩ :=
      _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective O.val hj P (by rw [hχ, hw, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap]; rfl)
    have hu : IsUnit (χ w) := by
      rw [h1]; exact IsLocalization.map_units (Localization.AtPrime P) (⟨⟨y, hyO⟩, hyP⟩ : P.primeCompl)
    have hwu := hχloc w hu
    refine (AlgHom.mem_range _).mpr ⟨↑hwu.unit⁻¹, ?_⟩
    have h2 : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0) hj' 𝔮 ↑hwu.unit⁻¹ * y = 1 := by
      rw [← hw, ← map_mul, IsUnit.val_inv_mul, map_one]
    exact eq_inv_of_mul_eq_one_left h2
  have hOT : O ≤ T := hle T hT h𝔟T hunit
  have hsurj := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localization_comparison_surjective O.val hj (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 bP hbP0) hj' P 𝔮 χ hχ hχloc (by
    rintro _ ⟨x, rfl⟩; exact hOT x.2)
  have hinj : Function.Injective χ := fun z z' h =>
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective _ hj' 𝔮 (by rw [← hχ, ← hχ, h])
  refine ⟨hdom, 𝔮, inferInstance, fun hle' => ?_, ⟨AlgEquiv.ofBijective χ ⟨hinj, hsurj⟩⟩⟩
  have h1 := (mem𝔮 _).mp (hle' (Ideal.mem_map_of_mem _ hs))
  apply h1
  rw [φ.commutes, IsScalarTower.algebraMap_apply A O (Localization.AtPrime P)]
  exact IsLocalization.map_units (Localization.AtPrime P) (⟨algebraMap A O s, hPs⟩ : P.primeCompl)

end

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.map_eq_span_singleton_of_div_mem {O : Subalgebra A (FractionRing A)} (P : Ideal O) [P.IsPrime] {J : Ideal A} {x : A}
    (hx : x ∈ J) (h : ∀ c ∈ J, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) x)⁻¹ ∈ O)
    (hx0 : algebraMap A (FractionRing A) x ≠ 0) :
    J.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {algebraMap A (Localization.AtPrime P) x} := by
  refine le_antisymm ?_ (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.mem_map_of_mem _ hx)))
  rw [Ideal.map_le_iff_le_comap]
  intro c hc
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  refine ⟨algebraMap O (Localization.AtPrime P) ⟨_, h c hc⟩, ?_⟩
  rw [IsScalarTower.algebraMap_apply A O (Localization.AtPrime P) x,
    IsScalarTower.algebraMap_apply A O (Localization.AtPrime P) c, ← map_mul]
  congr 1
  exact Subtype.ext (by
    show algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) x)⁻¹ *
      algebraMap A (FractionRing A) x = algebraMap A (FractionRing A) c
    rw [inv_mul_cancel_right₀ hx0])

variable {La Ls Lb Le : List A} {N i₁ l₁ e : ℕ} {𝔞 𝔟 Sj 𝔧 : Ideal A} {r d : ℕ} {𝔡 : Fin r → Ideal A}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.regularOffCenter_adjoinInv (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (hLb : Ideal.span {x | x ∈ Lb} = 𝔟) (hLe : Ideal.span {x | x ∈ Le} = Sj ^ e)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hbicl : (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * Sj))
    (hebicl : ((𝔞 ^ N * Sj ^ e : Ideal A) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟) (h𝔧 : 𝔟 = 𝔞 * 𝔧)
    (hGood : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 Sj 𝔡 d)
    {F : FractionRing A} (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (hF0 : F ≠ 0)
    {bP : A} (hbP : bP ∈ 𝔟) (hbP0 : bP ≠ 0)
    (h𝔟O : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (hchart : (∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
        algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∨
      ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    {δ : Fin r → A} (hδ : ∀ D, δ D ∈ 𝔡 D ∧ δ D ≠ 0)
    (h𝔡 : ∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (hl : ∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)) [P.IsPrime]
    (hP : ∃ c ∈ Sj, (⟨algebraMap A (FractionRing A) c, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart c)⟩ :
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∉ P) :
    IsRegularLocalRing (Localization.AtPrime P) ∧
      ∃ (m : ℕ) (z : Fin m → Localization.AtPrime P),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = m ∧
        ∃ σ : {D : Fin r // ¬ IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P)
            ⟨algebraMap A (FractionRing A) (δ D) /
              algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d), hl D⟩)} → Fin m,
          Function.Injective σ ∧ ∀ D, algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P)
            ⟨algebraMap A (FractionRing A) (δ D.1) /
              algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d), hl D.1⟩ = z (σ D) := by
  have hXO : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ≤ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have hbP0K : algebraMap A (FractionRing A) bP ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero hbP0
  have ha' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 _ hm.1)
  have hs' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hs0 _ hm.2)
  have hO : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral (B := A) (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (f := F) (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral y hy) hF hF0 x hx
  have hsO : ∀ c ∈ Sj, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) :=
    fun c hc => hXO (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_second ha0 hs0 hi₁ c (hLs ▸ hc))
  have haO : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c *
      (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) :=
    fun c hc => hXO (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_first ha0 hs0 hi₁ c (hLa ▸ hc))
  have hsSj : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ∈ Sj := hLs ▸ Ideal.subset_span hm.2
  have haA : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ 𝔞 := hLa ▸ Ideal.subset_span hm.1
  have hPs : (⟨algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2,
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F).algebraMap_mem _⟩ : (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)) ∉ P := by
    obtain ⟨c, hc, hcP⟩ := hP
    intro hsP
    apply hcP
    have e : (⟨algebraMap A (FractionRing A) c, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart c)⟩ : (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)) =
        ⟨algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2,
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F).algebraMap_mem _⟩ * ⟨_, hsO c hc⟩ :=
      Subtype.ext (by
        show algebraMap A (FractionRing A) c = algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 *
          (algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹)
        field_simp)
    rw [e]; exact P.mul_mem_right _ hsP
  obtain ⟨_, 𝔮, _, hIS, ⟨eχ⟩⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.exists_localization_iso_normalizedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hO 𝔟 Sj hbP0K h𝔟O P hsSj hPs
    (fun T hT h𝔟T hunit => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.adjoinInv_le_of_integrallyClosed hLa hLs hLb hLe ha0 hs0 hb0 he0 hi₁ hbicl hebicl h𝔧 hF hF0 hbP hbP0K h𝔟O
      hchart P hPs hT h𝔟T hunit)
  have hG : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime P) 𝔞 𝔡 d := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isMonomialRegular_of_algEquiv eχ (hGood bP hbP 𝔮 hIS)
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  refine ⟨hG.1, ?_⟩
  obtain ⟨a', l', m, z, ha'm, hl'm, hz, hdim, σ, hσ, hσl⟩ := hG.2
  set abar : Localization.AtPrime P := algebraMap A (Localization.AtPrime P) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1
  have habar0 : abar ≠ 0 := by
    intro h0
    apply ha'
    have : algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P)
        (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1) = 0 := by
      rw [← IsScalarTower.algebraMap_apply]; exact h0
    have h2 := hinj (this.trans (map_zero _).symm)
    exact congrArg Subtype.val h2
  have h2 : 𝔞.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {abar} := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.map_eq_span_singleton_of_div_mem P haA haO ha'
  have hassoc : ∀ D, Associated (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P)
      ⟨algebraMap A (FractionRing A) (δ D) /
        algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d), hl D⟩) (l' D) := by
    intro D
    have hδK : algebraMap A (FractionRing A) (δ D) ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hδ D).2
    have h4a : (𝔡 D).map (algebraMap A (Localization.AtPrime P)) =
        Ideal.span {algebraMap A (Localization.AtPrime P) (δ D)} := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.map_eq_span_singleton_of_div_mem P (hδ D).1 (h𝔡 D) hδK
    have hδeq : algebraMap A (Localization.AtPrime P) (δ D) =
        abar ^ d * algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P)
          ⟨algebraMap A (FractionRing A) (δ D) /
            algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d), hl D⟩ := by
      rw [IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (Localization.AtPrime P) (δ D)]
      simp only [abar, IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
        (Localization.AtPrime P), ← map_pow, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, Subalgebra.coe_algebraMap]
      rw [mul_div_cancel₀ _ (by rw [map_pow]; exact pow_ne_zero _ ha')]
    rw [hδeq] at h4a
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.associated_of_map_eq_span habar0 ha'm h2 (hl'm D) h4a
  obtain ⟨z', hz', σ', hσ', hσ'l⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.exists_regular_parameters_of_associated _ l' z hassoc hz σ hσ (fun D => hσl D)
  exact ⟨m, z', hz', hdim, σ', hσ', hσ'l⟩

end

end

section

section

variable {A K k : Type u} [CommRing A] [Field K] [Algebra A K] [Field k] [Algebra k K]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.equivToFieldSubalgebra (Oa : Subalgebra A K) (hk' : ∀ c : k, algebraMap k K c ∈ Oa) : Oa ≃+* _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.regularOffCenter_toFieldSubalgebra {r : ℕ} (Oa : Subalgebra A K) (hk' : ∀ c : k, algebraMap k K c ∈ Oa) (l : Fin r → K)
    (hl : ∀ D, l D ∈ Oa) (Sj : Ideal A) (hS : ∀ a ∈ Sj, algebraMap A K a ∈ Oa)
    (hicl : ∀ x : K, IsIntegral Oa x → x ∈ Oa)
    (hbody : ∀ (P : Ideal Oa) [P.IsPrime], (∃ a ∈ Sj, ∃ h : algebraMap A K a ∈ Oa, (⟨_, h⟩ : Oa) ∉ P) →
      IsRegularLocalRing (Localization.AtPrime P) ∧
      ∃ (m : ℕ) (z : Fin m → Localization.AtPrime P),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = m ∧
        ∃ σ : {D : Fin r // ¬ IsUnit (algebraMap Oa (Localization.AtPrime P) ⟨l D, hl D⟩)} → Fin m,
          Function.Injective σ ∧ ∀ D, algebraMap Oa (Localization.AtPrime P) ⟨l D.1, hl D.1⟩ = z (σ D)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk') l Sj := by
  set e := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.equivToFieldSubalgebra Oa hk'
  refine ⟨fun x hx => ?_, hS, hl, fun P _ hP => ?_⟩
  · refine hicl x (hx.map_of_comp_eq (e.symm : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk' →+* Oa) (RingHom.id K) (RingHom.ext fun y => rfl))
  · set P' := P.comap (e : Oa →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk')
    haveI : P'.IsPrime := Ideal.comap_isPrime _ _
    have H : P'.primeCompl.map (e : Oa →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk').toMonoidHom = P.primeCompl := by
      ext y
      refine ⟨?_, fun hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
      · show e.symm y ∉ P'
        rw [Ideal.mem_comap]; show ¬ (e (e.symm y) ∈ P); rw [e.apply_symm_apply]; exact hy
    let E : Localization.AtPrime P' ≃+* Localization.AtPrime P :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P') (Localization.AtPrime P) e H
    have hE : ∀ x, E (algebraMap Oa (Localization.AtPrime P') x) =
        algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk') (Localization.AtPrime P) (e x) := fun x =>
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    obtain ⟨a, ha, haP⟩ := hP
    obtain ⟨hreg, m, z, hz, hdim, σ, hσ, hσl⟩ := hbody P' ⟨a, ha, hS a ha, fun h => haP h⟩
    refine ⟨IsRegularLocalRing.of_ringEquiv E, m, fun i => E (z i), ?_, ?_, ?_⟩
    · have h2 : Ideal.map (E : Localization.AtPrime P' →+* Localization.AtPrime P) (Ideal.span (Set.range z)) =
          Ideal.span (Set.range fun i => E (z i)) := by
        rw [Ideal.map_span, ← Set.range_comp]; rfl
      rw [← h2, hz]
      exact IsLocalRing.map_ringEquiv_maximalIdeal E
    · rw [← hdim]; exact (ringKrullDim_eq_of_ringEquiv E).symm
    · have hunit : ∀ D : Fin r, ¬ IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra Oa hk') (Localization.AtPrime P) ⟨l D, hl D⟩) →
          ¬ IsUnit (algebraMap Oa (Localization.AtPrime P') ⟨l D, hl D⟩) := fun D h hu => h (by
        have := hu.map E
        rwa [hE] at this)
      refine ⟨fun D => σ ⟨D.1, hunit D.1 D.2⟩, fun D₁ D₂ h12 =>
        Subtype.ext (by have := congrArg Subtype.val (hσ h12); exact this), fun D => ?_⟩
      show _ = E (z (σ ⟨D.1, hunit D.1 D.2⟩))
      rw [← hσl ⟨D.1, hunit D.1 D.2⟩, hE]
      rfl

end

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

variable {La Ls Lb Le : List A} {N i₁ l₁ e : ℕ} {𝔞 𝔟 Sj 𝔧 : Ideal A} {r d : ℕ} {𝔡 : Fin r → Ideal A}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.regularOffCenter_of {k : Type u} [Field k] [Algebra k (FractionRing A)]
    (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (hLb : Ideal.span {x | x ∈ Lb} = 𝔟) (hLe : Ideal.span {x | x ∈ Le} = Sj ^ e)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hbicl : (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * Sj))
    (hebicl : ((𝔞 ^ N * Sj ^ e : Ideal A) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟) (h𝔧 : 𝔟 = 𝔞 * 𝔧)
    (hGood : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 Sj 𝔡 d)
    {F : FractionRing A} (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (hF0 : F ≠ 0)
    (hk' : ∀ c : k, algebraMap k (FractionRing A) c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    {bP : A} (hbP : bP ∈ 𝔟) (hbP0 : bP ≠ 0)
    (h𝔟O : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (hchart : (∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
        algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∨
      ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)
    {δ : Fin r → A} (hδ : ∀ D, δ D ∈ 𝔡 D ∧ δ D ≠ 0)
    (h𝔡 : ∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (hl : ∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk')
      (fun D => algebraMap A (FractionRing A) (δ D) /
        algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d)) Sj :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.regularOffCenter_toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hk' _ hl Sj (fun a _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a))
    (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral (B := A) (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (f := F) (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral y hy) hF hF0 x hx)
    (fun P _ hP => by
      obtain ⟨a, ha, _, haP⟩ := hP
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.regularOffCenter_adjoinInv hLa hLs hLb hLe ha0 hs0 hb0 he0 hi₁ hbicl hebicl h𝔧 hGood hF hF0 hbP hbP0 h𝔟O
        hchart hδ h𝔡 hl P ⟨a, ha, haP⟩)

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.regular_off_center_on_pieces : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.RegularOffCenterOnPieces.{u} := by
  intro A _ _ k _ _ hk La Ls Lb Le N i₁ l₁ e 𝔞 𝔟 Sj 𝔧 r d 𝔡 hLa hLs hLb hLe ha0 hs0 hb0 he0 hi₁ _ hbicl hebicl h𝔧
    hGood F hF hF0 bP δ hbP hbP0 hδ h𝔟O h𝔡 hchart hl
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.regularOffCenter_of hLa hLs hLb hLe ha0 hs0 hb0 he0 hi₁ hbicl hebicl h𝔧 hGood hF hF0 _ hbP hbP0 h𝔟O hchart hδ h𝔡 hl

end

end Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.SecondBlowupRegularity

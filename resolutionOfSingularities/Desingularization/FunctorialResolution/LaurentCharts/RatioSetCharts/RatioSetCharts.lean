import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.DivisibilityBounds
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.PrincipalityOnCharts
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.RatioSetCharts
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime {O : Subalgebra A (FractionRing A)} (P : Ideal O) (z : FractionRing A) : Prop :=
  ∃ o₁ o₂ : O, o₁ ∉ P ∧ o₂ ∉ P ∧ z * (o₂ : FractionRing A) = o₁

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime.mul {O : Subalgebra A (FractionRing A)} {P : Ideal O} [hP : P.IsPrime] {z z' : FractionRing A}
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P z) (h' : _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P z') : _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P (z * z') := by
  obtain ⟨o1, o2, h1, h2, e⟩ := h
  obtain ⟨o1', o2', h1', h2', e'⟩ := h'
  refine ⟨o1 * o1', o2 * o2', fun hm => (hP.mem_or_mem hm).elim h1 h1',
    fun hm => (hP.mem_or_mem hm).elim h2 h2', ?_⟩
  simp only [Subalgebra.coe_mul]; rw [← e, ← e']; ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime.ne_zero {O : Subalgebra A (FractionRing A)} {P : Ideal O} {z : FractionRing A} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P z) : z ≠ 0 := by
  obtain ⟨o1, o2, h1, -, e⟩ := h
  intro hz; rw [hz, zero_mul] at e
  exact h1 (by rw [show o1 = 0 from Subtype.ext e.symm]; exact P.zero_mem)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart (𝔞 𝔟 Sj : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (d : ℕ) (bP s a : A) (δ : Fin r → A) :
    Subalgebra A (FractionRing A) :=
  _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 (bP * s) s (a ^ d) δ) ∅ 1

variable {𝔞 𝔟 Sj : Ideal A} {r : ℕ} {𝔡 : Fin r → Ideal A} {d : ℕ} {bP s a : A} {δ : Fin r → A}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.mem_ratioChart_of_isIntegral (x : FractionRing A) (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP s a δ) x) : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP s a δ :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_isIntegral hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioSet_subset_ratioChart : _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 (bP * s) s (a ^ d) δ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP s a δ :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.mem_normalizedBlowupSubalgebra_of_mem hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.isIntegral_of_mem_ratioChart (x : FractionRing A) (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP s a δ) :
    IsIntegral (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 (bP * s) s (a ^ d) δ)) x := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra at hx
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, Set.image_empty, Set.union_empty] at hx
  exact hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioSet_subset {T : Subalgebra A (FractionRing A)} (hbP : algebraMap A (FractionRing A) bP ≠ 0)
    (hs : algebraMap A (FractionRing A) s ≠ 0)
    (h𝔟 : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ T)
    (hS : ∀ c ∈ Sj, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) s)⁻¹ ∈ T)
    (hA : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) a)⁻¹ ∈ T)
    (h𝔡 : ∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈ T) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 (bP * s) s (a ^ d) δ ⊆ T := by
  rintro z ((((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨_, y, hy, rfl⟩) | ⟨D, y, hy, rfl⟩)
  · have h' : z = (algebraMap A (FractionRing A) 1)⁻¹ := h
    rw [h', map_one, inv_one]; exact T.one_mem
  · rw [pow_one, pow_one] at hy
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_mul (S := T.toSubring) h𝔟 hS y hy
    rwa [div_eq_mul_inv, map_mul]
  · rw [div_eq_mul_inv]; exact hS y hy
  · have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_pow (S := T.toSubring) (fun c => T.algebraMap_mem c) hA d y hy
    rwa [div_eq_mul_inv, map_pow]
  · rw [div_eq_mul_inv]; exact h𝔡 D y hy

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.adjoinInv_le_adjoinInv_mul {R : Subalgebra A (FractionRing A)} {g w : FractionRing A} (hw : w ∈ R)
    (hgw : g * w ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R g ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (g * w) := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _) ?_
  have hw0 : w ≠ 0 := right_ne_zero_of_mul hgw
  have e : g⁻¹ = (g * w)⁻¹ * w := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
  rw [e]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ hw)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.isUnitAtPrime_of_not_mem_extendIdeal {R : Subalgebra A (FractionRing A)} {f : FractionRing A} (hf : f ∈ R) (hf0 : f ≠ 0)
    {P : Ideal R} [hP : P.IsPrime] (hfP : (⟨f, hf⟩ : R) ∉ P) (w : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f)
    (hw : w ∉ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P) : _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P (w : FractionRing A) := by
  obtain ⟨y, hy, n, hyn⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hf hf0).1 w.2
  refine ⟨⟨y, hy⟩, ⟨f, hf⟩ ^ n, fun hyP => hw ⟨⟨y, hy⟩, hyP, n, ?_⟩, fun h => hfP (hP.mem_of_pow_mem n h), ?_⟩
  · rw [hyn, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf0), mul_one]
  · simp only [SubmonoidClass.coe_pow]
    rw [hyn, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf0), mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.exists_mem_isUnitAtPrime_ratio {R : Subalgebra A (FractionRing A)} {f : FractionRing A} (hf : f ∈ R) (hf0 : f ≠ 0)
    {P : Ideal R} [hP : P.IsPrime] (hfP : (⟨f, hf⟩ : R) ∉ P) {𝔞 𝔟 𝔧 : Ideal A} (h𝔧 : 𝔟 = 𝔞 * 𝔧) {a bP : A}
    (ha : a ∈ 𝔞) (ha0 : algebraMap A (FractionRing A) a ≠ 0) (hbP : bP ∈ 𝔟)
    (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (hA : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) a)⁻¹ ∈ R)
    (h𝔟 : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) :
    ∃ j0 ∈ 𝔧, a * j0 ∈ 𝔟 ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P (algebraMap A (FractionRing A) (a * j0) * (algebraMap A (FractionRing A) bP)⁻¹) := by
  have hQ := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal_isPrime hf hf0 hfP
  set Q := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P
  have haj : ∀ j ∈ 𝔧, a * j ∈ 𝔟 := fun j hj => h𝔧 ▸ Ideal.mul_mem_mul ha hj
  by_contra hall
  push Not at hall
  have hall' : ∀ (j : A) (hj : j ∈ 𝔧), (⟨_, h𝔟 _ (haj j hj)⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) ∈ Q := by
    intro j hj
    by_contra hn
    exact hall j hj (haj j hj) (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.isUnitAtPrime_of_not_mem_extendIdeal hf hf0 hfP _ hn)
  have hM : ∀ y ∈ 𝔞 * 𝔧, ∃ h : algebraMap A (FractionRing A) y * (algebraMap A (FractionRing A) bP)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f,
      (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) ∈ Q := by
    intro y hy
    refine Submodule.mul_induction_on hy (fun x hx j hj => ?_) (fun x z hx hz => ?_)
    · have hxa : algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) a)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f :=
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R f (hA x hx)
      have e : algebraMap A (FractionRing A) (x * j) * (algebraMap A (FractionRing A) bP)⁻¹ =
          (algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) a)⁻¹) *
            (algebraMap A (FractionRing A) (a * j) * (algebraMap A (FractionRing A) bP)⁻¹) := by
        rw [map_mul, map_mul]; field_simp
      refine ⟨e ▸ Subalgebra.mul_mem _ hxa (h𝔟 _ (haj j hj)), ?_⟩
      have : (⟨algebraMap A (FractionRing A) (x * j) * (algebraMap A (FractionRing A) bP)⁻¹,
          e ▸ Subalgebra.mul_mem _ hxa (h𝔟 _ (haj j hj))⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) =
          ⟨_, hxa⟩ * ⟨_, h𝔟 _ (haj j hj)⟩ := Subtype.ext e
      rw [this]; exact Q.mul_mem_left _ (hall' j hj)
    · obtain ⟨h1, h1Q⟩ := hx
      obtain ⟨h2, h2Q⟩ := hz
      have e : algebraMap A (FractionRing A) (x + z) * (algebraMap A (FractionRing A) bP)⁻¹ =
          algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) bP)⁻¹ +
            algebraMap A (FractionRing A) z * (algebraMap A (FractionRing A) bP)⁻¹ := by
        rw [map_add, add_mul]
      refine ⟨e ▸ Subalgebra.add_mem _ h1 h2, ?_⟩
      have : (⟨algebraMap A (FractionRing A) (x + z) * (algebraMap A (FractionRing A) bP)⁻¹,
          e ▸ Subalgebra.add_mem _ h1 h2⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) = ⟨_, h1⟩ + ⟨_, h2⟩ :=
        Subtype.ext e
      rw [this]; exact Q.add_mem h1Q h2Q
  obtain ⟨h1, h1Q⟩ := hM bP (h𝔧 ▸ hbP)
  have e1 : (⟨algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) bP)⁻¹, h1⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) = 1 :=
    Subtype.ext (mul_inv_cancel₀ hbP0)
  rw [e1] at h1Q
  exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 h1Q)

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.exists_generator_of_principal_after_blowup {R : Subalgebra A (FractionRing A)} (hRicl : ∀ x, IsIntegral R x → x ∈ R) {f : FractionRing A}
    (hf : f ∈ R) (hf0 : f ≠ 0) {P : Ideal R} [hP : P.IsPrime] (hfP : (⟨f, hf⟩ : R) ∉ P) {𝔟 J : Ideal A}
    (hJ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 J) {bP : A} (hbP : bP ∈ 𝔟) (hbP0 : algebraMap A (FractionRing A) bP ≠ 0)
    (h𝔟 : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f)
    (L : Finset A) (hL : Ideal.span (L : Set A) = J) :
    ∃ δ ∈ J, δ ≠ 0 ∧ ∃ y : R, y ∉ P ∧ (y : FractionRing A) ≠ 0 ∧
      ∀ c ∈ J, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) δ)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (f * y) := by
  have hQ := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal_isPrime hf hf0 hfP
  set Q := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P
  have hO₁icl : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) x → x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hRicl hf hf0
  obtain ⟨t, ht, hmap⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.principal_on_normalized_chart A 𝔟 J hJ bP hbP hbP0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) hO₁icl h𝔟 Q
  have hnz : ∃ z ∈ L, z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : J = ⊥ := by
      rw [← hL, Ideal.span_eq_bot]; exact fun z hz => hall z hz
    rw [hbot, Ideal.map_bot, eq_comm, Ideal.span_singleton_eq_bot] at hmap
    exact nonZeroDivisors.ne_zero ht hmap
  obtain ⟨δ, hδL, hδ0, f2, hf2Q, hdiv⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.exists_generator_near_prime (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) Q L hnz ⟨t, by rw [hL]; exact hmap⟩
  obtain ⟨y2, hy2, n, hy2n⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hf hf0).1 f2.2
  have hy2P : (⟨y2, hy2⟩ : R) ∉ P := by
    intro hm
    exact hf2Q ⟨⟨y2, hy2⟩, hm, n, by rw [hy2n, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf0), mul_one]⟩
  have hy20 : y2 ≠ 0 := by
    intro h0; apply hy2P
    rw [show (⟨y2, hy2⟩ : R) = 0 from Subtype.ext h0]; exact P.zero_mem
  set T := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R (f * y2)
  have hfy : f * y2 ≠ 0 := mul_ne_zero hf0 hy20
  have hO₁T : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f ≤ T := _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.adjoinInv_le_adjoinInv_mul hy2 hfy
  have hy2inv : y2⁻¹ ∈ T := by
    have h1 : (y2 * f)⁻¹ ∈ T := by rw [mul_comm]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem hf0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ hf) h1
  have hf2inv : (f2 : FractionRing A)⁻¹ ∈ T := by
    have e : (f2 : FractionRing A)⁻¹ = y2⁻¹ * f ^ n := by
      rw [hy2n, mul_inv, inv_pow, inv_inv]
    rw [e]; exact T.mul_mem hy2inv (T.pow_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ hf) _)
  have hδ0' : algebraMap A (FractionRing A) δ ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hδ0
  have hgen : ∀ c ∈ (L : Set A), algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) δ)⁻¹ ∈ T := by
    intro c hc
    obtain ⟨o, ho⟩ := hdiv c hc
    have hf20 : (f2 : FractionRing A) ≠ 0 := by
      intro h0; apply hf2Q
      rw [show f2 = 0 from Subtype.ext h0]; exact Q.zero_mem
    have ho' : algebraMap A (FractionRing A) c * (f2 : FractionRing A) =
        algebraMap A (FractionRing A) δ * (o : FractionRing A) := by
      have := congrArg (fun z : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f => (z : FractionRing A)) ho
      simpa using this
    have e : algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) δ)⁻¹ =
        (o : FractionRing A) * (f2 : FractionRing A)⁻¹ := by
      field_simp; linear_combination ho'
    rw [e]; exact T.mul_mem (hO₁T o.2) hf2inv
  refine ⟨δ, hL ▸ Ideal.subset_span hδL, hδ0, ⟨y2, hy2⟩, hy2P, hy20, fun c hc => ?_⟩
  rw [← hL] at hc
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.dividesAll_span (S := T.toSubring) (fun a => T.algebraMap_mem a) hgen c hc

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

variable {La Ls Lb Le : List A} {N i₁ l₁ : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.exists_ratio_chart_at_prime {e : ℕ} {𝔞 𝔟 Sj 𝔧 : Ideal A} {r d : ℕ}
    {𝔡 : Fin r → Ideal A} (L𝔡 : Fin r → Finset A)
    (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (hLb : Ideal.span {x | x ∈ Lb} = 𝔟) (hLe : Ideal.span {x | x ∈ Le} = Sj ^ e)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) (hl₁ : l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length)
    (hbicl : (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * Sj))
    (hebicl : ((𝔞 ^ N * Sj ^ e : Ideal A) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟)
    (h𝔧 : 𝔟 = 𝔞 * 𝔧) (hL𝔡 : ∀ D, Ideal.span (L𝔡 D : Set A) = 𝔡 D) (hPr : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 (𝔡 D))
    (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)) [hP : P.IsPrime] :
    ∃ (F : FractionRing A) (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁), (⟨F, hF⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∉ P ∧ F ≠ 0 ∧
      ∃ (bP : A) (δ : Fin r → A) (φ : FractionRing A),
        bP ∈ 𝔟 ∧ bP ≠ 0 ∧ (∀ D, δ D ∈ 𝔡 D ∧ δ D ≠ 0) ∧
        φ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ ∧ φ ≠ 0 ∧
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F = _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ) φ ∧
        (∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∧
        (∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∧
        ((∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
            algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈
              _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∨
          ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1) := by
  classical
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have ha' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 _ hm.1)
  have hs' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hs0 _ hm.2)
  have haI : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ 𝔞 := hLa ▸ Ideal.subset_span hm.1
  have hO₂icl : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) x → x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral
  have hA : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
    rw [← hLa]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_first ha0 hs0 hi₁
  have hLe' : ∀ e' ∈ Le, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ N * e' ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ Lb}) := by
    intro e' he'
    rw [hLb]
    exact hebicl (Ideal.mul_mem_mul (Ideal.pow_mem_pow haI N) (hLe ▸ Ideal.subset_span he'))
  obtain ⟨x, hx0, hxb, hprime, htype⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.exists_blowup_generator_of_secondBlowupChart ha0 hs0 hb0 he0 hi₁ hl₁ hLe'
  obtain ⟨bP, hbPL, hf1m, hf1P⟩ := hprime P
  have hbP0 : algebraMap A (FractionRing A) bP ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hb0 bP hbPL)
  have hbPI : bP ∈ 𝔟 := hLb ▸ Ideal.subset_span hbPL
  have hf10 : algebraMap A (FractionRing A) bP * x⁻¹ ≠ 0 := mul_ne_zero hbP0 (inv_ne_zero hx0)
  have h𝔟1 : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (algebraMap A (FractionRing A) bP * x⁻¹) := by
    intro c hc
    have e : algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ =
        (algebraMap A (FractionRing A) c * x⁻¹) * (algebraMap A (FractionRing A) bP * x⁻¹)⁻¹ := by
      field_simp
    rw [e]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (hxb c (hLb ▸ hc))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
  choose δ hδ hδ0 y hyP hy0 hδdiv using fun D =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.exists_generator_of_principal_after_blowup hO₂icl hf1m hf10 hf1P (hPr D) hbPI hbP0 h𝔟1 (L𝔡 D) (hL𝔡 D)
  obtain ⟨f1, hf1⟩ : ∃ f1, f1 = algebraMap A (FractionRing A) bP * x⁻¹ := ⟨_, rfl⟩
  rw [← hf1] at hf1m hf10 h𝔟1 hδdiv
  have hf1P' : (⟨f1, hf1m⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∉ P := by subst hf1; exact hf1P
  obtain ⟨f0, hf0⟩ : ∃ f0 : FractionRing A, f0 = f1 * ∏ D, (y D : FractionRing A) := ⟨_, rfl⟩
  have hprodm : (∏ D, (y D : FractionRing A)) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ :=
    Subalgebra.prod_mem _ fun D _ => (y D).2
  have hf0m : f0 ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := hf0 ▸ Subalgebra.mul_mem _ hf1m hprodm
  have hf0P : (⟨f0, hf0m⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∉ P := by
    have e : (⟨f0, hf0m⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = ⟨f1, hf1m⟩ * ∏ D, y D := Subtype.ext (by simp [hf0])
    rw [e]
    intro hmem
    rcases hP.mem_or_mem hmem with h | h
    · exact hf1P' h
    · obtain ⟨D, -, hD⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h
      exact hyP D hD
  have hf0ne : f0 ≠ 0 := hf0 ▸ mul_ne_zero hf10 (Finset.prod_ne_zero_iff.2 fun D _ => hy0 D)
  have hT0icl : ∀ z, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0) z → z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hO₂icl hf0m hf0ne
  have hO₂T0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _
  have hyT0 : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (f1 * y D) ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 := by
    intro D
    have e : f0 = (f1 * y D) * ∏ D' ∈ Finset.univ.erase D, (y D' : FractionRing A) := by
      rw [hf0, mul_assoc, Finset.mul_prod_erase _ (fun D' => (y D' : FractionRing A)) (Finset.mem_univ D)]
    have hw : (∏ D' ∈ Finset.univ.erase D, (y D' : FractionRing A)) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ :=
      Subalgebra.prod_mem _ fun D' _ => (y D').2
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.adjoinInv_le_adjoinInv_mul hw (e ▸ hf0ne)
    rwa [← e] at this
  have hf1T0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f1 ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 :=
    hf0 ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.adjoinInv_le_adjoinInv_mul hprodm (hf0 ▸ hf0ne)
  have h𝔟0 : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 := fun c hc => hf1T0 (h𝔟1 c hc)
  have h𝔡0 : ∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 := fun D c hc => hyT0 D (hδdiv D c hc)
  have hsI : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ∈ Sj := hLs ▸ Ideal.subset_span hm.2
  have hS : ∀ c ∈ Sj, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := by
    rw [← hLs]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_second ha0 hs0 hi₁
  have hrsT0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioSet_subset (d := d) (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0) hbP0 hs' h𝔟0
    (fun c hc => hO₂T0 (hS c hc)) (fun c hc => hO₂T0 (hA c hc)) h𝔡0
  have hOfT0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le hT0icl hrsT0 (fun _ h => absurd h (Set.notMem_empty _))
  have hOficl := _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.mem_ratioChart_of_isIntegral (𝔞 := 𝔞) (𝔟 := 𝔟) (Sj := Sj) (𝔡 := 𝔡) (d := d) (bP := bP) (s := (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)
    (a := (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1) (δ := δ)
  have hbOf : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ := by
    intro c hc
    have hmem : algebraMap A (FractionRing A) (c * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) /
        algebraMap A (FractionRing A) (bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 (bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2
          ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) δ :=
      Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by rw [pow_one, pow_one]; exact Ideal.mul_mem_mul hc hsI, rfl⟩)))
    have e : algebraMap A (FractionRing A) (c * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) /
        algebraMap A (FractionRing A) (bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) =
        algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ := by
      rw [map_mul, map_mul]; field_simp
    rw [← e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioSet_subset_ratioChart hmem
  have hSOf : ∀ c ∈ Sj, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ := by
    intro c hc
    have hmem : algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 (bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2
          ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) δ :=
      Or.inl (Or.inl (Or.inr ⟨c, hc, rfl⟩))
    rw [← div_eq_mul_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioSet_subset_ratioChart hmem
  obtain ⟨j0, hj0, haj0, hPU1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.exists_mem_isUnitAtPrime_ratio hf1m hf10 hf1P' h𝔧 haI ha' hbPI hbP0 hA h𝔟1
  have hz1Of := hbOf _ haj0
  have hz1ne := hPU1.ne_zero
  obtain ⟨z2, hz2Of, hPU2, hgT, hout⟩ : ∃ z2 : FractionRing A,
      z2 ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.IsUnitAtPrime P z2 ∧
      (∀ T : Subalgebra A (FractionRing A), (∀ z, IsIntegral T z → z ∈ T) →
        _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ ≤ T → z2⁻¹ ∈ T →
        (∀ c ∈ Ideal.span {x | x ∈ La},
          algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈ T) →
        (∀ c ∈ Ideal.span {x | x ∈ Ls},
          algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈ T) →
        ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁, y * ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1)⁻¹ ∈ T) ∧
      ((∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
          algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∨
        ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1) := by
    rcases htype with ⟨b0, hb0L, hg1, hxeq⟩ | ⟨e0, he0L, hg1, -⟩
    · have hb0' : algebraMap A (FractionRing A) b0 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hb0 b0 hb0L)
      have hf1eq : f1 = algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ := by
        rw [hf1, hxeq]
      refine ⟨algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) bP)⁻¹,
        hbOf b0 (hLb ▸ Ideal.subset_span hb0L),
        ⟨1, ⟨f1, hf1m⟩, (Ideal.ne_top_iff_one P).1 hP.ne_top, hf1P', ?_⟩,
        fun T hT hOfT hz2inv _ _ => ?_, Or.inl ⟨b0, hb0L, hg1, hf1eq ▸ hf1m⟩⟩
      · show algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) bP)⁻¹ * f1 = 1
        rw [hf1eq]; field_simp
      · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generators_div_mem_of_first_type hT hs0 ha0 hi₁ hg1 hbP0 (fun c hc => hOfT (hbOf c (hLb ▸ hc))) ?_ hLe'
        have e : algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ =
            (algebraMap A (FractionRing A) b0 * (algebraMap A (FractionRing A) bP)⁻¹)⁻¹ := by
          rw [mul_inv, inv_inv, mul_comm]
        rw [e]; exact hz2inv
    · have einv := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.inv_mem_secondBlowupChart_of_second_type ha0 hs0 he0 hi₁ he0L hg1 hLe' (hLs ▸ hLe)
      have he0' : algebraMap A (FractionRing A) e0 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (he0 e0 he0L)
      refine ⟨algebraMap A (FractionRing A) e0, Subalgebra.algebraMap_mem _ e0,
        ⟨1, ⟨_, einv⟩, (Ideal.ne_top_iff_one P).1 hP.ne_top, ?_, ?_⟩,
        fun T hT hOfT hz2inv haT hsT => ?_, Or.inr ⟨e0, he0L, hg1⟩⟩
      · intro hmem
        have e1 : (⟨algebraMap A (FractionRing A) e0, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart e0⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) * ⟨_, einv⟩ = 1 :=
          Subtype.ext (mul_inv_cancel₀ he0')
        exact (Ideal.ne_top_iff_one P).1 hP.ne_top (e1 ▸ P.mul_mem_left _ hmem)
      · show algebraMap A (FractionRing A) e0 * (algebraMap A (FractionRing A) e0)⁻¹ = 1
        exact mul_inv_cancel₀ he0'
      · have hbPicl : bP ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}) := by
          rw [hLa, hLs]; exact hbicl hbPI
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.generators_div_mem_of_second_type hg1 hz2inv hbP0 (fun c hc => hOfT (hbOf c (hLb ▸ hc))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_firstGenerator_mem_of_mem_integralClosure hT haT hsT hbPicl)
  have hz2ne := hPU2.ne_zero
  have hPU0 := hPU1.mul hPU2
  have hs0ne := hPU0.ne_zero
  have hs0Of : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹ * z2 ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ :=
    Subalgebra.mul_mem _ hz1Of hz2Of
  have hTicl := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hOficl hs0Of hs0ne
  have hOfT := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ)
    (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹ * z2)
  have hz1inv := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem hz2ne (hOfT hz2Of) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
  have hz2inv : z2⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ)
      (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹ * z2) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem hz1ne (hOfT hz1Of) (by rw [mul_comm z2]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
  have hj0' : algebraMap A (FractionRing A) j0 ≠ 0 := by
    intro h0; apply hz1ne; rw [map_mul, h0, mul_zero, zero_mul]
  have haT : ∀ c ∈ Ideal.span {x | x ∈ La},
      algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ)
        (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹ * z2) := by
    intro c hc
    rw [hLa] at hc
    have hcj : c * j0 ∈ 𝔟 := h𝔧 ▸ Ideal.mul_mem_mul hc hj0
    have e : algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ =
        (algebraMap A (FractionRing A) (c * j0) * (algebraMap A (FractionRing A) bP)⁻¹) *
          (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹)⁻¹ := by
      rw [map_mul, map_mul]; field_simp
    rw [e]; exact Subalgebra.mul_mem _ (hOfT (hbOf _ hcj)) hz1inv
  have hsT : ∀ c ∈ Ideal.span {x | x ∈ Ls},
      algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ)
        (algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹ * z2) :=
    fun c hc => hOfT (hSOf c (hLs ▸ hc))
  have hO₂T := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart_le hTicl hi₁ haT hsT (hgT _ hTicl hOfT hz2inv haT hsT)
  set s0 := algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 * j0) * (algebraMap A (FractionRing A) bP)⁻¹ * z2
    with hs0def
  obtain ⟨u, huO, n, hun⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hf0m hf0ne).1 (hOfT0 hs0Of)
  have hu : s0 * f0 ^ n = u := by
    rw [hun, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf0ne), mul_one]
  obtain ⟨v, hvOf, m, hvm⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hs0Of hs0ne).1 (hO₂T hf0m)
  have hv : f0 * s0 ^ m = v := by
    rw [hvm, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0ne), mul_one]
  have hmatch := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_eq_of_mutual (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ) f0 u s0 v n m hf0ne hs0ne
    hf0m huO hs0Of hvOf hu hv hOfT0 hO₂T
  have huP : (⟨u, huO⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∉ P := by
    obtain ⟨o1, o2, h1, h2, heq⟩ := hPU0
    intro hmem
    have e : (⟨u, huO⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) * o2 = o1 * ⟨f0, hf0m⟩ ^ n := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      rw [← hu, ← heq]; ring
    have := P.mul_mem_right o2 hmem
    rw [e] at this
    rcases hP.mem_or_mem this with h | h
    · exact h1 h
    · exact hf0P (hP.mem_of_pow_mem n h)
  have hu0 : u ≠ 0 := by
    intro h0; apply huP
    rw [show (⟨u, huO⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = 0 from Subtype.ext h0]; exact P.zero_mem
  have hFm : f0 * u ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := Subalgebra.mul_mem _ hf0m huO
  have hFP : (⟨f0 * u, hFm⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∉ P := by
    have e : (⟨f0 * u, hFm⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) = ⟨f0, hf0m⟩ * ⟨u, huO⟩ := rfl
    rw [e]; intro hmem
    rcases hP.mem_or_mem hmem with h | h
    · exact hf0P h
    · exact huP h
  have hF0 : f0 * u ≠ 0 := mul_ne_zero hf0ne hu0
  have hT0F : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) f0 ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (f0 * u) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.adjoinInv_le_adjoinInv_mul huO hF0
  refine ⟨f0 * u, hFm, hFP, hF0, bP, δ, s0 * v, hbPI, hb0 bP hbPL, fun D => ⟨hδ D, hδ0 D⟩,
    Subalgebra.mul_mem _ hs0Of hvOf, mul_ne_zero hs0ne (hv ▸ mul_ne_zero hf0ne (pow_ne_zero _ hs0ne)), hmatch,
    fun c hc => hT0F (h𝔟0 c hc), fun D c hc => hT0F (h𝔡0 D c hc), ?_⟩
  rcases hout with ⟨b0, hb0L, hg1, hb0m⟩ | h
  · exact Or.inl ⟨b0, hb0L, hg1, hT0F (hO₂T0 hb0m)⟩
  · exact Or.inr h

end

end Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.RatioSetCharts

import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Desingularization.LocalUniformization.ResolutionBasic
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RegularChartData

theorem exists_eq_unit_mul_prod_pow_of_mul_eq {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {r : ℕ} (x : Fin r → R)
    (hx0 : ∀ i, x i ≠ 0) (hxu : ∀ i, ¬ IsUnit (x i)) (hpr : ∀ i, (Ideal.span ({x i} : Set R)).IsPrime)
    (f q : R) (u : Rˣ) (n : Fin r → ℕ) (hf : f ≠ 0) (h : f * q = u * ∏ i, x i ^ n i) :
    ∃ (e : Fin r → ℕ) (c : Rˣ), f = c * ∏ i, x i ^ e i := by
  obtain ⟨e, h', he, hh⟩ := Desingularization.LogResolution.RegularSystemMonomials.exists_eq_prod_pow_mul_of_forall_not_dvd x hxu f hf
  suffices hu : IsUnit h' by
    obtain ⟨c, rfl⟩ := hu
    exact ⟨e, c, by rw [he, mul_comm]⟩
  by_contra hnu
  have hne : Ideal.span ({h'} : Set R) ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hPp : P.IsPrime := hP.isPrime
  have hhP : h' ∈ P := hP.1.2 (Ideal.mem_span_singleton_self h')
  have hfP : f ∈ P := he ▸ P.mul_mem_left _ hhP
  have h1 : (u : R) * ∏ i, x i ^ n i ∈ P := h ▸ P.mul_mem_right q hfP
  have h2 : ∏ i, x i ^ n i ∈ P := by
    rcases hPp.mem_or_mem h1 with h3 | h3
    · exact absurd (P.eq_top_of_isUnit_mem h3 u.isUnit) hPp.ne_top
    · exact h3
  obtain ⟨i, -, hiP⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp h2
  have hxi : x i ∈ P := hPp.mem_of_pow_mem _ hiP
  have := hpr i
  have hle : Ideal.span ({x i} : Set R) ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hxi
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have hzh : 1 ≤ (Ideal.span ({x i} : Set R)).height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hx0 i))
  have heq : Ideal.span ({x i} : Set R) = P := Ideal.eq_of_le_of_height_le _ hle (hPh.trans hzh)
  exact hh i (Ideal.mem_span_singleton.mp (heq ▸ hhP))

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

def IsRegularChartData (R : Subalgebra k K) {r : ℕ} (x : Fin r → R) : Prop :=
  (∃ (c : ℕ) (y : Fin c → R), Desingularization.IsRegularLocalModel v R (Fin.append x y)) ∧ Desingularization.MultiplicativelyIndependentValues v (fun i => (x i : K))

variable {v}
variable {R : Subalgebra k K} {r : ℕ} {x : Fin r → R}

theorem IsRegularChartData.valuation_le_one (h : IsRegularChartData v R x) (f : R) : v (f : K) ≤ 1 := by
  obtain ⟨⟨c, y, _, -, -, h1, -⟩, -⟩ := h
  exact h1 f

theorem IsRegularChartData.isUnit_of_valuation_eq_one (h : IsRegularChartData v R x) (f : R) (hf : v (f : K) = 1) : IsUnit f := by
  obtain ⟨⟨c, y, hreg, -, -, -, h1, -⟩, -⟩ := h
  have := (h1 f).not.2 (by rw [hf]; exact lt_irrefl _)
  by_contra hu
  exact this ((IsLocalRing.mem_maximalIdeal _).2 hu)

theorem inv_coe_unit_eq_coe_inv (u : Rˣ) : ((u : R) : K)⁻¹ = (((u⁻¹ : Rˣ) : R) : K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  show ((((u⁻¹ : Rˣ) : R) * (u : R) : R) : K) = 1
  rw [Units.inv_mul]; rfl

theorem IsRegularChartData.div_mem_of_valuation_eq_one (h : IsRegularChartData v R x) {g f : K} (hg : g ∈ R) (hf : f ∈ R) (hv : v f = 1) : g / f ∈ R := by
  obtain ⟨u, hu⟩ := h.isUnit_of_valuation_eq_one ⟨f, hf⟩ hv
  have hf' : f = ((u : R) : K) := by rw [hu]
  rw [div_eq_mul_inv, hf', inv_coe_unit_eq_coe_inv]
  exact R.mul_mem hg (u⁻¹ : Rˣ).1.2

theorem IsRegularChartData.valuation_unit (h : IsRegularChartData v R x) (u : Rˣ) : v ((u : R) : K) = 1 := by
  have h1 := h.valuation_le_one (u : R)
  have h2 := h.valuation_le_one ((u⁻¹ : Rˣ) : R)
  have h3 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
    show (((u : R) * ((u⁻¹ : Rˣ) : R) : R) : K) = 1
    rw [Units.mul_inv]; rfl
  have h4 : v ((u : R) : K) * v (((u⁻¹ : Rˣ) : R) : K) = 1 := by rw [← map_mul, h3, map_one]
  by_contra hne
  have hlt : v ((u : R) : K) < 1 := lt_of_le_of_ne h1 hne
  have h5 : v ((u : R) : K) * v (((u⁻¹ : Rˣ) : R) : K) ≤ v ((u : R) : K) * 1 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [h4, mul_one] at h5
  exact absurd (lt_of_le_of_lt h5 hlt) (lt_irrefl _)

theorem IsRegularChartData.coord_ne_zero (h : IsRegularChartData v R x) (i : Fin r) : (x i : K) ≠ 0 := h.2.1 i

theorem IsRegularChartData.isDomain_and_coord_span_isPrime (h : IsRegularChartData v R x) : IsDomain R ∧ IsNoetherianRing R ∧ (∀ i, x i ≠ 0) ∧ (∀ i, ¬ IsUnit (x i)) ∧
    ∀ i, (Ideal.span ({x i} : Set R)).IsPrime := by
  obtain ⟨⟨c, y, hreg, -, -, -, -, hz, hdim⟩, hI⟩ := h
  have hD : IsDomain R := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain R
  have hzm : ∀ j, Fin.append x y j ∈ IsLocalRing.maximalIdeal R := fun j => hz ▸ Ideal.subset_span ⟨j, rfl⟩
  have hli := Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal (Fin.append x y) hz (by rw [hdim]) hzm
  have hpr := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton (Fin.append x y) hzm hli
  refine ⟨hD, inferInstance, fun i h0 => hI.1 i (by simp [h0]), fun i => ?_, fun i => ?_⟩
  · have := hzm (Fin.castAdd c i)
    rw [Fin.append_left] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 this
  · have := hpr (Fin.castAdd c i)
    rwa [Fin.append_left] at this

theorem IsRegularChartData.valuation_coord_ne_zero (h : IsRegularChartData v R x) (i : Fin r) : v (x i : K) ≠ 0 := (map_ne_zero v).2 (h.coord_ne_zero i)

theorem IsRegularChartData.valuation_unit_mul_prod_pow (h : IsRegularChartData v R x) (e : Rˣ) (a : Fin r → ℤ) :
    v (((e : R) : K) * ∏ i, ((x i : R) : K) ^ a i) = ∏ i, v ((x i : R) : K) ^ a i := by
  rw [map_mul, h.valuation_unit, one_mul, map_prod]
  simp only [map_zpow₀]

theorem IsRegularChartData.exponents_eq_of_prod_valuation_pow_eq (h : IsRegularChartData v R x) {a b : Fin r → ℤ}
    (hab : ∏ i, v ((x i : R) : K) ^ a i = ∏ i, v ((x i : R) : K) ^ b i) : a = b := by
  have h1 : ∏ i, v ((x i : R) : K) ^ (a - b) i = 1 := by
    simp only [Pi.sub_apply]
    rw [Finset.prod_congr rfl (fun i _ => zpow_sub₀ (h.valuation_coord_ne_zero i) (a i) (b i)), Finset.prod_div_distrib, hab,
      div_self]
    exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h.valuation_coord_ne_zero i)
  exact sub_eq_zero.1 (h.2.2 _ h1)

theorem coe_unit_ne_zero (u : Rˣ) : ((u : R) : K) ≠ 0 := by
  intro h0
  have h3 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
    show (((u : R) * ((u⁻¹ : Rˣ) : R) : R) : K) = 1
    rw [Units.mul_inv]; rfl
  rw [h0, zero_mul] at h3; exact zero_ne_one h3

theorem IsRegularChartData.ne_zero_of_isUnitTimesMonomial (h : IsRegularChartData v R x) {f : K} (hf : Desingularization.IsUnitTimesMonomial R x f) : f ≠ 0 := by
  obtain ⟨e, a, rfl⟩ := hf
  exact mul_ne_zero (coe_unit_ne_zero e) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h.coord_ne_zero i))

theorem IsRegularChartData.isUnitTimesMonomial_mul (h : IsRegularChartData v R x) {f g : K} (hf : Desingularization.IsUnitTimesMonomial R x f) (hg : Desingularization.IsUnitTimesMonomial R x g) :
    Desingularization.IsUnitTimesMonomial R x (f * g) := by
  obtain ⟨e, a, rfl⟩ := hf
  obtain ⟨e', b, rfl⟩ := hg
  refine ⟨e * e', a + b, ?_⟩
  simp only [Pi.add_apply, Units.val_mul, Subalgebra.coe_mul]
  rw [Finset.prod_congr rfl (fun i _ => zpow_add₀ (h.coord_ne_zero i) (a i) (b i)), Finset.prod_mul_distrib]
  ring

theorem IsRegularChartData.isUnitTimesMonomial_div (h : IsRegularChartData v R x) {f g : K} (hf : Desingularization.IsUnitTimesMonomial R x f) (hg : Desingularization.IsUnitTimesMonomial R x g) :
    Desingularization.IsUnitTimesMonomial R x (f / g) := by
  obtain ⟨e, a, rfl⟩ := hf
  obtain ⟨e', b, rfl⟩ := hg
  refine ⟨e * e'⁻¹, a - b, ?_⟩
  simp only [Pi.sub_apply, Units.val_mul, Subalgebra.coe_mul]
  rw [Finset.prod_congr rfl (fun i _ => zpow_sub₀ (h.coord_ne_zero i) (a i) (b i)), Finset.prod_div_distrib,
    ← inv_coe_unit_eq_coe_inv]
  have := coe_unit_ne_zero e'
  have : ∏ i, ((x i : R) : K) ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h.coord_ne_zero i)
  field_simp

theorem IsRegularChartData.isUnitTimesMonomial_pow (h : IsRegularChartData v R x) {f : K} (hf : Desingularization.IsUnitTimesMonomial R x f) (n : ℕ) : Desingularization.IsUnitTimesMonomial R x (f ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih => rw [pow_succ]; exact h.isUnitTimesMonomial_mul ih hf

theorem IsRegularChartData.isUnitTimesMonomial_prod (h : IsRegularChartData v R x) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, Desingularization.IsUnitTimesMonomial R x (f i)) :
    Desingularization.IsUnitTimesMonomial R x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact h.isUnitTimesMonomial_mul (hf j (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsRegularChartData.isUnitTimesMonomial_of_mul_eq (h : IsRegularChartData v R x) {f g ψ : K} (hf : f ∈ R) (hg : g ∈ R) (hf0 : f ≠ 0)
    (hψ : Desingularization.IsUnitTimesMonomial R x ψ) (hfg : f * g = ψ) : Desingularization.IsUnitTimesMonomial R x f := by
  obtain ⟨e, a, hea⟩ := hψ
  have key : ψ * ∏ i, ((x i : R) : K) ^ (-a i).toNat = ((e : R) : K) * ∏ i, ((x i : R) : K) ^ (a i).toNat := by
    rw [hea, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h.coord_ne_zero i)]
    congr 1
    omega
  obtain ⟨hD, hN, hx0, hxu, hpr⟩ := h.isDomain_and_coord_span_isPrime
  have hR : (⟨f, hf⟩ : R) * (⟨g, hg⟩ * ∏ i, x i ^ (-a i).toNat) = e * ∏ i, x i ^ (a i).toNat := by
    apply Subtype.ext
    push_cast
    rw [← mul_assoc, hfg, key]
  have hf0' : (⟨f, hf⟩ : R) ≠ 0 := fun h0 => hf0 (congrArg Subtype.val h0)
  obtain ⟨e', c, hc⟩ := exists_eq_unit_mul_prod_pow_of_mul_eq x hx0 hxu hpr _ _ e _ hf0' hR
  refine ⟨c, fun i => (e' i : ℤ), ?_⟩
  have := congrArg Subtype.val hc
  push_cast at this
  rw [this]
  simp only [zpow_natCast]

theorem IsRegularChartData.div_mem_of_valuation_le_one (h : IsRegularChartData v R x) {a m : K} (hm0 : m ≠ 0) (ha : a = 0 ∨ Desingularization.IsUnitTimesMonomial R x a)
    (hm : Desingularization.IsUnitTimesMonomial R x m) (hs : a + m = 0 ∨ Desingularization.IsUnitTimesMonomial R x (a + m)) (hv : v (a / m) ≤ 1) : a / m ∈ R := by
  rcases ha with rfl | ha
  · rw [zero_div]; exact R.zero_mem
  rcases hs with hs | hs
  · rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self hm0]; exact R.neg_mem R.one_mem
  obtain ⟨u, α, hα⟩ := ha
  obtain ⟨u', β, hβ⟩ := hm
  obtain ⟨u'', γ, hγ⟩ := hs
  have hX : ∀ c : Fin r → ℤ, ∏ i, ((x i : R) : K) ^ c i ≠ 0 := fun c =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h.coord_ne_zero i)
  have hvm : v m ≠ 0 := (map_ne_zero v).2 hm0
  have hle : v a ≤ v m := by
    rw [map_div₀] at hv
    exact (div_le_one₀ (pos_iff_ne_zero.2 hvm)).1 hv
  by_cases hαβ : α = β
  · subst hαβ
    rw [hα, hβ, mul_div_mul_right _ _ (hX α), div_eq_mul_inv, inv_coe_unit_eq_coe_inv]
    exact R.mul_mem (u : R).2 (u'⁻¹ : Rˣ).1.2
  · have hne : v a ≠ v m := by
      intro he
      rw [hα, hβ, h.valuation_unit_mul_prod_pow, h.valuation_unit_mul_prod_pow] at he
      exact hαβ (h.exponents_eq_of_prod_valuation_pow_eq he)
    have hlt : v a < v m := lt_of_le_of_ne hle hne
    have hsum : v (a + m) = v m := Valuation.map_add_eq_of_lt_right v hlt
    rw [hγ, hβ, h.valuation_unit_mul_prod_pow, h.valuation_unit_mul_prod_pow] at hsum
    have hγβ := h.exponents_eq_of_prod_valuation_pow_eq hsum
    subst hγβ
    have ha' : a = (((u'' : R) : K) - ((u' : R) : K)) * ∏ i, ((x i : R) : K) ^ γ i := by
      rw [sub_mul, ← hγ, ← hβ]; ring
    rw [ha', hβ, mul_div_mul_right _ _ (hX γ), div_eq_mul_inv, inv_coe_unit_eq_coe_inv]
    exact R.mul_mem (R.sub_mem (u'' : R).2 (u' : R).2) (u'⁻¹ : Rˣ).1.2

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RegularChartData

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RegularChartData

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

theorem monomialChartUniformization_of_exists_chart (A₀ : Subalgebra k K) (hfg : A₀.FG) (hfr : ∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b)
    (H : ∀ ψ ∈ A₀, ψ ≠ 0 → ∃ (R : Subalgebra k K) (x : Fin (Desingularization.rationalRank v) → R),
      Desingularization.IsValuationChart v R x ∧ A₀ ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra v A₀ R x ∧ Desingularization.IsUnitTimesMonomial R x ψ) : Desingularization.MonomialChartUniformization k v := by
  classical
  intro A hA hAfr hAv Ψ hΨ0
  obtain ⟨GA, hGA⟩ := hA
  obtain ⟨G0, hG0⟩ := hfg
  choose nu hnu de hde hnd using hfr
  have hAfr' : ∀ t : K, ∃ c ∈ A, ∃ d ∈ A, d ≠ 0 ∧ t = c / d := by
    intro t
    obtain ⟨c, d, hd, e⟩ := IsFractionRing.div_surjective (A := A) t
    refine ⟨c, c.2, d, d.2, fun h0 => nonZeroDivisors.ne_zero hd (Subtype.ext h0), e.symm⟩
  choose cA hcA dA hdA hdA0 htA using hAfr'
  set S : Finset K := GA ∪ Ψ ∪ G0.image dA with hS
  let pieces : K → Finset K := fun f => {nu f, de f, nu f + de f}
  set L : Finset K := (S.biUnion pieces).filter (· ≠ 0) with hL
  have hLA : ∀ f ∈ L, f ∈ A₀ := by
    intro f hf
    simp only [hL, Finset.mem_filter, Finset.mem_biUnion, pieces, Finset.mem_insert,
      Finset.mem_singleton] at hf
    obtain ⟨⟨g, -, hg⟩, -⟩ := hf
    rcases hg with rfl | rfl | rfl
    · exact hnu g
    · exact hde g
    · exact A₀.add_mem (hnu g) (hde g)
  have hψb : (∏ f ∈ L, f) ∈ A₀ := Subalgebra.prod_mem _ hLA
  have hψb0 : (∏ f ∈ L, f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => (Finset.mem_filter.1 hf).2
  obtain ⟨R, x, hch, hA₀R, hDen, hmono⟩ := H _ hψb hψb0
  have hC : IsRegularChartData v R x := ⟨hch.1, hch.2.1⟩
  have hML : ∀ f ∈ L, Desingularization.IsUnitTimesMonomial R x f := fun f hf =>
    hC.isUnitTimesMonomial_of_mul_eq (hA₀R (hLA f hf))
      (hA₀R (Subalgebra.prod_mem _ fun g hg => hLA g (Finset.mem_of_mem_erase hg)))
      (Finset.mem_filter.1 hf).2 hmono (by simpa using Finset.mul_prod_erase L (fun g => g) hf)
  have hMZ : ∀ f ∈ S, ∀ g ∈ pieces f, g = 0 ∨ Desingularization.IsUnitTimesMonomial R x g := by
    intro f hf g hg
    by_cases h0 : g = 0
    · exact Or.inl h0
    · exact Or.inr (hML g (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨f, hf, hg⟩, h0⟩))
  have hSm : ∀ f ∈ S, f ≠ 0 → Desingularization.IsUnitTimesMonomial R x f := by
    intro f hf hf0
    have hn0 : nu f ≠ 0 := fun h => hf0 (by rw [hnd f, h, zero_div])
    have hd0 : de f ≠ 0 := fun h => hf0 (by rw [hnd f, h, div_zero])
    have h1 := (hMZ f hf (nu f) (by simp [pieces])).resolve_left hn0
    have h2 := (hMZ f hf (de f) (by simp [pieces])).resolve_left hd0
    rw [hnd f]; exact hC.isUnitTimesMonomial_div h1 h2
  have hSR : ∀ f ∈ S, v f ≤ 1 → f ∈ R := by
    intro f hf hv
    by_cases hf0 : f = 0
    · rw [hf0]; exact R.zero_mem
    have hd0 : de f ≠ 0 := fun h => hf0 (by rw [hnd f, h, div_zero])
    have h2 := (hMZ f hf (de f) (by simp [pieces])).resolve_left hd0
    rw [hnd f] at hv ⊢
    exact hC.div_mem_of_valuation_le_one hd0 (hMZ f hf (nu f) (by simp [pieces])) h2
      (hMZ f hf _ (by simp [pieces])) hv
  have hAR : A ≤ R := by
    rw [← hGA, Algebra.adjoin_le_iff]
    intro g hg
    have hgA : g ∈ A := hGA ▸ Algebra.subset_adjoin hg
    exact hSR g (Finset.mem_union_left _ (Finset.mem_union_left _ hg)) (hAv g hgA)
  refine ⟨R, x, hch, hAR, ?_, fun ψ hψ =>
    ⟨hSm ψ (Finset.mem_union_left _ (Finset.mem_union_right _ hψ)) (fun h => hΨ0 (h ▸ hψ)),
      fun hv => hSR ψ (Finset.mem_union_left _ (Finset.mem_union_right _ hψ)) hv⟩⟩
  obtain ⟨s₀, b₀, hs₀, hb₀, hb₀m, hrest⟩ := hDen
  dsimp only at hrest
  obtain ⟨-, hR⟩ := hrest
  set B₀ := A₀ ⊔ Algebra.adjoin k ((fun a => a / b₀) '' (s₀ : Set K)) with hB₀
  set D : K := ∏ t ∈ G0, dA t with hDdef
  have hDA : D ∈ A := Subalgebra.prod_mem _ fun t _ => hdA t
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hdA0 t
  have hDm : Desingularization.IsUnitTimesMonomial R x D := hC.isUnitTimesMonomial_prod _ _ fun t ht =>
    hSm (dA t) (Finset.mem_union_right _ (Finset.mem_image_of_mem dA ht)) (hdA0 t)
  have hgen : ∀ t ∈ G0, t * D ∈ A := by
    intro t ht
    rw [hDdef, ← Finset.mul_prod_erase G0 dA ht, ← mul_assoc]
    have e := htA t
    rw [eq_div_iff (hdA0 t)] at e
    rw [e]
    exact A.mul_mem (hcA t) (Subalgebra.prod_mem _ fun _ _ => hdA _)
  have hAD : ∀ f ∈ A₀, ∃ N : ℕ, f * D ^ N ∈ A := by
    intro f hf
    rw [← hG0] at hf
    induction hf using Algebra.adjoin_induction with
    | mem t ht => exact ⟨1, by rw [pow_one]; exact hgen t ht⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem c⟩
    | add f g _ _ hf hg =>
      obtain ⟨N₁, h₁⟩ := hf
      obtain ⟨N₂, h₂⟩ := hg
      refine ⟨N₁ + N₂, ?_⟩
      have : (f + g) * D ^ (N₁ + N₂) = (f * D ^ N₁) * D ^ N₂ + (g * D ^ N₂) * D ^ N₁ := by ring
      rw [this]
      exact A.add_mem (A.mul_mem h₁ (A.pow_mem hDA _)) (A.mul_mem h₂ (A.pow_mem hDA _))
    | mul f g _ _ hf hg =>
      obtain ⟨N₁, h₁⟩ := hf
      obtain ⟨N₂, h₂⟩ := hg
      refine ⟨N₁ + N₂, ?_⟩
      have : (f * g) * D ^ (N₁ + N₂) = (f * D ^ N₁) * (g * D ^ N₂) := by ring
      rw [this]
      exact A.mul_mem h₁ h₂
  let Nf : K → ℕ := fun f => if h : ∃ N : ℕ, f * D ^ N ∈ A then h.choose else 0
  have hNf : ∀ f ∈ A₀, f * D ^ Nf f ∈ A := fun f hf => by
    simp only [Nf, dif_pos (hAD f hf)]; exact (hAD f hf).choose_spec
  set N := (insert b₀ s₀).sup Nf with hNdef
  have hN : ∀ f ∈ insert b₀ s₀, f * D ^ N ∈ A := by
    intro f hf
    have hfA₀ : f ∈ A₀ := by
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hb₀
      · exact hs₀ f hf
    have hle : Nf f ≤ N := Finset.le_sup hf
    rw [← Nat.add_sub_cancel' hle, pow_add, ← mul_assoc]
    exact A.mul_mem (hNf f hfA₀) (A.pow_mem hDA _)
  set b : K := b₀ * D ^ N * D with hbdef
  have hb0' : b₀ ≠ 0 := hC.ne_zero_of_isUnitTimesMonomial hb₀m
  have hbne : b ≠ 0 := mul_ne_zero (mul_ne_zero hb0' (pow_ne_zero _ hD0)) hD0
  have hbA : b ∈ A := A.mul_mem (hN b₀ (Finset.mem_insert_self _ _)) hDA
  have hbm : Desingularization.IsUnitTimesMonomial R x b := hC.isUnitTimesMonomial_mul (hC.isUnitTimesMonomial_mul hb₀m (hC.isUnitTimesMonomial_pow hDm N)) hDm
  set s : Finset K := s₀.image (fun σ => σ * D ^ N * D) ∪ G0.image (fun t => t * b) with hsdef
  have hsA : ∀ a ∈ s, a ∈ A := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 ha
      exact A.mul_mem (hN σ (Finset.mem_insert_of_mem hσ)) hDA
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
      have : t * b = (t * D) * (b₀ * D ^ N) := by rw [hbdef]; ring
      rw [this]
      exact A.mul_mem (hgen t ht) (hN b₀ (Finset.mem_insert_self _ _))
  have hB₀R : ∀ f ∈ B₀, f ∈ R := fun f hf =>
    (hR f).2 ⟨f, hf, 1, one_mem _, map_one v, (div_one f).symm⟩
  have hs1 : ∀ σ ∈ s₀, σ * D ^ N * D / b = σ / b₀ := by
    intro σ _
    rw [hbdef]
    field_simp
  have hs2 : ∀ t ∈ G0, t * b / b = t := fun t _ => mul_div_cancel_right₀ t hbne
  set B := A ⊔ Algebra.adjoin k ((fun a => a / b) '' (s : Set K)) with hBdef
  have hBR : B ≤ R := by
    refine sup_le hAR (Algebra.adjoin_le ?_)
    rintro _ ⟨a, ha, rfl⟩
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 ha
      show σ * D ^ N * D / b ∈ R
      rw [hs1 σ hσ]
      exact hB₀R _ ((le_sup_right : _ ≤ B₀) (Algebra.subset_adjoin ⟨σ, hσ, rfl⟩))
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
      show t * b / b ∈ R
      rw [hs2 t ht]
      exact hA₀R (hG0 ▸ Algebra.subset_adjoin ht)
  have hB₀B : B₀ ≤ B := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rw [← hG0]
      refine Algebra.adjoin_le fun t ht => ?_
      have := (le_sup_right : _ ≤ B) (Algebra.subset_adjoin ⟨t * b,
        Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)), hs2 t ht⟩)
      exact this
    · rintro _ ⟨σ, hσ, rfl⟩
      exact (le_sup_right : _ ≤ B) (Algebra.subset_adjoin ⟨σ * D ^ N * D,
        Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hσ)), hs1 σ hσ⟩)
  refine ⟨s, b, hsA, hbA, hbm, ?_⟩
  show (∀ f ∈ B, v f ≤ 1) ∧ ∀ f : K, f ∈ R ↔ ∃ g ∈ B, ∃ h ∈ B, v h = 1 ∧ f = g / h
  refine ⟨fun f hf => hC.valuation_le_one ⟨f, hBR hf⟩, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg, h, hh, hv, rfl⟩ := (hR f).1 hf
    exact ⟨g, hB₀B hg, h, hB₀B hh, hv, rfl⟩
  · rintro ⟨g, hg, h, hh, hv, rfl⟩
    exact hC.div_mem_of_valuation_eq_one (hBR hg) (hBR hh) hv

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RegularChartData

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RegularChartData

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem localUniformizationOfMonomialCharts : LocalUniformizationOfMonomialCharts p Ω w := by
  classical
  intro κ l T _ hl hT _ _ H
  set K := (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) with hK
  have hlK : l ≤ K := le_sup_left
  have hTK : T ∈ K := (le_sup_right : κ⟮T⟯ ≤ K) (IntermediateField.mem_adjoin_simple_self κ T)
  obtain ⟨A', hA'fg, hA'fr, hA'v⟩ := Desingularization.LocalUniformization.exists_fg_isFractionRing_subalgebra_le_one (Desingularization.restrict w l) hl
  let ι : l →ₐ[κ] K := IntermediateField.inclusion hlK
  set Al : Subalgebra κ K := A'.map ι with hAl
  obtain ⟨y0, hy00, hy01⟩ := hl.2.2
  have hy00' : w (y0 : Ω) ≠ 0 := hy00
  have hy01' : w (y0 : Ω) ≠ 1 := hy01
  have hy : ∃ y : l, w (y : Ω) ≠ 0 ∧ w (y : Ω) < 1 := by
    by_cases h : w (y0 : Ω) < 1
    · exact ⟨y0, hy00', h⟩
    · refine ⟨y0⁻¹, ?_, ?_⟩
      · rw [IntermediateField.coe_inv, map_inv₀]; exact inv_ne_zero hy00'
      · rw [IntermediateField.coe_inv, map_inv₀]
        exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hy01'))
  obtain ⟨y, hy0, hy1⟩ := hy
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  have hwT : w T ≠ 0 := (map_ne_zero w).2 hT0
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hwT)) hy1
  set TΩ : Ω := (y : Ω) ^ n * T with hTΩ
  have hTΩK : TΩ ∈ K := K.mul_mem (pow_mem (hlK y.2) n) hTK
  let T' : K := ⟨TΩ, hTΩK⟩
  have hwT' : w (T' : Ω) < 1 := by
    show w TΩ < 1
    rw [hTΩ, map_mul, map_pow]
    calc w (y : Ω) ^ n * w T < (w T)⁻¹ * w T := mul_lt_mul_of_pos_right hn (pos_iff_ne_zero.2 hwT)
      _ = 1 := inv_mul_cancel₀ hwT
  have hyn0 : (y : Ω) ^ n ≠ 0 := pow_ne_zero _ (fun h => hy0 (by rw [h, map_zero]))
  have heq : (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯ := by
    apply le_antisymm
    · exact sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 hTΩK)
    · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
      have h1 : TΩ ∈ (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) :=
        (le_sup_right : κ⟮(T' : Ω)⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self κ _)
      have h2 : (y : Ω) ^ n ∈ (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) :=
        (le_sup_left : l ≤ _) (pow_mem y.2 n)
      have h3 : T = TΩ / (y : Ω) ^ n := by rw [hTΩ]; field_simp
      rw [h3]; exact IntermediateField.div_mem _ h1 h2
  set A₀ : Subalgebra κ K := Al ⊔ Algebra.adjoin κ {T'} with hA₀
  have hAl1 : ∀ g ∈ Al, (g : Ω) ∈ l ∧ w g ≤ 1 := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hg
    exact ⟨a.2, hA'v a ha⟩
  have hAl2 : ∀ f ∈ l, ∃ a ∈ Al, ∃ b ∈ Al, f = (a : Ω) / b := by
    intro f hf
    obtain ⟨c, d, -, e⟩ := IsFractionRing.div_surjective (A := A') (⟨f, hf⟩ : l)
    refine ⟨ι c, Subalgebra.mem_map.2 ⟨_, c.2, rfl⟩, ι d, Subalgebra.mem_map.2 ⟨_, d.2, rfl⟩, ?_⟩
    have := congrArg (fun z : l => (z : Ω)) e
    simp only [IntermediateField.coe_div] at this
    rw [← this]
    rfl
  have hIsA0 : IsAdjoinModel w κ l T A₀ :=
    ⟨Al, T', hA'fg.map ι, hAl1, hAl2, hwT', heq, fun g => Iff.rfl⟩
  have hA₀fg : A₀.FG := (hA'fg.map ι).sup ⟨{T'}, by rw [Finset.coe_singleton]⟩
  let M : Subalgebra κ Ω := A₀.map K.val
  let F : Subfield Ω := Subfield.closure (M.toSubring : Set Ω)
  have hMSubF : ∀ z ∈ M, z ∈ F := fun z hz => Subfield.subset_closure hz
  let F' : IntermediateField κ Ω := F.toIntermediateField fun c => hMSubF _ (M.algebraMap_mem c)
  have hlF : l ≤ F' := by
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := hAl2 f hf
    have ha' : (a : Ω) ∈ M := Subalgebra.mem_map.2 ⟨_, (le_sup_left : Al ≤ A₀) ha, rfl⟩
    have hb' : (b : Ω) ∈ M := Subalgebra.mem_map.2 ⟨_, (le_sup_left : Al ≤ A₀) hb, rfl⟩
    exact F.div_mem (hMSubF _ ha') (hMSubF _ hb')
  have hTMemField : (T' : Ω) ∈ F' := by
    have : T' ∈ A₀ := (le_sup_right : Algebra.adjoin κ {T'} ≤ A₀) (Algebra.subset_adjoin rfl)
    exact hMSubF _ (Subalgebra.mem_map.2 ⟨_, this, rfl⟩)
  have hKF : K ≤ F' := by
    show l ⊔ κ⟮T⟯ ≤ F'
    rw [← heq]
    exact sup_le hlF (IntermediateField.adjoin_simple_le_iff.2 hTMemField)
  have hfr : ∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b := by
    intro f
    have hf : (f : Ω) ∈ F := hKF f.2
    rw [Subfield.mem_closure_iff, Subring.closure_eq] at hf
    obtain ⟨a', ha', b', hb', e⟩ := hf
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hb'
    refine ⟨a, ha, b, hb, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, ← e]
    rfl
  exact monomialChartUniformization_of_exists_chart (Desingularization.restrict w K) A₀ hA₀fg hfr (fun ψ hψ hψ0 => H A₀ hIsA0 ψ hψ hψ0)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

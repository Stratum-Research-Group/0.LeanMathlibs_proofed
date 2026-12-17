import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartCoordinateFactorization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinateChartEstimates
open NNReal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap (residueMap residueMap_eq_zero_iff residueMap_eq_zero_of_mem_span isUnit_of_residueMap_ne_zero)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem teichmuller_mem_span_of_v_le (V : PerfectCompleteValuation p O) {x y : O} (h : V.v x ≤ V.v y) :
    WittVector.teichmuller p x ∈ Ideal.span {WittVector.teichmuller p y} := by
  obtain ⟨z, rfl⟩ := V.dvd_of_le x y h
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem residueMap_eq_zero_of_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {c : O} (hc : V.v c < 1)
    {x : WittVector p O} (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    residueMap V x = 0 := by
  have hle : Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) ≤ RingHom.ker (residueMap V) := by
    rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, residueMap_eq_zero_iff, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero]
      exact hc
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.residueMap_eq_zero_of_mem_span V hξ (Ideal.mem_span_singleton_self _)
  exact hle hx

theorem isUnit_of_sub_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {c : O} (hc : V.v c < 1)
    {x x' : WittVector p O} (hx : IsUnit x)
    (h : x' - x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) : IsUnit x' := by
  apply isUnit_of_residueMap_ne_zero
  have h0 := residueMap_eq_zero_of_mem_span V hξ hc h
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  intro h1
  rw [residueMap_eq_zero_iff] at h1
  rcases hx with ⟨u, rfl⟩
  have h2 : V.v (WittVector.constantCoeff (u : WittVector p O)) * V.v (WittVector.constantCoeff
      ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  exact lt_irrefl _ (lt_of_le_of_lt (h2.symm.le.trans (mul_le_of_le_one_right bot_le (V.le_one _))) h1)

theorem sub_mem_span_teichmuller_chartDistance_of_isNear (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {n : ℕ} {S : Type u} [CommRing S]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O) (τ τ' : Fin n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ')
    (hN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) :
    ∃ c : O, V.v c = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' ∧
      ∀ s, j' s - j s ∈ Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) := by
  obtain ⟨J, hJ⟩ := (ChartDistanceBallPoints.existsUniqueFormalExpansionMap (p := p) (O := O) n S C j).1
  obtain ⟨ε, ψ, hψ, hspan, hmod⟩ := ChartDistanceBallPoints.ballPointSurjective V n S hAC C j j' τ τ' J hL hL' hJ hN hd
  have hrad : ballRadius V ε = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' := by
    rw [← (ChartDistanceBallPoints.ballPointIsLiftWithDistEqRadius V n S C j τ J ε ψ hL hJ hψ).2]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.chartDistance_congr V C j j' (ψ.toRingHom.comp J) hspan hmod).symm
  obtain ⟨c, hc, hcε⟩ := BallRadius.exists_valuation_eq_ballRadius V ε
  refine ⟨c, hc.trans hrad, fun s => ?_⟩
  have h1 : j' s - ψ (J s) ∈ Ideal.span {j' (C.definingEquation p)} := hmod s
  have hf : MvPowerSeries.constantCoeff (J s - algebraMap (WittVector p O) _ (j s)) = 0 := by
    rw [map_sub, hJ.1 s, MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C]
    simp
  have h2 := BallRadius.mem_span_of_isOpenUnitBallPoint V _ hf ε ψ hψ c hcε
  rw [map_sub, AlgHom.commutes] at h2
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
  have e : j' s - j s = (j' s - ψ (J s)) + (ψ (J s) - j s) := by ring
  rw [e]
  refine add_mem (Ideal.span_mono ?_ h1) (Ideal.span_mono ?_ h2)
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Set.mem_insert_of_mem _ rfl
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Set.mem_insert _ _

theorem exists_eq_or_eq_v_le (V : PerfectCompleteValuation p O) (a b : O) : ∃ m, V.v a ≤ V.v m ∧ V.v b ≤ V.v m ∧ (m = a ∨ m = b) := by
  by_cases h : V.v a ≤ V.v b
  · exact ⟨b, h, le_rfl, Or.inr rfl⟩
  · exact ⟨a, le_rfl, (not_le.1 h).le, Or.inl rfl⟩

theorem ringHom_monomial_mem_span_teichmuller (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (τ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) :
    j C.monomial ∈ Ideal.span {WittVector.teichmuller p (∏ i, τ i ^ C.α i)} := by
  classical
  rw [Ideal.mem_span_singleton]
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, -, hw⟩ := hL.1 i hi
    refine pow_dvd_pow_of_dvd ?_ _
    rw [hw]
    exact dvd_mul_right _ _
  · rw [C.α_zero i hi, pow_zero, pow_zero]

end

section
variable {W : Type*} [CommRing W] (u : W → ℝ≥0) (hmul : ∀ x y, u (x * y) = u x * u y)
  (hadd : ∀ x y, u (x + y) ≤ max (u x) (u y)) (h0 : u 0 = 0)

include hmul hadd in
theorem mul_sub_mul_le {d : ℝ≥0} (hd : d ≤ 1) {x x' y y' : W}
    (hx : u (x' - x) ≤ d * u x) (hy : u (y' - y) ≤ d * u y) : u (x' * y' - x * y) ≤ d * u (x * y) := by
  have hy' : u y' ≤ u y := by
    have : y' = (y' - y) + y := by ring
    rw [this]
    exact (hadd _ _).trans (max_le (hy.trans (mul_le_of_le_one_left bot_le hd)) le_rfl)
  have e : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by ring
  rw [e, hmul x y]
  refine (hadd _ _).trans (max_le ?_ ?_)
  · rw [hmul]
    calc u (x' - x) * u y' ≤ (d * u x) * u y := mul_le_mul' hx hy'
      _ = d * (u x * u y) := by ring
  · rw [hmul]
    calc u x * u (y' - y) ≤ u x * (d * u y) := mul_le_mul_of_nonneg_left hy bot_le
      _ = d * (u x * u y) := by ring

include hmul hadd h0 in
theorem pow_sub_pow_le {d : ℝ≥0} (hd : d ≤ 1) {x x' : W} (hx : u (x' - x) ≤ d * u x) (n : ℕ) :
    u (x' ^ n - x ^ n) ≤ d * u (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, h0]; exact bot_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_sub_mul_le u hmul hadd hd ih hx

include hmul hadd h0 in
theorem prod_sub_prod_le {ι : Type*} [DecidableEq ι] {d : ℝ≥0} (hd : d ≤ 1) (f f' : ι → W) (s : Finset ι)
    (h : ∀ l ∈ s, u (f' l - f l) ≤ d * u (f l)) : u (∏ l ∈ s, f' l - ∏ l ∈ s, f l) ≤ d * u (∏ l ∈ s, f l) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self, h0]; exact bot_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_sub_mul_le u hmul hadd hd (h a (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end

theorem sub_mem_of_mul_sub_mem_span {W : Type*} [CommRing W] (Jd : Ideal W) {x x' Bv Bv' Av Av' ξ ξ' : W}
    (hP : x * Bv - Av ∈ Ideal.span {ξ}) (hQ : x' * Bv' - Av' ∈ Ideal.span {ξ'})
    (hξ : ξ ∈ Jd) (hξ' : ξ' ∈ Jd) (hA : Av' - Av ∈ Jd) (hB : Bv' - Bv ∈ Jd) (hu : IsUnit Bv) : x' - x ∈ Jd := by
  have e1 : Ideal.Quotient.mk Jd (x * Bv - Av) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.span_singleton_le_iff_mem _).2 hξ hP)
  have e2 : Ideal.Quotient.mk Jd (x' * Bv' - Av') = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.span_singleton_le_iff_mem _).2 hξ' hQ)
  have e3 : Ideal.Quotient.mk Jd (Av' - Av) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hA
  have e4 : Ideal.Quotient.mk Jd (Bv' - Bv) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hB
  have h : Ideal.Quotient.mk Jd (x' - x) * Ideal.Quotient.mk Jd Bv = 0 := by
    have : (x' - x) * Bv = (x' * Bv' - Av') - (x * Bv - Av) - x' * (Bv' - Bv) + (Av' - Av) := by ring
    rw [← map_mul, this, map_add, map_sub, map_sub, map_mul, e1, e2, e3, e4]
    ring
  exact Ideal.Quotient.eq_zero_iff_mem.1 (((hu.map (Ideal.Quotient.mk Jd)).mul_left_eq_zero).1 h)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_eq_div_of_isUnitIn_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {w : K} (hw : IsUnitIn (localizationAt A q) w) :
    ∃ w₁ w₂ : A, w₁ ∉ q ∧ w₂ ∉ q ∧ w = (w₁ : K) / (w₂ : K) := by
  obtain ⟨w₁, w₂, h2, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hq).1 hw.1
  obtain ⟨v₁, v₂, hv2, hv⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hq).1 hw.2.2
  refine ⟨w₁, w₂, fun h1 => ?_, h2, rfl⟩
  have n2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem h2
  have nv2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hv2
  have hw0 : ((w₁ : K) / (w₂ : K)) ≠ 0 := hw.2.1
  have n1 : (w₁ : K) ≠ 0 := fun h => hw0 (by rw [h, zero_div])
  have hK : ((w₂ * v₂ : A) : K) = ((w₁ * v₁ : A) : K) := by
    push_cast
    rw [inv_div] at hv
    field_simp at hv
    linear_combination hv
  have hA : w₂ * v₂ = w₁ * v₁ := Subtype.ext hK
  have : w₂ * v₂ ∈ q := by
    rw [hA]
    exact q.mul_mem_right _ h1
  exact (hq.mem_or_mem this).elim h2 hv2

theorem coordinate_eq_prod_pow_mul_unit {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K} (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogCoordIsUnitOrPrime k) {U U₀ : PointSpace k K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (c₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U₀) {R : Subalgebra k K} (hR : R ∈ spec c.A)
    (hR₀ : R ∈ spec c₀.A) :
    ∀ i ∈ c.C.xs, ∃ (a : Fin c₀.n → ℕ) (w : K), w ∈ R ∧ IsUnitIn R w ∧ (∀ l, l ∉ c₀.C.xs → a l = 0) ∧
      ((c.xA i : c.A) : K) = (∏ l, ((c₀.xA l : c₀.A) : K) ^ a l) * w := by
  classical
  intro i hi
  have hA := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.subalgebra_le_of_mem_spec c hR
  have hA₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.subalgebra_le_of_mem_spec c₀ hR₀
  set x : Fin c.n → K := fun l => ((c.xA l : c.A) : K) with hx
  set f : Fin c₀.n → K := fun l => ((c₀.xA l : c₀.A) : K) with hf
  have hxR : ∀ l, x l ∈ R := fun l => hA (c.xA l).2
  have hfR : ∀ l, f l ∈ R := fun l => hA₀ (c₀.xA l).2
  have hαi : c.C.α i ≠ 0 := by
    have := c.C.α_pos i hi
    omega
  have hxi0 : x i ≠ 0 := by
    rcases hP K p π U c R hR i hαi with h | h
    · exact h.2.1
    · exact h.2.1
  have hX : ((∏ l, c.xA l ^ c.C.α l : c.A) : K) = ∏ l, x l ^ c.C.α l := by simp [hx]
  have hX₀ : ((∏ l, c₀.xA l ^ c₀.C.α l : c₀.A) : K) = ∏ l, f l ^ c₀.C.α l := by simp [hf]
  have hπ := c.pi R hR
  have hπ₀ := c₀.pi R hR₀
  have hmem : (∏ l, f l ^ c₀.C.α l) ∈ spanIn R {∏ l, x l ^ c.C.α l} := by
    rw [← hX, ← hπ, hπ₀, hX₀]
    exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  have hdvd : ∃ e ∈ R, ∏ l, x l ^ c.C.α l = x i * e := by
    refine ⟨x i ^ (c.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, x l ^ c.C.α l,
      R.mul_mem (R.pow_mem (hxR i) _) (R.prod_mem fun l _ => R.pow_mem (hxR l) _), ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
    congr 2
    omega
  obtain ⟨e, heR, he⟩ := hdvd
  set L : List (Fin c₀.n) := (List.finRange c₀.n).flatMap fun l => List.replicate (c₀.C.α l) l with hL
  have hLmem : ∀ l ∈ L, c₀.C.α l ≠ 0 := by
    intro l hl
    rw [hL, List.mem_flatMap] at hl
    obtain ⟨l', -, hl'⟩ := hl
    have h2 := List.mem_replicate.1 hl'
    obtain ⟨h3, rfl⟩ := h2
    exact h3
  have hprime : ∀ l ∈ L, IsUnitIn R (f l) ∨ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R (f l) := fun l hl =>
    hP K p π U₀ c₀ R hR₀ l (hLmem l hl)
  have heq : ((r : K) * e) * x i = (L.map f).prod := by
    rw [hL, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.prod_map_flatMap_replicate_eq_prod_pow, ← hr, he]
    change (r : K) * e * x i = (r : K) * (x i * e)
    ring
  obtain ⟨u, hu, L', hL', hdu⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.exists_eq_unit_mul_sublist_prod_of_dvd f hfR L hprime (x i) (hxR i) hxi0 _
    (R.mul_mem r.2 heR) heq
  refine ⟨fun l => L'.count l, u, hu.1, hu, fun l hl => ?_, ?_⟩
  · refine List.count_eq_zero_of_not_mem fun h => ?_
    by_contra hxs
    exact hLmem l (hL' l h) (c₀.C.α_zero l hl)
  · rw [show ((c.xA i : c.A) : K) = x i from rfl, hdu, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.prod_map_eq_prod_pow_count, mul_comm]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinateChartEstimates

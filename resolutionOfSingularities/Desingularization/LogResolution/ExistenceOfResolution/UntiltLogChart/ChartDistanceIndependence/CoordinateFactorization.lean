import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.SpanPrimality
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.UnitOrPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.CoordinateFactorization
section

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.coord_isUnitIn_or_prime (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (R : Subalgebra k K)
    (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A) (i : Fin c.n) (hα : c.C.α i ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((c.σ (c.C.coord i) : c.A) : K) ∨ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R ((c.σ (c.C.coord i) : c.A) : K) := by
  obtain ⟨q, hq, rfl⟩ := hR
  by_cases hxq : c.σ (c.C.coord i) ∈ q
  · right
    have hker : ∀ s, c.σ s = 0 ↔ s ∈ Ideal.span {c.C.equation p} := fun s => by rw [← c.ker, RingHom.mem_ker]
    haveI : q.IsPrime := hq
    set Q : Ideal c.S := q.comap c.σ with hQ
    have hFQ : c.C.equation p ∈ Q := by
      rw [hQ, Ideal.mem_comap, (hker _).2 (Ideal.subset_span rfl)]; exact q.zero_mem
    have htQ : c.C.coord i ∈ Q := hxq
    have hpQ : (p : c.S) ∈ Q := by
      obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_p_eq_chartEquation_add_coord_mul p c.C hα
      rw [hw]; exact Q.add_mem hFQ (Q.mul_mem_right _ htQ)
    have hx0 : ((c.σ (c.C.coord i) : c.A) : K) ≠ 0 := by
      intro h0
      have : c.σ (c.C.coord i) = 0 := Subtype.ext h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.coord_not_mem_span_chartEquation p c.C Q hα hFQ htQ ((hker _).1 this)
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt c.A q (c.σ (c.C.coord i)).2, hx0, ?_⟩
    rintro a ha b hb ⟨e, he, hab⟩
    obtain ⟨a0, s1, hs1, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 ha
    obtain ⟨b0, s2, hs2, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 hb
    obtain ⟨e0, s3, hs3, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 he
    have n1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs1
    have n2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs2
    have n3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs3
    have hK : (a0 : K) * b0 * s3 = ((e0 * s1 * s2 : c.A) : K) * ((c.σ (c.C.coord i) : c.A) : K) := by
      push_cast
      field_simp at hab
      linear_combination hab
    obtain ⟨α, rfl⟩ := c.surj a0
    obtain ⟨β, rfl⟩ := c.surj b0
    obtain ⟨μ, rfl⟩ := c.surj s3
    obtain ⟨η, hη⟩ := c.surj (e0 * s1 * s2)
    have hm : μ * α * β ∈ Ideal.span {(p : c.S), c.C.coord i} := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.dvd_coord_iff_mem_span c hα _).1 ⟨η, ?_⟩
      apply Subtype.ext
      rw [hη]
      simp only [map_mul, Subalgebra.coe_mul]
      push_cast at hK ⊢
      linear_combination hK
    have hμ : μ ∉ Q := hs3
    have res : ∀ (f : c.S) (s : c.A), s ∉ q → (∃ μ', μ' ∉ Q ∧ μ' * f ∈ Ideal.span {(p : c.S), c.C.coord i}) →
        ∃ d ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q, ((c.σ f : c.A) : K) / (s : K) = d * ((c.σ (c.C.coord i) : c.A) : K) := by
      rintro f s hs ⟨μ', hμ', hf⟩
      obtain ⟨h, hh⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.dvd_coord_iff_mem_span c hα _).2 hf
      have hμ0 : c.σ μ' ∉ q := hμ'
      have n4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hμ0
      have n5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs
      refine ⟨((c.σ h : c.A) : K) / ((c.σ μ' * s : c.A) : K),
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).2 ⟨c.σ h, c.σ μ' * s, fun hm' => (hq.mem_or_mem hm').elim hμ0 hs, rfl⟩, ?_⟩
      have hK' := congrArg (fun z : c.A => (z : K)) hh
      simp only [map_mul, Subalgebra.coe_mul] at hK' ⊢
      field_simp
      linear_combination hK'
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.exists_mul_mem_span_of_mul_mul_mem p c.C Q i hpQ htQ hμ hm with h1 | h1
    · exact Or.inl (res α s1 hs1 h1)
    · exact Or.inr (res β s2 hs2 h1)
  · left
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hxq

variable {p : ℕ} [Fact p.Prime] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.coord_eq_prod_pow_mul_unit {U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀) {R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A) (hR₀ : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c₀.A) :
    ∀ i ∈ c.C.xs, ∃ (a : Fin c₀.n → ℕ) (w : K), w ∈ R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ (∀ l, l ∉ c₀.C.xs → a l = 0) ∧
      ((c.σ (c.C.coord i) : c.A) : K) = (∏ l, ((c₀.σ (c₀.C.coord l) : c₀.A) : K) ^ a l) * w := by
  classical
  intro i hi
  have hA := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.subalgebra_le_of_mem_spec c hR
  have hA₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.subalgebra_le_of_mem_spec c₀ hR₀
  set x : Fin c.n → K := fun l => ((c.σ (c.C.coord l) : c.A) : K) with hx
  set f : Fin c₀.n → K := fun l => ((c₀.σ (c₀.C.coord l) : c₀.A) : K) with hf
  have hxR : ∀ l, x l ∈ R := fun l => hA (c.σ (c.C.coord l)).2
  have hfR : ∀ l, f l ∈ R := fun l => hA₀ (c₀.σ (c₀.C.coord l)).2
  have hαi : c.C.α i ≠ 0 := by have := c.C.α_pos i hi; omega
  have hxi0 : x i ≠ 0 := by
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.coord_isUnitIn_or_prime p π U c R hR i hαi with h | h
    · exact h.2.1
    · exact h.2.1
  have hX : ((c.σ (∏ l, c.C.coord l ^ c.C.α l) : c.A) : K) = ∏ l, x l ^ c.C.α l := by simp [hx]
  have hX₀ : ((c₀.σ (∏ l, c₀.C.coord l ^ c₀.C.α l) : c₀.A) : K) = ∏ l, f l ^ c₀.C.α l := by simp [hf]
  have hπ := c.pi R hR
  have hπ₀ := c₀.pi R hR₀
  have hmem : (∏ l, f l ^ c₀.C.α l) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {∏ l, x l ^ c.C.α l} := by
    rw [← hX, ← hπ, hπ₀, hX₀]
    exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  have hdvd : ∃ e ∈ R, ∏ l, x l ^ c.C.α l = x i * e := by
    refine ⟨x i ^ (c.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, x l ^ c.C.α l,
      R.mul_mem (R.pow_mem (hxR i) _) (R.prod_mem fun l _ => R.pow_mem (hxR l) _), ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
    congr 2; omega
  obtain ⟨e, heR, he⟩ := hdvd
  set L : List (Fin c₀.n) := (List.finRange c₀.n).flatMap fun l => List.replicate (c₀.C.α l) l with hL
  have hLmem : ∀ l ∈ L, c₀.C.α l ≠ 0 := by
    intro l hl
    rw [hL, List.mem_flatMap] at hl
    obtain ⟨l', -, hl'⟩ := hl
    have h2 := List.mem_replicate.1 hl'
    obtain ⟨h3, rfl⟩ := h2
    exact h3
  have hprime : ∀ l ∈ L, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (f l) ∨ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R (f l) := fun l hl =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.coord_isUnitIn_or_prime p π U₀ c₀ R hR₀ l (hLmem l hl)
  have heq : ((r : K) * e) * x i = (L.map f).prod := by
    rw [hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.prod_map_flatMap_replicate_eq_prod_pow, ← hr, he]; change (r : K) * e * x i = (r : K) * (x i * e); ring
  obtain ⟨u, hu, L', hL', hdu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.exists_eq_unit_mul_sublist_prod_of_dvd f hfR L hprime (x i) (hxR i) hxi0 _
    (R.mul_mem r.2 heR) heq
  refine ⟨fun l => L'.count l, u, hu.1, hu, fun l hl => ?_, ?_⟩
  · refine List.count_eq_zero_of_not_mem fun h => ?_
    by_contra hxs
    exact hLmem l (hL' l h) (c₀.C.α_zero l hl)
  · rw [show ((c.σ (c.C.coord i) : c.A) : K) = x i from rfl, hdu, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.prod_map_eq_prod_pow_count, mul_comm]

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.CoordinateFactorization

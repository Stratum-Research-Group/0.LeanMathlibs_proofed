import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EqualReductionsTorusTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w

namespace ReductionEqTorusTwistInvariant

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem v_coe_unit (V : PerfectCompleteValuation p O) (u : Oˣ) : V.v (u : O) = 1 := by
  apply le_antisymm (V.le_one _)
  have h1 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  calc (1 : ℝ≥0) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := h1.symm
    _ ≤ V.v (u : O) * 1 := mul_le_mul_of_nonneg_left (V.le_one _) (by positivity)
    _ = V.v (u : O) := mul_one _

theorem v_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact v_coe_unit V u

theorem v_constantCoeff_monomial_eq_prod (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (k : S →+* WittVector p O) :
    V.v (WittVector.constantCoeff (k C.monomial)) = ∏ i, V.v (WittVector.constantCoeff (k (C.coord i))) ^ C.α i := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow]

theorem v_constantCoeff_monomial_lt_one_of_isLift (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (k : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C k τ₀) : V.v (WittVector.constantCoeff (k C.monomial)) < 1 := by
  rw [v_constantCoeff_monomial_eq_prod]
  have e : ∀ i, V.v (WittVector.constantCoeff (k (C.coord i))) ^ C.α i = V.v (τ₀ i) ^ C.α i := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, e⟩ := hk.1 i hi
      rw [e, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductionsIffTorusTwist.constantCoeff_teichmuller_mul, map_mul, v_eq_one_of_isUnit V (hw.map WittVector.constantCoeff), mul_one]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  rw [Finset.prod_congr rfl (fun i _ => e i)]
  have h := hk.2.2
  simpa only [map_prod, map_pow] using h

theorem v_constantCoeff_monomial_eq_of_teichmuller_twist (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (k k' : S →+* WittVector p O) (c : Fin n → Oˣ)
    (e : ∀ i, k' (C.coord i) = WittVector.teichmuller p ((c i : Oˣ) : O) * k (C.coord i)) :
    V.v (WittVector.constantCoeff (k' C.monomial)) = V.v (WittVector.constantCoeff (k C.monomial)) := by
  rw [v_constantCoeff_monomial_eq_prod, v_constantCoeff_monomial_eq_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [e i, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductionsIffTorusTwist.constantCoeff_teichmuller_mul, map_mul, v_coe_unit, one_mul]

theorem exists_homogeneous_sub_mem_completionIdeal_pow (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {J : ℕ} (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart C J) (M : ℕ) (s : S) :
    ∃ s₀ ∈ ⨆ u, 𝒢.𝒜 u, s - s₀ ∈ C.completionIdeal ^ M := by
  let _ := 𝒢.graded M
  have key : ∀ y : S ⧸ C.completionIdeal ^ M, ∃ s₀ ∈ ⨆ u, 𝒢.𝒜 u, Ideal.Quotient.mk (C.completionIdeal ^ M) s₀ = y := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn
      (fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom) with
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | homogeneous m =>
      obtain ⟨s', hs', e⟩ := AddSubgroup.mem_map.mp m.2
      exact ⟨s', AddSubgroup.mem_iSup_of_mem _ hs', e⟩
    | add m m' hm hm' =>
      obtain ⟨a, ha, rfl⟩ := hm
      obtain ⟨b, hb, rfl⟩ := hm'
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  obtain ⟨s₀, hs₀, e⟩ := key (Ideal.Quotient.mk _ s)
  exact ⟨s₀, hs₀, Ideal.Quotient.eq.mp e.symm⟩

theorem constantCoeff_mem_span_monomial_pow_of_mem_pow (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (k : S →+* WittVector p O) (M : ℕ) {r : S} (hr : r ∈ C.completionIdeal ^ M) :
    WittVector.constantCoeff (k r) ∈ Ideal.span {WittVector.constantCoeff (k C.monomial) ^ M} := by
  set f : S →+* O := (WittVector.constantCoeff : WittVector p O →+* O).comp k with hf
  have h1 : C.completionIdeal ≤ Ideal.comap f (Ideal.span {f C.monomial}) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal, Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast, CharP.cast_eq_zero]
      exact zero_mem _
    · exact Ideal.subset_span rfl
  have h2 : C.completionIdeal ^ M ≤ Ideal.comap f (Ideal.span {f C.monomial} ^ M) :=
    (Ideal.pow_right_mono h1 M).trans (Ideal.le_comap_pow f M)
  have h3 := h2 hr
  rwa [Ideal.mem_comap, Ideal.span_singleton_pow] at h3

theorem mem_span_of_forall_mem_sup_span_pow (V : PerfectCompleteValuation p O) {a a' d ϖ : O} (ha : V.v a < 1) (ha' : V.v a' < 1)
    (hd : ∀ M : ℕ, d ∈ Ideal.span {ϖ} ⊔ Ideal.span {a ^ M} ⊔ Ideal.span {a' ^ M}) : d ∈ Ideal.span {ϖ} := by
  have hb : max (V.v a) (V.v a') < 1 := max_lt ha ha'
  have hpow : ∀ (M : ℕ) (x y : O), V.v x ≤ max (V.v a) (V.v a') → V.v (y * x ^ M) ≤ max (V.v a) (V.v a') ^ M := by
    intro M x y hx
    rw [map_mul, map_pow]
    calc V.v y * V.v x ^ M ≤ 1 * V.v x ^ M := mul_le_mul_of_nonneg_right (V.le_one _) (by positivity)
      _ = V.v x ^ M := one_mul _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx M
  have hval : ∀ (M : ℕ) (x : O), x ∈ Ideal.span {a ^ M} ⊔ Ideal.span {a' ^ M} →
      V.v x ≤ max (V.v a) (V.v a') ^ M := by
    intro M x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨z', rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact (V.v.map_add _ _).trans (max_le (hpow M a y' (le_max_left _ _)) (hpow M a' z' (le_max_right _ _)))
  by_cases hϖ : ϖ = 0
  · subst hϖ
    have hd0 : d = 0 := by
      apply V.eq_zero
      by_contra hne
      obtain ⟨M, hM⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hne) hb
      have h := hd M
      rw [Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq] at h
      exact absurd (hval M d h) (not_le.mpr hM)
    rw [hd0]
    exact zero_mem _
  · have hpos : 0 < V.v ϖ := pos_iff_ne_zero.mpr (fun h => hϖ (V.eq_zero _ h))
    obtain ⟨M, hM⟩ := NNReal.exists_pow_lt_of_lt_one hpos hb
    have hle : Ideal.span {a ^ M} ⊔ Ideal.span {a' ^ M} ≤ Ideal.span {ϖ} := by
      apply sup_le
      · rw [Ideal.span_singleton_le_span_singleton]
        apply V.dvd_of_le
        have := hpow M a 1 (le_max_left _ _)
        rw [one_mul] at this
        exact this.trans hM.le
      · rw [Ideal.span_singleton_le_span_singleton]
        apply V.dvd_of_le
        have := hpow M a' 1 (le_max_right _ _)
        rw [one_mul] at this
        exact this.trans hM.le
    have h := hd M
    rw [sup_assoc] at h
    exact sup_le le_rfl hle h

theorem reductionEq_twist (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {J : ℕ} (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart C J)
    (χ : (Fin J → ℤ) → Oˣ) (j j' jc jc' : S →+* WittVector p O) (ϖ : O)
    (hs : V.v (WittVector.constantCoeff (jc C.monomial)) < 1) (hs' : V.v (WittVector.constantCoeff (jc' C.monomial)) < 1)
    (h : ∀ (u : Fin J → ℤ) (s : S), s ∈ 𝒢.𝒜 u →
      jc s = WittVector.teichmuller p ((χ u : Oˣ) : O) * j s ∧
      jc' s = WittVector.teichmuller p ((χ u : Oˣ) : O) * j' s) :
    ReductionEq C j j' ϖ → ReductionEq C jc jc' ϖ := by
  rintro ⟨h1, h2⟩
  have hhom : ∀ s₀ ∈ ⨆ u, 𝒢.𝒜 u,
      WittVector.constantCoeff (jc' s₀) - WittVector.constantCoeff (jc s₀) ∈ Ideal.span {ϖ} := by
    intro s₀ hs₀
    refine AddSubgroup.iSup_induction 𝒢.𝒜
      (C := fun x => WittVector.constantCoeff (jc' x) - WittVector.constantCoeff (jc x) ∈ Ideal.span {ϖ}) hs₀
      (fun u m hm => ?_) (by simp) (fun x y hx hy => ?_)
    · obtain ⟨e, e'⟩ := h _ _ hm
      rw [e, e', Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductionsIffTorusTwist.constantCoeff_teichmuller_mul, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductionsIffTorusTwist.constantCoeff_teichmuller_mul, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (h1 m)
    · have e : WittVector.constantCoeff (jc' (x + y)) - WittVector.constantCoeff (jc (x + y)) =
          (WittVector.constantCoeff (jc' x) - WittVector.constantCoeff (jc x)) +
          (WittVector.constantCoeff (jc' y) - WittVector.constantCoeff (jc y)) := by
        simp only [map_add]; ring
      rw [e]
      exact Ideal.add_mem _ hx hy
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · apply mem_span_of_forall_mem_sup_span_pow V hs hs'
    intro M
    obtain ⟨s₀, hs₀, hr⟩ := exists_homogeneous_sub_mem_completionIdeal_pow C 𝒢 M s
    have e : WittVector.constantCoeff (jc' s) - WittVector.constantCoeff (jc s) =
        (WittVector.constantCoeff (jc' s₀) - WittVector.constantCoeff (jc s₀)) +
        WittVector.constantCoeff (jc' (s - s₀)) - WittVector.constantCoeff (jc (s - s₀)) := by
      simp only [map_sub]; ring
    rw [e]
    exact Ideal.sub_mem _
      (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_left (hhom s₀ hs₀)))
        (Ideal.mem_sup_right (constantCoeff_mem_span_monomial_pow_of_mem_pow C jc' M hr)))
      (Ideal.mem_sup_left (Ideal.mem_sup_right (constantCoeff_mem_span_monomial_pow_of_mem_pow C jc M hr)))
  · obtain ⟨e, e'⟩ := h _ _ (𝒢.ht i)
    have hh := h2 i hi
    rw [Ideal.mem_span_singleton] at hh ⊢
    rw [e, e', Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductionsIffTorusTwist.constantCoeff_teichmuller_mul, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductionsIffTorusTwist.constantCoeff_teichmuller_mul, ← mul_sub]
    have := mul_dvd_mul_left ((χ (𝒢.wt i) : Oˣ) : O) hh
    rw [show ϖ * (((χ (𝒢.wt i) : Oˣ) : O) * WittVector.constantCoeff (j (C.coord i))) =
      ((χ (𝒢.wt i) : Oˣ) : O) * (ϖ * WittVector.constantCoeff (j (C.coord i))) by ring]
    exact this

end ReductionEqTorusTwistInvariant

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEqTorusTwistInvariant in
theorem reductionEqTorusTwistInvariantOfIsLift (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : ReductionEqTorusTwistInvariantOfIsLift V n S := by
  intro C J 𝒢 c j j' jc jc' τ₀ τ₀' ϖ hj hj' h
  have hsm := v_constantCoeff_monomial_lt_one_of_isLift V C j τ₀ hj
  have hsm' := v_constantCoeff_monomial_lt_one_of_isLift V C j' τ₀' hj'
  have hc : V.v (WittVector.constantCoeff (jc C.monomial)) < 1 := by
    rw [v_constantCoeff_monomial_eq_of_teichmuller_twist V C j jc (fun i => ∏ k, c k ^ 𝒢.wt i k) (fun i => (h _ _ (𝒢.ht i)).1)]
    exact hsm
  have hc' : V.v (WittVector.constantCoeff (jc' C.monomial)) < 1 := by
    rw [v_constantCoeff_monomial_eq_of_teichmuller_twist V C j' jc' (fun i => ∏ k, c k ^ 𝒢.wt i k) (fun i => (h _ _ (𝒢.ht i)).2)]
    exact hsm'
  refine ⟨reductionEq_twist V C 𝒢 (fun u => ∏ k, c k ^ u k) j j' jc jc' ϖ hc hc' h,
    reductionEq_twist V C 𝒢 (fun u => (∏ k, c k ^ u k)⁻¹) jc jc' j j' ϖ hsm hsm' ?_⟩
  intro u s hs
  obtain ⟨e, e'⟩ := h u s hs
  have key : ∀ x : WittVector p O,
      x = WittVector.teichmuller p (((∏ k, c k ^ u k)⁻¹ : Oˣ) : O) *
        (WittVector.teichmuller p ((∏ k, c k ^ u k : Oˣ) : O) * x) := by
    intro x
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [e, e']
  exact ⟨key _, key _⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

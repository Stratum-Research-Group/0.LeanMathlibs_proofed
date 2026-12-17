import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeEstimates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open NNReal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinateChartEstimates
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap (residueMap residueMap_eq_zero_iff residueMap_eq_zero_of_mem_span isUnit_of_residueMap_ne_zero)
universe u

theorem nearAndDistLeOfChartChangeAnyBase_of_kunzRegularity (hK : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) (k : Type u) [CommRing k] :
    NearAndDistLeOfChartChangeAnyBase k := by
  classical
  intro K _ _ p _ π U U₀ c c₀ R hR hR₀ h1 O _ _ _ V hAC j j' j₀ j₀' τ τ' τ₀ τ₀' hj hj' hj₀ hj₀' hC₀ hP hQ hN₀ hd₀
  have hPr : LogCoordIsUnitOrPrime k := logCoordIsUnitOrPrime_of_kunzRegularity hK k
  have hR₀' := hR₀
  obtain ⟨q₀, hq, rfl⟩ := hR₀
  have hAR : c.A ≤ localizationAt c₀.A q₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.subalgebra_le_of_mem_spec c hR
  have hξ : IsDistinguished V (j (c.C.definingEquation p)) := ChartDistanceBallPoints.liftEquationIsDistinguished V c.n c.S c.C j τ hj
  have hξ' : IsDistinguished V (j' (c.C.definingEquation p)) := ChartDistanceBallPoints.liftEquationIsDistinguished V c.n c.S c.C j' τ' hj'
  have hξ₀' : IsDistinguished V (j₀' (c₀.C.definingEquation p)) := ChartDistanceBallPoints.liftEquationIsDistinguished V c₀.n c₀.S c₀.C j₀' τ₀' hj₀'
  have hspQ : Ideal.span {j' (c.C.definingEquation p)} = Ideal.span {j₀' (c₀.C.definingEquation p)} := hQ.1
  have hspP : Ideal.span {j (c.C.definingEquation p)} = Ideal.span {j₀ (c₀.C.definingEquation p)} := hP.1
  have h1' : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (1 : c.S) = c.fch.ι 1 := by rw [map_one, map_one]
  have hunit : ∀ b : c₀.A, b ∉ q₀ → ∀ s, Ideal.Quotient.mk _ s = c₀.fch.ι b → IsUnit (j₀ s) := by
    intro b hb s hs
    apply isUnit_of_residueMap_ne_zero
    rw [Ne, residueMap_eq_zero_iff]
    intro h
    exact (show _ ∧ _ from (hC₀ b s hs).1 h).2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.isUnitIn_localizationAt hb)
  have FRc : ∀ (J : Ideal (WittVector p O)), j (c.C.definingEquation p) ∈ J → j' (c.C.definingEquation p) ∈ J →
      (∀ s₀, j₀' s₀ - j₀ s₀ ∈ J) → ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → j' s - j s ∈ J := by
    intro J hJξ hJξ' hJ0 a s hs
    obtain ⟨a₀, b₀, hb₀, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hq).1 (hAR a.2)
    obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι a₀)
    obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι b₀)
    have hKe : (a : K) * (b₀ : K) = ((1 : c.A) : K) * (a₀ : K) := by
      rw [hab, OneMemClass.coe_one, one_mul, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hb₀)]
    have e1 := hP.2 a 1 a₀ b₀ s 1 sa sb hKe hs h1' hsa hsb
    have e2 := hQ.2 a 1 a₀ b₀ s 1 sa sb hKe hs h1' hsa hsb
    rw [map_one, one_mul] at e1 e2
    exact sub_mem_of_mul_sub_mem_span J e1 e2 hJξ hJξ' (hJ0 sa) (hJ0 sb) (hunit b₀ hb₀ sb hsb)
  have hξin : ∀ J : Ideal (WittVector p O), j₀ (c₀.C.definingEquation p) ∈ J → j (c.C.definingEquation p) ∈ J := by
    intro J h
    have : j (c.C.definingEquation p) ∈ Ideal.span {j₀ (c₀.C.definingEquation p)} := by rw [← hspP]; exact Ideal.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 this
    rw [← hr]; exact J.mul_mem_left _ h
  refine ⟨?_, ?_⟩
  · obtain ⟨ϖ₀, hϖ₀, hN0⟩ := hN₀
    obtain ⟨m1, hm1a, hm1b, hm1⟩ := exists_eq_or_eq_v_le V ϖ₀ (∏ i, τ i ^ c.C.α i)
    obtain ⟨ϖ, hϖa, hϖb, hϖ⟩ := exists_eq_or_eq_v_le V m1 (∏ i, τ' i ^ c.C.α i)
    have hϖ1 : V.v ϖ < 1 := by
      rcases hϖ with rfl | rfl
      · rcases hm1 with rfl | rfl
        · exact hϖ₀
        · exact hj.2.2
      · exact hj'.2.2
    set Jn : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ϖ} ⊔ Ideal.span {j' (c.C.definingEquation p)}
      with hJn
    have hTm : ∀ x : O, V.v x ≤ V.v ϖ → WittVector.teichmuller p x ∈ Jn := fun x hx =>
      Ideal.mem_sup_left (teichmuller_mem_span_of_v_le V hx)
    have hξ'Jn : j' (c.C.definingEquation p) ∈ Jn := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hξ₀'Jn : j₀' (c₀.C.definingEquation p) ∈ Jn := by
      apply Ideal.mem_sup_right
      rw [hspQ]; exact Ideal.mem_span_singleton_self _
    have h0le : Ideal.span {WittVector.teichmuller p ϖ₀} ⊔ Ideal.span {j₀' (c₀.C.definingEquation p)} ≤ Jn := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]; exact hTm _ (hm1a.trans hϖa)
      · rw [Ideal.span_singleton_le_iff_mem]; exact hξ₀'Jn
    have hJ0 : ∀ s₀, j₀' s₀ - j₀ s₀ ∈ Jn := by
      intro s₀
      have h := hN0 s₀
      rw [RingHom.comp_apply, ← map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.mk_mem_span_singleton_iff_mem_sup_span] at h
      exact h0le h
    have hξ₀Jn : j₀ (c₀.C.definingEquation p) ∈ Jn := by
      have e : j₀ (c₀.C.definingEquation p) = j₀' (c₀.C.definingEquation p) - (j₀' (c₀.C.definingEquation p) - j₀ (c₀.C.definingEquation p)) := by ring
      rw [e]; exact sub_mem hξ₀'Jn (hJ0 _)
    have hξJn := hξin Jn hξ₀Jn
    refine ⟨ϖ, hϖ1, fun s => ?_⟩
    rw [RingHom.comp_apply, ← map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.mk_mem_span_singleton_iff_mem_sup_span]
    obtain ⟨a, y, hay⟩ := (c.fch.modπ 1).1 s
    have hz : s - quotientLift c a - c.C.monomial ^ 1 * y ∈ Ideal.span {c.C.definingEquation p} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, mk_quotientLift, hay, sub_self]
    obtain ⟨z, hzz⟩ := Ideal.mem_span_singleton'.1 hz
    have hs : s = quotientLift c a + c.C.monomial ^ 1 * y + z * c.C.definingEquation p := by rw [hzz]; ring
    have e : j' s - j s = (j' (quotientLift c a) - j (quotientLift c a)) + (j' c.C.monomial ^ 1 * j' y - j c.C.monomial ^ 1 * j y) +
        (j' z * j' (c.C.definingEquation p) - j z * j (c.C.definingEquation p)) := by
      rw [hs]; simp only [map_add, map_mul, map_pow]; ring
    rw [e]
    refine add_mem (add_mem (FRc Jn hξJn hξ'Jn hJ0 a _ (mk_quotientLift c a)) ?_) ?_
    · have hx1 : j' c.C.monomial ∈ Jn := by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (ringHom_monomial_mem_span_teichmuller V c.C j' τ' hj')
        rw [← hr]; exact Jn.mul_mem_left _ (hTm _ hϖb)
      have hx2 : j c.C.monomial ∈ Jn := by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (ringHom_monomial_mem_span_teichmuller V c.C j τ hj)
        rw [← hr]; exact Jn.mul_mem_left _ (hTm _ (hm1b.trans hϖa))
      rw [pow_one, pow_one]
      exact sub_mem (Jn.mul_mem_right _ hx1) (Jn.mul_mem_right _ hx2)
    · exact sub_mem (Jn.mul_mem_left _ hξ'Jn) (Jn.mul_mem_left _ hξJn)
  · obtain ⟨htm, hmul, hadd, hle4, hzero, hle1, hcong, -, -, hunitN, -⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ'
    set u : WittVector p O → ℝ≥0 := untiltNorm V (j' (c.C.definingEquation p)) with hu
    have hneg : ∀ x, u (-x) = u x := fun x => by
      rw [show -x = (-1) * x by ring, hmul, hunitN _ isUnit_one.neg, one_mul]
    have hsub : ∀ x y, u (x - y) ≤ max (u x) (u y) := fun x y => by
      rw [sub_eq_add_neg, ← hneg y]; exact hadd _ _
    have h0 : u 0 = 0 := (hzero 0).2 (zero_mem _)
    obtain ⟨cd, hcd, hlip⟩ := sub_mem_span_teichmuller_chartDistance_of_isNear V hAC c₀.C j₀ j₀' τ₀ τ₀' hj₀ hj₀' hN₀ hd₀
    have hcd1 : V.v cd < 1 := hcd ▸ hd₀
    have hspQ' : Ideal.span {j₀' (c₀.C.definingEquation p)} = Ideal.span {j' (c.C.definingEquation p)} := hspQ.symm
    have hcongr₀ : ∀ x, untiltNorm V (j₀' (c₀.C.definingEquation p)) x = u x := fun x =>
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hspQ' x
    set Jd : Ideal (WittVector p O) := Ideal.span ({WittVector.teichmuller p cd, j' (c.C.definingEquation p)} : Set _) with hJd
    have hJd' : Ideal.span ({WittVector.teichmuller p cd, j₀' (c₀.C.definingEquation p)} : Set (WittVector p O)) = Jd := by
      rw [hJd, Ideal.span_insert, Ideal.span_insert, hspQ']
    have hlip' : ∀ s₀, j₀' s₀ - j₀ s₀ ∈ Jd := fun s₀ => by rw [← hJd']; exact hlip s₀
    have hξ'Jd : j' (c.C.definingEquation p) ∈ Jd := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hξ₀'Jd : j₀' (c₀.C.definingEquation p) ∈ Jd := by
      rw [← hJd']; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hξ₀Jd : j₀ (c₀.C.definingEquation p) ∈ Jd := by
      have e : j₀ (c₀.C.definingEquation p) = j₀' (c₀.C.definingEquation p) - (j₀' (c₀.C.definingEquation p) - j₀ (c₀.C.definingEquation p)) := by ring
      rw [e]; exact sub_mem hξ₀'Jd (hlip' _)
    have hξJd := hξin Jd hξ₀Jd
    have hJdle : ∀ x, x ∈ Jd → u x ≤ V.v cd := fun x hx => (hle4 x cd).2 hx
    rw [← hcd]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    rw [← hu]
    apply Finset.sup_le
    intro i _
    by_cases hi : i ∈ c.C.xs
    · have hαi : c.C.α i ≠ 0 := by have := c.C.α_pos i hi; omega
      have hν : c.C.logFactor i = c.C.coord i := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hi]
      rw [hν]
      obtain ⟨wi, hwi, hjti⟩ := hj.1 i hi
      have hujt : u (j (c.C.coord i)) = V.v (τ i) := by rw [hjti, hmul, htm, hunitN _ hwi, mul_one]
      rw [hujt]
      apply div_le_of_le_mul₀ bot_le bot_le
      obtain ⟨a, w, -, hwU, ha0, hxi⟩ := coordinate_eq_prod_pow_mul_unit hPr c c₀ hR hR₀' i hi
      obtain ⟨w₁, w₂, hw1, hw2, hw⟩ := exists_eq_div_of_isUnitIn_localizationAt hq hwU
      obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι w₁)
      obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι w₂)
      have hKe : ((c.xA i : c.A) : K) * (w₂ : K) =
          ((1 : c.A) : K) * (((∏ l, c₀.xA l ^ a l) * w₁ : c₀.A) : K) := by
        rw [hxi, hw]; push_cast; rw [one_mul, mul_assoc, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hw2)]
      have hsm : Ideal.Quotient.mk (Ideal.span {c₀.C.definingEquation p}) ((∏ l, c₀.C.coord l ^ a l) * s₁) =
          c₀.fch.ι ((∏ l, c₀.xA l ^ a l) * w₁) := by
        rw [map_mul, map_mul, hs₁, map_prod, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [map_pow, map_pow, c₀.hx l]
      have e1 := hP.2 (c.xA i) 1 ((∏ l, c₀.xA l ^ a l) * w₁) w₂ (c.C.coord i) 1 _ s₂ hKe (c.hx i).symm h1' hsm hs₂
      have e2 := hQ.2 (c.xA i) 1 ((∏ l, c₀.xA l ^ a l) * w₁) w₂ (c.C.coord i) 1 _ s₂ hKe (c.hx i).symm h1' hsm hs₂
      rw [map_one, one_mul, map_mul, map_prod] at e1 e2
      simp only [map_pow] at e1 e2
      have hB := hunit w₂ hw2 s₂ hs₂
      have hC := hunit w₁ hw1 s₁ hs₁
      have hB' := isUnit_of_sub_mem_span V hξ₀' hcd1 hB (hlip s₂)
      have hC' := isUnit_of_sub_mem_span V hξ₀' hcd1 hC (hlip s₁)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 e1
      obtain ⟨e', he'⟩ := Ideal.mem_span_singleton'.1 e2
      set M := ∏ l, j₀ (c₀.C.coord l) ^ a l with hM
      set M' := ∏ l, j₀' (c₀.C.coord l) ^ a l with hM'
      have hX : u (j' (c.C.coord i) - j (c.C.coord i)) = u ((M' - M) * (j₀' s₁ * j₀ s₂) +
          M * (j₀' s₁ * j₀ s₂ - j₀ s₁ * j₀' s₂) - e * j (c.C.definingEquation p) * j₀' s₂) := by
        have h2 : u (j' (c.C.coord i) - j (c.C.coord i)) = u ((j' (c.C.coord i) - j (c.C.coord i)) * j₀ s₂ * j₀' s₂) := by
          rw [hmul, hmul, hunitN _ hB, hunitN _ hB', mul_one, mul_one]
        rw [h2]
        apply hcong
        have : (j' (c.C.coord i) - j (c.C.coord i)) * j₀ s₂ * j₀' s₂ - ((M' - M) * (j₀' s₁ * j₀ s₂) +
            M * (j₀' s₁ * j₀ s₂ - j₀ s₁ * j₀' s₂) - e * j (c.C.definingEquation p) * j₀' s₂) =
            e' * j' (c.C.definingEquation p) * j₀ s₂ := by
          linear_combination (-(j₀ s₂)) * he' + (j₀' s₂) * he
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      have hCB : u (j₀' s₁ * j₀ s₂ - j₀ s₁ * j₀' s₂) ≤ V.v cd := by
        apply hJdle
        have : j₀' s₁ * j₀ s₂ - j₀ s₁ * j₀' s₂ = (j₀' s₁ - j₀ s₁) * j₀ s₂ - j₀ s₁ * (j₀' s₂ - j₀ s₂) := by ring
        rw [this]; exact sub_mem (Jd.mul_mem_right _ (hlip' s₁)) (Jd.mul_mem_left _ (hlip' s₂))
      have hMM : u (M' - M) ≤ V.v cd * u M := by
        refine prod_sub_prod_le u hmul hadd h0 hcd1.le (fun l => j₀ (c₀.C.coord l) ^ a l)
          (fun l => j₀' (c₀.C.coord l) ^ a l) Finset.univ ?_
        intro l _
        show u (j₀' (c₀.C.coord l) ^ a l - j₀ (c₀.C.coord l) ^ a l) ≤ V.v cd * u (j₀ (c₀.C.coord l) ^ a l)
        by_cases hal : a l = 0
        · rw [hal, pow_zero, pow_zero, sub_self, h0]; exact bot_le
        · have hl : l ∈ c₀.C.xs := by by_contra h; exact hal (ha0 l h)
          refine pow_sub_pow_le u hmul hadd h0 hcd1.le ?_ (a l)
          obtain ⟨w0, hw0, hj0t⟩ := hj₀.1 l hl
          have hτ0 : τ₀ l ≠ 0 := by
            intro h; apply hj₀.2.1
            exact Finset.prod_eq_zero (Finset.mem_univ l)
              (by rw [h, zero_pow (by have := c₀.C.α_pos l hl; omega)])
          have hden : u (j₀ (c₀.C.coord l)) = V.v (τ₀ l) := by rw [hj0t, hmul, htm, hunitN _ hw0, mul_one]
          have hpos : 0 < V.v (τ₀ l) := pos_iff_ne_zero.2 (fun h => hτ0 (V.eq_zero _ h))
          have hsup' : untiltNorm V (j₀' (c₀.C.definingEquation p)) (j₀' (c₀.C.coord l) - j₀ (c₀.C.coord l)) /
              untiltNorm V (j₀' (c₀.C.definingEquation p)) (j₀ (c₀.C.logFactor l)) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c₀.C j₀ j₀' :=
            Finset.le_sup (f := fun l => untiltNorm V (j₀' (c₀.C.definingEquation p)) (j₀' (c₀.C.coord l) - j₀ (c₀.C.coord l)) /
              untiltNorm V (j₀' (c₀.C.definingEquation p)) (j₀ (c₀.C.logFactor l))) (Finset.mem_univ l)
          have hν0 : c₀.C.logFactor l = c₀.C.coord l := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hl]
          rw [← hcd, hν0, hcongr₀, hcongr₀, hden] at hsup'
          rw [hden]
          exact (div_le_iff₀ hpos).1 hsup'
      have hb1 := ChartDistanceBallPoints.untiltNormLeBoundaryValueMulDist V c₀.n c₀.S hAC c₀.C j₀ j₀' τ₀ τ₀' hj₀ hj₀' hN₀ hd₀
      rw [hcongr₀, ← hcd] at hb1
      have huξ : u (j (c.C.definingEquation p)) ≤ u (j₀ (c₀.C.definingEquation p)) := by
        have : j (c.C.definingEquation p) ∈ Ideal.span {j₀ (c₀.C.definingEquation p)} := by
          rw [← hspP]; exact Ideal.mem_span_singleton_self _
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 this
        rw [← hr, hmul]; exact mul_le_of_le_one_left bot_le (hle1 r)
      have hπle : V.v (∏ l, τ₀ l ^ c₀.C.α l) ≤ V.v (∏ l, τ l ^ c.C.α l) := by
        have hmem : ((∏ l, c₀.xA l ^ c₀.C.α l : c₀.A) : K) ∈
            spanIn (localizationAt c₀.A q₀) {((∏ l, c.xA l ^ c.C.α l : c.A) : K)} := by
          rw [← c.pi _ hR, c₀.pi _ hR₀']; exact Submodule.subset_span rfl
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
        rw [Subalgebra.smul_def] at hr
        obtain ⟨n₁, n₂, hn₂, hrn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hq).1 r.2
        obtain ⟨t₁, ht₁⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι n₁)
        obtain ⟨t₂, ht₂⟩ := Ideal.Quotient.mk_surjective (c₀.fch.ι n₂)
        have hKe2 : ((∏ l, c.xA l ^ c.C.α l : c.A) : K) * (n₁ : K) =
            ((1 : c.A) : K) * (((∏ l, c₀.xA l ^ c₀.C.α l) * n₂ : c₀.A) : K) := by
          rw [hrn] at hr
          rw [OneMemClass.coe_one, one_mul, Subalgebra.coe_mul, ← hr, smul_eq_mul, mul_comm ((n₁ : K) / (n₂ : K)),
            mul_assoc, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hn₂)]
        have hxαι : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) c.C.monomial = c.fch.ι (∏ l, c.xA l ^ c.C.α l) := by
          simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, c.hx]
        have hsm2 : Ideal.Quotient.mk (Ideal.span {c₀.C.definingEquation p}) (c₀.C.monomial * t₂) =
            c₀.fch.ι ((∏ l, c₀.xA l ^ c₀.C.α l) * n₂) := by
          rw [map_mul, map_mul, ht₂]
          congr 1
          simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, c₀.hx]
        have e3 := hP.2 (∏ l, c.xA l ^ c.C.α l) 1 ((∏ l, c₀.xA l ^ c₀.C.α l) * n₂) n₁ c.C.monomial 1
          (c₀.C.monomial * t₂) t₁ hKe2 hxαι h1' hsm2 ht₁
        rw [map_one, one_mul, map_mul] at e3
        obtain ⟨-, hmulP, -, -, -, hle1P, hcongP, -, -, hunitP, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
        have hA1 : untiltNorm V (j (c.C.definingEquation p)) (j c.C.monomial) = V.v (∏ l, τ l ^ c.C.α l) :=
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.untiltNorm_map_prod_coord_pow V hξ c.C j τ hj
        have hA2 : untiltNorm V (j (c.C.definingEquation p)) (j₀ c₀.C.monomial) = V.v (∏ l, τ₀ l ^ c₀.C.α l) :=
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.untiltNorm_map_prod_coord_pow V hξ c₀.C j₀ τ₀ hj₀
        have heq := hcongP _ _ e3
        rw [hmulP, hmulP, hunitP _ (hunit n₂ hn₂ t₂ ht₂), mul_one, hA1, hA2] at heq
        rw [← heq]; exact mul_le_of_le_one_right bot_le (hle1P _)
      have hπi : V.v (∏ l, τ l ^ c.C.α l) ≤ V.v (τ i) := by
        rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        refine (mul_le_of_le_one_right bot_le (Finset.prod_le_one' fun l _ => ?_)).trans ?_
        · rw [map_pow]; exact pow_le_one' (V.le_one _) _
        · rw [map_pow]; exact pow_le_of_le_one bot_le (V.le_one _) hαi
      have hξle : u (j (c.C.definingEquation p)) ≤ V.v (τ i) * V.v cd :=
        huξ.trans (hb1.trans (mul_le_mul_of_nonneg_right (hπle.trans hπi) bot_le))
      have hMle : u M ≤ V.v (τ i) := by
        have : u M = u (j (c.C.coord i) * j₀ s₂ - e * j (c.C.definingEquation p)) := by
          rw [he, sub_sub_cancel, hmul, hunitN _ hC, mul_one]
        rw [this]
        refine (hsub _ _).trans (max_le ?_ ?_)
        · rw [hmul, hunitN _ hB, mul_one, hujt]
        · rw [hmul]
          exact (mul_le_of_le_one_left bot_le (hle1 e)).trans
            (hξle.trans (mul_le_of_le_one_right bot_le hcd1.le))
      rw [hX]
      refine (hsub _ _).trans (max_le ((hadd _ _).trans (max_le ?_ ?_)) ?_)
      · rw [hmul, hmul, hunitN _ hC', hunitN _ hB, mul_one, mul_one]
        exact hMM.trans (mul_le_mul_of_nonneg_left hMle bot_le)
      · rw [hmul]
        calc u M * u (j₀' s₁ * j₀ s₂ - j₀ s₁ * j₀' s₂) ≤ V.v (τ i) * V.v cd := mul_le_mul' hMle hCB
          _ = V.v cd * V.v (τ i) := mul_comm _ _
      · rw [hmul, hmul, hunitN _ hB', mul_one]
        calc u e * u (j (c.C.definingEquation p)) ≤ u (j (c.C.definingEquation p)) := mul_le_of_le_one_left bot_le (hle1 e)
          _ ≤ V.v (τ i) * V.v cd := hξle
          _ = V.v cd * V.v (τ i) := mul_comm _ _
    · have hν : c.C.logFactor i = 1 := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, hi]
      rw [hν, map_one, hunitN 1 isUnit_one, div_one]
      exact hJdle _ (FRc Jd hξJd hξ'Jd hlip' (c.xA i) (c.C.coord i) (c.hx i).symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

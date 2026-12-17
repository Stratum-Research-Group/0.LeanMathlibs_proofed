import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ChartFreeNearness
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace MaxByValuation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def maxByValuation (V : PerfectCompleteValuation p O) (a b : O) : O := if V.v a ≤ V.v b then b else a

theorem le_maxByValuation_left (V : PerfectCompleteValuation p O) (a b : O) : V.v a ≤ V.v (maxByValuation V a b) := by
  unfold maxByValuation; split_ifs with h
  · exact h
  · exact le_rfl

theorem le_maxByValuation_right (V : PerfectCompleteValuation p O) (a b : O) : V.v b ≤ V.v (maxByValuation V a b) := by
  unfold maxByValuation; split_ifs with h
  · exact le_rfl
  · exact (not_le.mp h).le

theorem maxByValuation_lt_one (V : PerfectCompleteValuation p O) {a b : O} (ha : V.v a < 1) (hb : V.v b < 1) : V.v (maxByValuation V a b) < 1 := by
  unfold maxByValuation; split_ifs <;> assumption

theorem mem_span_singleton_of_valuation_le (V : PerfectCompleteValuation p O) {x a ϖ : O} (hx : x ∈ Ideal.span {a}) (h : V.v a ≤ V.v ϖ) :
    x ∈ Ideal.span {ϖ} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  exact (V.dvd_of_le a ϖ h).trans hx

theorem untiltRingNorm_mk_le (V : PerfectCompleteValuation p O) {ξ y : WittVector p O} {c : O}
    (hy : y ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ y) ≤ V.v c := by
  unfold untiltRingNorm untiltNorm
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨c, ?_, rfl⟩
  have h := Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {ξ})) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _ y)
  have hd := Ideal.Quotient.eq.mp h
  have hle : Ideal.span {ξ} ≤ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.span_mono (by simp)
  have := Ideal.add_mem _ (hle hd) hy
  rwa [sub_add_cancel] at this

theorem mk_mem_span_singleton_of_mem_span_pair {ξ t y : WittVector p O} (h : y ∈ Ideal.span ({t, ξ} : Set (WittVector p O))) :
    Ideal.Quotient.mk (Ideal.span {ξ}) y ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) t} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp h
  rw [map_add, map_mul, map_mul, Ideal.Quotient.mk_singleton_self, mul_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem mem_span_teichmuller_of_constantCoeff_mem {ϖ : O} {ξ : WittVector p O} (a : O) (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) (ha : a ∈ Ideal.span {ϖ})
    {x : WittVector p O} (hx : WittVector.constantCoeff x ∈ Ideal.span {ϖ}) :
    x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ha
  have hp : x - WittVector.teichmuller p (c * ϖ) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, ← hc, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  set I := Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O))
  have ht : WittVector.teichmuller p ϖ ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hξI : ξ ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hpw : (p : WittVector p O) * w ∈ I := by
    have e : (p : WittVector p O) * w = ξ - WittVector.teichmuller p d * WittVector.teichmuller p ϖ := by
      rw [hξ, ← map_mul, hd]; ring
    rw [e]; exact I.sub_mem hξI (I.mul_mem_left _ ht)
  have hpI : (p : WittVector p O) ∈ I := by
    obtain ⟨u, rfl⟩ := hw
    have := I.mul_mem_right (↑u⁻¹ : WittVector p O) hpw
    rwa [mul_assoc, Units.mul_inv, mul_one] at this
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hp
  have hx' : x = e * p + WittVector.teichmuller p c * WittVector.teichmuller p ϖ := by
    rw [he, ← map_mul]; ring
  rw [hx']
  exact I.add_mem (I.mul_mem_left _ hpI) (I.mul_mem_left _ ht)

noncomputable def monomialValue {n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S) (τ₀ : Fin n → O) : O :=
  ∏ i, τ₀ i ^ C.α i

section
variable {n : ℕ} {S : Type w} [CommRing S] {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j : S →+* WittVector p O}
  {τ₀ : Fin n → O}

theorem exists_monomial_eq_teichmuller_mul (hj : IsLift V C j τ₀) :
    ∃ W : WittVector p O, j C.monomial = WittVector.teichmuller p (monomialValue C τ₀) * W := by
  have key : ∀ i, ∃ W : WittVector p O,
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i ^ C.α i) * W := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, _, hw⟩ := hj.1 i hi
      exact ⟨w ^ C.α i, by rw [hw, mul_pow, map_pow]⟩
    · exact ⟨1, by rw [C.α_zero i hi, pow_zero, pow_zero, map_one, one_mul]⟩
  choose W hW using key
  refine ⟨∏ i, W i, ?_⟩
  rw [StrictLogChart.monomial, monomialValue, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [map_pow, hW])

theorem constantCoeff_monomial_mem_span (hj : IsLift V C j τ₀) :
    WittVector.constantCoeff (j C.monomial) ∈ Ideal.span {monomialValue C τ₀} := by
  obtain ⟨W, hW⟩ := exists_monomial_eq_teichmuller_mul hj
  rw [hW, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem constantCoeff_definingEquation_mem_span (hj : IsLift V C j τ₀) :
    WittVector.constantCoeff (j (C.definingEquation p)) ∈ Ideal.span {monomialValue C τ₀} := by
  rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, map_sub, map_mul, map_natCast, CharP.cast_eq_zero, zero_sub]
  exact neg_mem (Ideal.mul_mem_right _ _ (constantCoeff_monomial_mem_span hj))

end
end MaxByValuation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem chartFreeNearSymm (V : PerfectCompleteValuation p O) : ChartFreeNearSymm.{u, w} V := by
  intro Aa _ πI ξP ηP ξQ ηQ ⟨ϖ, h1, h2, h3, h4⟩
  refine ⟨ϖ, h1, h3, h2, fun a wQ wP hQ hP => ?_⟩
  rw [← neg_sub]
  exact neg_mem (h4 a wP wQ hP hQ)

theorem MaxByValuation.add_mul_add_mul_sub_mem {I : Ideal O} (a a' b b' c c' d d' e e' : O) (h1 : a - a' ∈ I) (hb : b ∈ I) (hb' : b' ∈ I)
    (hd : d ∈ I) (hd' : d' ∈ I) : (a' + b' * c' + e' * d') - (a + b * c + e * d) ∈ I := by
  have : (a' + b' * c' + e' * d') - (a + b * c + e * d) = -(a - a') + c' * b' + e' * d' - c * b - e * d := by ring
  rw [this]
  exact I.sub_mem (I.sub_mem (I.add_mem (I.add_mem (I.neg_mem h1) (I.mul_mem_left _ hb')) (I.mul_mem_left _ hd'))
    (I.mul_mem_left _ hb)) (I.mul_mem_left _ hd)

theorem chartNearIffChartFreeNear (V : PerfectCompleteValuation p O) : ChartNearIffChartFreeNear.{u, w} V := by
  intro _ n S _ C R _ πI ch j j' τ₀ τ₀' hj hj' _ hd' ηP ηQ hP hQ
  constructor
  · rintro ⟨ϖ, hϖ, hs⟩
    have hl0 : V.v (monomialValue C τ₀) ≤ V.v (maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀'))) :=
      (le_maxByValuation_left V _ _).trans (le_maxByValuation_right V _ _)
    have hl0' : V.v (monomialValue C τ₀') ≤ V.v (maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀'))) :=
      (le_maxByValuation_right V _ _).trans (le_maxByValuation_right V _ _)
    refine ⟨maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀')), maxByValuation_lt_one V hϖ (maxByValuation_lt_one V hj.2.2 hj'.2.2), ?_, ?_, ?_⟩
    · intro x hx
      have hx' : ch.ι x ∈ πI.map ch.ι := Ideal.mem_map_of_mem _ hx
      rw [ch.hπ] at hx'
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx'
      obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [hP x (s' * C.monomial) (by rw [map_mul]; exact hc)]
      obtain ⟨W, hW⟩ := exists_monomial_eq_teichmuller_mul hj
      refine (untiltRingNorm_mk_le V ?_).trans hl0
      rw [map_mul, hW, ← mul_assoc, mul_comm (j s'), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · intro x hx
      have hx' : ch.ι x ∈ πI.map ch.ι := Ideal.mem_map_of_mem _ hx
      rw [ch.hπ] at hx'
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx'
      obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [hQ x (s' * C.monomial) (by rw [map_mul]; exact hc)]
      obtain ⟨W, hW⟩ := exists_monomial_eq_teichmuller_mul hj'
      refine (untiltRingNorm_mk_le V ?_).trans hl0'
      rw [map_mul, hW, ← mul_assoc, mul_comm (j' s'), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · intro a wP wQ hwP hwQ
      obtain ⟨s, hsa⟩ := Ideal.Quotient.mk_surjective (ch.ι a)
      rw [hP a s hsa] at hwP
      rw [hQ a s hsa] at hwQ
      obtain ⟨e1, he1⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hwP)
      obtain ⟨e2, he2⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hwQ)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hs s)
      obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [RingHom.comp_apply, ← map_mul, ← map_sub] at hc
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hc.symm)
      have heq : wP - wQ = e1 * j (C.definingEquation p) - e2 * j' (C.definingEquation p) - c' * WittVector.teichmuller p ϖ -
          d * j' (C.definingEquation p) := by linear_combination -he1 + he2 + hd
      set ϖ' := maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀'))
      have hP0 : WittVector.constantCoeff (j (C.definingEquation p)) ∈ Ideal.span {ϖ'} := mem_span_singleton_of_valuation_le V (constantCoeff_definingEquation_mem_span hj) hl0
      have hQ0 : WittVector.constantCoeff (j' (C.definingEquation p)) ∈ Ideal.span {ϖ'} :=
        mem_span_singleton_of_valuation_le V (constantCoeff_definingEquation_mem_span hj') hl0'
      have hϖ0 : WittVector.constantCoeff (WittVector.teichmuller p ϖ) ∈ Ideal.span {ϖ'} := by
        rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
        exact mem_span_singleton_of_valuation_le V (Ideal.subset_span rfl) (le_maxByValuation_left V _ _)
      rw [← map_sub, heq, map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul]
      set I := Ideal.span {ϖ'}
      exact I.sub_mem (I.sub_mem (I.sub_mem (I.mul_mem_left _ hP0) (I.mul_mem_left _ hQ0)) (I.mul_mem_left _ hϖ0))
        (I.mul_mem_left _ hQ0)
  · rintro ⟨ϖ, hϖ, -, -, hc⟩
    have hl0 : V.v (monomialValue C τ₀) ≤ V.v (maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀'))) :=
      (le_maxByValuation_left V _ _).trans (le_maxByValuation_right V _ _)
    have hl0' : V.v (monomialValue C τ₀') ≤ V.v (maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀'))) :=
      (le_maxByValuation_right V _ _).trans (le_maxByValuation_right V _ _)
    refine ⟨maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀')), maxByValuation_lt_one V hϖ (maxByValuation_lt_one V hj.2.2 hj'.2.2), fun s => ?_⟩
    set ϖ' := maxByValuation V ϖ (maxByValuation V (monomialValue C τ₀) (monomialValue C τ₀'))
    obtain ⟨aQ, w, _, hw, hξ⟩ := hd'
    have haQ : aQ = WittVector.constantCoeff (j' (C.definingEquation p)) := by
      rw [hξ, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
        WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    have haQ' : aQ ∈ Ideal.span {ϖ'} := by rw [haQ]; exact mem_span_singleton_of_valuation_le V (constantCoeff_definingEquation_mem_span hj') hl0'
    obtain ⟨r, y, hry⟩ := (ch.modπ 1).1 s
    obtain ⟨sr, hsr⟩ := Ideal.Quotient.mk_surjective (ch.ι r)
    rw [← hsr, ← map_sub] at hry
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hry)
    have hs_eq : s = sr + C.monomial * y + z * C.definingEquation p := by linear_combination -hz
    have hcr := hc r (j sr) (j' sr) (hP r sr hsr).symm (hQ r sr hsr).symm
    have hcc : WittVector.constantCoeff (j' s - j s) ∈ Ideal.span {ϖ'} := by
      rw [hs_eq, map_sub]
      simp only [map_add, map_mul]
      exact MaxByValuation.add_mul_add_mul_sub_mem _ _ _ _ _ _ _ _ _ _ (mem_span_singleton_of_valuation_le V hcr (le_maxByValuation_left V _ _))
        (mem_span_singleton_of_valuation_le V (constantCoeff_monomial_mem_span hj) hl0) (mem_span_singleton_of_valuation_le V (constantCoeff_monomial_mem_span hj') hl0')
        (mem_span_singleton_of_valuation_le V (constantCoeff_definingEquation_mem_span hj) hl0) (mem_span_singleton_of_valuation_le V (constantCoeff_definingEquation_mem_span hj') hl0')
    rw [RingHom.comp_apply, ← map_sub]
    exact mk_mem_span_singleton_of_mem_span_pair (mem_span_teichmuller_of_constantCoeff_mem aQ w hw hξ haQ' hcc)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] {D : MixedCharValuedField p e kF}

theorem MixedCharValuedField.isValue_zero (D : MixedCharValuedField p e kF) : D.IsValue 0 := ⟨1, by simp⟩

theorem MixedCharValuedField.ValueSection.toFun_zero (s : D.ValueSection) : s.s 0 = 1 := by
  have h1 := s.s_add 0 0 D.isValue_zero D.isValue_zero
  have h2 := s.s_val 0 D.isValue_zero
  have h3 : s.s 0 ≠ 0 := by
    intro h
    rw [h, map_zero, NNReal.coe_zero, neg_zero, Real.exp_zero] at h2
    exact zero_ne_one h2
  rw [add_zero] at h1
  exact mul_left_cancel₀ h3 (show s.s 0 * s.s 0 = s.s 0 * 1 by rw [mul_one]; exact h1.symm)

end

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {kF κ : Type u} [Field kF] [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
  {D : MixedCharValuedField p e kF} {s : D.ValueSection} {ι : kF →+* κ}

theorem isMatchedPair_mul (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (he : 0 < e) {x x' : D.F} {y y' : TeichmullerSeries p e κ} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : IsMatchedPair D s ι x y) (h' : IsMatchedPair D s ι x' y') : y * y' ≠ 0 ∧ IsMatchedPair D s ι (x * x') (y * y') := by
  rcases h with ⟨-, h0⟩ | ⟨-, hv, u, hu, hl⟩
  · exact absurd h0 hy
  rcases h' with ⟨-, h0⟩ | ⟨-, hv', u', hu', hl'⟩
  · exact absurd h0 hy'
  have hne : y * y' ≠ 0 := (h3 p e he κ y y' hy hy').1
  have hord : (y * y').order = y.order + y'.order := (h3 p e he κ y y' hy hy').2.1
  have hlc : (y * y').leadingCoeff = y.leadingCoeff * y'.leadingCoeff := (h3 p e he κ y y' hy hy').2.2.1
  refine ⟨hne, Or.inr ⟨hne, ?_, u * u', ?_, ?_⟩⟩
  · rw [map_mul, NNReal.coe_mul, hv, hv', hord, ← Real.exp_add]
    congr 1
    ring
  · rw [hord, s.s_add _ _ ⟨x, hv⟩ ⟨x', hv'⟩, ← hu, ← hu']
    push_cast
    ring
  · rw [map_mul, map_mul, hl, hl', hlc]

theorem isometryOfIsMatchedPair_of_zeroAndOneEqSingle (h01 : ZeroAndOneEqSingle.{u}) : IsometryOfIsMatchedPair.{u} := by
  intro p _ e he kF κ _ _ _ _ _ D s ι j hj
  have h0 : (0 : TeichmullerSeries p e κ) = zeroSeries := (h01 p e he κ).1
  refine ⟨fun x => ?_, fun u => ?_⟩
  · rcases hj x with ⟨hx, hy⟩ | ⟨hy, hv, -⟩
    · rw [hy, hx, norm_zero, map_zero, NNReal.coe_zero]
    · rw [NormedFieldModel.norm_def, if_neg hy, hv]
  · rcases hj (u : D.F) with ⟨hx, hy⟩ | ⟨hy, hv, u', hu', hl⟩
    · have hu : u = 0 := Subtype.ext hx
      rw [hy, hu, map_zero, map_zero, h0]
      rfl
    · rcases (show D.v (u : D.F) ≤ 1 from u.2).lt_or_eq with hlt | heq
      · have hpos : 0 < (j (u : D.F)).order := by
          have h1 : Real.exp (-(j (u : D.F)).order) < 1 := by
            rw [← hv]
            exact_mod_cast hlt
          rw [Real.exp_lt_one_iff] at h1
          linarith
        rw [(D.ρ_ker u).2 hlt, map_zero]
        exact HahnSeries.coeff_eq_zero_of_lt_order hpos
      · have hord : (j (u : D.F)).order = 0 := by
          rw [heq, NNReal.coe_one] at hv
          have h1 := (Real.exp_eq_one_iff _).1 hv.symm
          linarith
        rw [hord, s.toFun_zero, mul_one] at hu'
        have h2 : u' = u := Subtype.ext hu'
        rw [← h2, hl, h2]
        change _ = (j (u : D.F)).coeff (j (u : D.F)).order
        rw [hord]

theorem norm_intCast_le_one_and_coeff_zero (hU : IsUltrametricDistOfField.{u}) (hR : ResidueCoeffZeroRingHom.{u}) (he : 0 < e) (n : ℤ) :
    ‖(n : TeichmullerSeries p e κ)‖ ≤ 1 ∧ (n : TeichmullerSeries p e κ).coeff 0 = (n : κ) := by
  have := hU p e he κ
  have hn : ∀ n : ℤ, ‖(n : TeichmullerSeries p e κ)‖ ≤ 1 := fun n => IsUltrametricDist.norm_intCast_le_one _ n
  obtain ⟨hadd, hker, hone, -⟩ := hR p e he κ
  refine ⟨hn n, ?_⟩
  induction n using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, Int.cast_zero]
    exact (hker 0 (by simp)).2 (by simp)
  | succ i ih =>
    have h1 := (hadd ((i : ℤ) : TeichmullerSeries p e κ) 1 (hn i) (by simp)).1
    rw [Int.cast_add, Int.cast_one, h1, ih, hone, Int.cast_add, Int.cast_one]
  | pred i ih =>
    have h1 := (hadd ((-(i : ℤ) - 1 : ℤ) : TeichmullerSeries p e κ) 1 (hn _) (by simp)).1
    have h2 : (((-(i : ℤ) - 1 : ℤ) : TeichmullerSeries p e κ) + 1) = ((-(i : ℤ) : ℤ) : TeichmullerSeries p e κ) := by
      push_cast
      ring
    rw [h2, ih, hone] at h1
    rw [eq_sub_of_add_eq h1.symm]
    push_cast
    ring

theorem order_natCast_p_eq_and_leadingCoeff_eq_one (h01 : ZeroAndOneEqSingle.{u}) (hsm : SingleMulSingle.{u}) (he : 0 < e) :
    (p : TeichmullerSeries p e κ) ≠ 0 ∧ (p : TeichmullerSeries p e κ).order = e ∧ (p : TeichmullerSeries p e κ).leadingCoeff = 1 := by
  have h0 : (0 : TeichmullerSeries p e κ) = zeroSeries := (h01 p e he κ).1
  have hp : (single e 1 : TeichmullerSeries p e κ) = (p : TeichmullerSeries p e κ) := (hsm p e he κ).2
  have hord : (single e (1 : κ) : TeichmullerSeries p e κ).order = e := HahnSeries.order_single one_ne_zero
  have hc : (single e (1 : κ) : TeichmullerSeries p e κ).coeff e = 1 := HahnSeries.coeff_single_same e 1
  rw [← hp]
  refine ⟨fun h => ?_, hord, ?_⟩
  · rw [h, h0] at hc
    exact zero_ne_one (show (0 : κ) = 1 from hc)
  · change (single e (1 : κ) : TeichmullerSeries p e κ).coeff _ = 1
    rw [hord, hc]

theorem isMatchedPair_intCast_of_not_dvd (hU : IsUltrametricDistOfField.{u}) (hR : ResidueCoeffZeroRingHom.{u}) (he : 0 < e) (D : MixedCharValuedField p e kF) (s : D.ValueSection) (ι : kF →+* κ)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) : (u : TeichmullerSeries p e κ) ≠ 0 ∧ IsMatchedPair D s ι (u : D.F) (u : TeichmullerSeries p e κ) := by
  obtain ⟨hn, hc⟩ := norm_intCast_le_one_and_coeff_zero (p := p) (e := e) (κ := κ) hU hR he u
  have hκ : (u : κ) ≠ 0 := fun h => hu ((CharP.intCast_eq_zero_iff κ p u).1 h)
  have hker := (hR p e he κ).2.1 (u : TeichmullerSeries p e κ) hn
  have hn1 : ‖(u : TeichmullerSeries p e κ)‖ = 1 := le_antisymm hn (not_lt.1 fun h => hκ (by rw [← hc]; exact hker.2 h))
  have hne : (u : TeichmullerSeries p e κ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hn1
    exact zero_ne_one hn1
  have hord : (u : TeichmullerSeries p e κ).order = 0 := by
    rw [NormedFieldModel.norm_def, if_neg hne, Real.exp_eq_one_iff] at hn1
    linarith
  have hρ : ι (D.ρ (u : D.v.integer)) = (u : κ) := by rw [map_intCast, map_intCast]
  have hcast : ((u : D.v.integer) : D.F) = (u : D.F) := by simp
  have hv : D.v ((u : D.v.integer) : D.F) = 1 :=
    le_antisymm (u : D.v.integer).2 (not_lt.1 fun h => hκ (by rw [← hρ, (D.ρ_ker _).2 h, map_zero]))
  refine ⟨hne, Or.inr ⟨hne, ?_, (u : D.v.integer), ?_, ?_⟩⟩
  · rw [hord, neg_zero, Real.exp_zero, ← hcast, hv, NNReal.coe_one]
  · rw [hord, s.toFun_zero, mul_one, hcast]
  · rw [hρ]
    change _ = (u : TeichmullerSeries p e κ).coeff (u : TeichmullerSeries p e κ).order
    rw [hord, hc]

theorem isMatchedPair_natCast_p_pow (h01 : ZeroAndOneEqSingle.{u}) (hsm : SingleMulSingle.{u}) (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (hU : IsUltrametricDistOfField.{u}) (hR : ResidueCoeffZeroRingHom.{u}) (he : 0 < e)
    (D : MixedCharValuedField p e kF) (s : D.ValueSection) (ι : kF →+* κ) (m : ℕ) :
    (p : TeichmullerSeries p e κ) ^ m ≠ 0 ∧ IsMatchedPair D s ι ((p : D.F) ^ m) ((p : TeichmullerSeries p e κ) ^ m) := by
  obtain ⟨hp0, hpo, hpl⟩ := order_natCast_p_eq_and_leadingCoeff_eq_one (p := p) (e := e) (κ := κ) h01 hsm he
  induction m with
  | zero =>
    have h1 := isMatchedPair_intCast_of_not_dvd hU hR he D s ι 1 (Nat.prime_iff_prime_int.1 Fact.out).not_dvd_one
    simpa using h1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine isMatchedPair_mul h3 he ih.1 hp0 ih.2 (Or.inr ⟨hp0, ?_, 1, ?_, ?_⟩)
    · rw [hpo]
      exact D.v_p
    · rw [hpo, s.s_e]
      simp
    · rw [map_one, map_one, hpl]

end

theorem intCastMatched_of_existsSubringCoeffSupportSet (h01 : ZeroAndOneEqSingle.{u}) (hsm : SingleMulSingle.{u}) (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) (hU : IsUltrametricDistOfField.{u}) (hR : ResidueCoeffZeroRingHom.{u})
    (hS : ExistsSubringCoeffSupportSet.{u}) : IntCastMatched.{u} := by
  intro p _ e he kF κ _ _ _ _ _ D s ι G A heG n
  constructor
  · by_cases hn : n = 0
    · subst hn
      exact Or.inl ⟨by simp, by simp⟩
    · have hfin : FiniteMultiplicity (p : ℤ) n :=
        Int.finiteMultiplicity_iff.2 ⟨by simpa using (Fact.out : p.Prime).ne_one, hn⟩
      obtain ⟨c, hc, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
      generalize multiplicity (p : ℤ) n = m at hc
      subst hc
      have h1 := isMatchedPair_natCast_p_pow h01 hsm h3 hU hR he D s ι m
      have h2 := isMatchedPair_intCast_of_not_dvd hU hR he D s ι c hnd
      have h4 := (isMatchedPair_mul h3 he h1.1 h2.1 h1.2 h2.2).2
      push_cast
      exact h4
  · obtain ⟨S, hSeq⟩ := hS p e he κ G (Int.castRingHom κ).range heG (by
      rintro _ ⟨k, rfl⟩
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      have h1 := map_intCast (frobenius κ p) k
      rw [frobenius_def] at h1
      simpa using h1)
    have h1 : (n : TeichmullerSeries p e κ) ∈ S := intCast_mem S n
    have h2 : (n : TeichmullerSeries p e κ) ∈ (coeffSupportSet G (Int.castRingHom κ).range : Set (TeichmullerSeries p e κ)) := by
      rw [← hSeq]
      exact h1
    intro g
    obtain ⟨⟨k, hk⟩, h3⟩ := h2 g
    refine ⟨?_, h3⟩
    rw [← hk]
    exact intCast_mem A k

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

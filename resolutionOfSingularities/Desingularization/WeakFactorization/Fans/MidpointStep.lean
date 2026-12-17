import Desingularization.WeakFactorization.Fans.MidpointCentreData.MidpointInvariant
import Desingularization.WeakFactorization.Fans.MaximalConesOfStar
import Desingularization.WeakFactorization.Fans.MultiplicityReplacement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem toLex_quadruple_zero_le (x : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) :
    toLex ((0 : ℕ), toLex ((0 : ℕ), toLex ((0 : ℕ), (0 : ℕ)))) ≤ x := by
  obtain ⟨a, b, c, d⟩ := x
  show toLex ((0 : ℕ), toLex ((0 : ℕ), toLex ((0 : ℕ), (0 : ℕ)))) ≤ toLex (a, toLex (b, toLex (c, d)))
  rw [Prod.Lex.toLex_le_toLex]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Or.inr ⟨rfl, toLex_triple_zero_le b c d⟩
  · exact Or.inl ha

theorem not_isPrimitive_zero {k : ℕ} : ¬ IsPrimitive (0 : Fin k → ℤ) := by
  intro h
  unfold IsPrimitive at h
  have h0 : Finset.univ.gcd (0 : Fin k → ℤ) = 0 := Finset.gcd_eq_zero_iff.mpr (fun _ _ => rfl)
  rw [h0] at h
  exact absurd h (by norm_num)

theorem projection_ne_zero_of_stronglyConvexProjection {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones)
    {w : Fin (m + 1) → ℤ} (hw : w ∈ σ) : projInt w ≠ 0 := by
  intro h0
  have hmem : toRatVec w ∈ rationalCone σ := by
    refine ⟨fun x => if x = w then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos hw]
    rfl
  have hp : projRat (toRatVec w) = - projRat (toRatVec w) := by
    rw [← toRatVec_projInt, h0, toRatVec_zero, neg_zero]
  have hw0 : toRatVec w = 0 := (hc σ hσ _ hmem _ hmem hp).1
  have : w = 0 := toRatVec_injective (hw0.trans toRatVec_zero.symm)
  exact not_isPrimitive_zero (this ▸ S.isPrimitive σ hσ w hw)

theorem coneInvariant_le_fanInvariant {S : SimplicialFan (m + 1)} {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ maximalCones S) : coneInvariant η ≤ fanInvariant S := by
  have hmem : coneInvariant η ∈ (maximalCones S).image coneInvariant := Finset.mem_image_of_mem _ hη
  unfold fanInvariant
  rw [dif_pos ⟨_, hmem⟩]
  exact Finset.le_max' _ _ hmem

theorem fanInvariant_le {S : SimplicialFan (m + 1)} {x : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ} (h : ∀ ζ ∈ maximalCones S, coneInvariant ζ ≤ x) : fanInvariant S ≤ x := by
  unfold fanInvariant
  split_ifs with hne
  · refine Finset.max'_le _ _ _ ?_
    intro y hy
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.mp hy
    exact h ζ hζ
  · exact toLex_quadruple_zero_le x

private theorem exists_midpointCentreData {S S' : SimplicialFan (m + 1)} {τ : Finset (Fin (m + 1) → ℤ)} {q : Fin m → ℤ}
    {v : Fin (m + 1) → ℤ} (hS : HasStronglyConvexProjection S) (hne : τ.Nonempty) (hτi : ProjectionIndependent τ)
    (hpar : InOpenParallelogram τ q) (hcen : IsParallelogramCentre τ q v) (hstar : IsStarSubdivision S' S τ v) :
    ∃ (a : (Fin (m + 1) → ℤ) → ℚ) (s : ℚ), ∀ κ ∈ S.cones, τ ⊆ κ → MidpointCentreData κ τ v a s := by
  obtain ⟨a, ha, hq⟩ := hpar
  obtain ⟨-, -, t, ht, hvt⟩ := hcen
  have hq0 : toRatVec q ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hne
    have hsum : ∑ w ∈ τ, a w • toRatVec (primitivePart (projInt w)) = 0 := by rw [← hq]; exact h0
    exact (ha u hu).1.ne' (hτi.coeff_eq_zero hsum u hu)
  have hpv : projInt v ≠ 0 := by
    intro h0
    apply hq0
    have h1 : projRat (toRatVec v) = 0 := by rw [← toRatVec_projInt, h0, toRatVec_zero]
    rw [h1] at hvt
    exact (smul_eq_zero.mp hvt.symm).resolve_left ht.ne'
  have hgpos : (0 : ℤ) < Finset.univ.gcd (projInt v) := gcd_pos_of_ne_zero hpv
  have hgv : projRat (toRatVec v) = ((Finset.univ.gcd (projInt v) : ℤ) : ℚ) • toRatVec (primitivePart (projInt v)) := by
    rw [← toRatVec_projInt]; exact toRatVec_eq_gcd_smul_primitivePart _
  have hqpp : toRatVec q = (((Finset.univ.gcd (projInt v) : ℤ) : ℚ) / t) • toRatVec (primitivePart (projInt v)) := by
    have h2 : t • toRatVec q = ((Finset.univ.gcd (projInt v) : ℤ) : ℚ) • toRatVec (primitivePart (projInt v)) :=
      hvt.symm.trans hgv
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  obtain ⟨n, hn⟩ := exists_int_of_cast_eq_smul_primitive (isPrimitive_primitivePart hpv) hqpp
  have hnpos : (0 : ℚ) < n := by
    rw [← hn]; exact div_pos (by exact_mod_cast hgpos) ht
  have hn1 : (1 : ℚ) ≤ n := by
    have h3 : (0 : ℤ) < n := by exact_mod_cast hnpos
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have hspos : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr hnpos
  have hs1 : (n : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hpp : toRatVec (primitivePart (projInt v)) =
      ∑ w ∈ τ, ((n : ℚ)⁻¹ * a w) • toRatVec (primitivePart (projInt w)) := by
    have h4 : toRatVec q = (n : ℚ) • toRatVec (primitivePart (projInt v)) := by rw [hqpp, hn]
    calc toRatVec (primitivePart (projInt v)) = (n : ℚ)⁻¹ • toRatVec q := by
          rw [h4, smul_smul, inv_mul_cancel₀ hnpos.ne', one_smul]
      _ = _ := by
          rw [hq, Finset.smul_sum]
          simp_rw [smul_smul]
  have hvτ : v ∉ τ := by
    intro hvτ
    have hsum : ∑ w ∈ τ, ((if w = v then (1 : ℚ) else 0) - (n : ℚ)⁻¹ * a w) • toRatVec (primitivePart (projInt w)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos hvτ]
      rw [← hpp, sub_self]
    have key : (if v = v then (1 : ℚ) else 0) - (n : ℚ)⁻¹ * a v = 0 := hτi.coeff_eq_zero hsum v hvτ
    rw [if_pos rfl] at key
    have h5 : (n : ℚ)⁻¹ * a v < 1 :=
      calc (n : ℚ)⁻¹ * a v < (n : ℚ)⁻¹ * 1 := mul_lt_mul_of_pos_left (ha v hvτ).2 hspos
        _ ≤ 1 := by rw [mul_one]; exact hs1
    linarith
  refine ⟨a, (n : ℚ)⁻¹, fun κ hκ hτκ => ?_⟩
  refine
    { linearIndependent := S.linearIndependent κ hκ
      projection_ne_zero := fun w hw => projection_ne_zero_of_stronglyConvexProjection hS hκ hw
      face_subset := hτκ
      coeff_pos_lt_one := ha
      scale_pos := hspos
      scale_le_one := hs1
      centre_eq_sum := hpp
      centre_not_mem := ?_
      projection_centre_ne_zero := hpv
      face_projectionIndependent := hτi }
  intro hvκ
  have h6 : ({v} : Finset (Fin (m + 1) → ℤ)) ∈ S.cones :=
    S.subset_mem κ hκ {v} (Finset.singleton_subset_iff.mpr hvκ)
  have h7 : ¬ τ ⊆ {v} := by
    intro hsub
    obtain ⟨x, hx⟩ := hne
    have hxv : x = v := Finset.mem_singleton.mp (hsub hx)
    exact hvτ (hxv ▸ hx)
  exact hstar.centre_not_mem h6 h7 (Finset.mem_singleton_self v)

theorem midpoint_step_of_replacementFormula (hR : MultiplicityReplacementFormula) : MidpointStep := by
  intro m S S' τ q v hS hτ hne hτi hcod hpar hcen hstar
  obtain ⟨a, s, hD⟩ := exists_midpointCentreData hS hne hτi hpar hcen hstar
  have hnew : ∀ κ ∈ maximalCones S, τ ⊆ κ → ∀ u ∈ τ,
      coneInvariant (insert v (κ.erase u)) ≤ coneInvariant κ ∧
      (coneInvariant (insert v (κ.erase u)) = coneInvariant κ → ¬ ProjectionIndependent κ ∧ maxMultiplicityCount κ ≤ 1 ∧
        κ.erase u ∈ (maximalIndependentSubsets κ).filter
          (fun γ => projectionMultiplicity γ = maxSubsetMultiplicity κ)) := by
    intro κ hκ hτκ u hu
    have hκS := (mem_maximalCones.mp hκ).1
    exact (hD κ hκS hτκ).coneInvariant_insert_erase_le hR (fun hd => hcod κ hκS hτκ hd) hu
      (S'.linearIndependent _ (hstar.insert_erase_mem hκS hτκ hu))
  have hone : ∀ κ ∈ maximalCones S, τ ⊆ κ →
      (τ.filter (fun u => coneInvariant (insert v (κ.erase u)) = coneInvariant κ)).card ≤ 1 := by
    intro κ hκ hτκ
    rw [Finset.card_le_one]
    intro u hu u' hu'
    rw [Finset.mem_filter] at hu hu'
    obtain ⟨-, h1, h2⟩ := (hnew κ hκ hτκ u hu.1).2 hu.2
    obtain ⟨-, -, h2'⟩ := (hnew κ hκ hτκ u' hu'.1).2 hu'.2
    unfold maxMultiplicityCount at h1
    have heq : κ.erase u = κ.erase u' := Finset.card_le_one.mp h1 _ h2 _ h2'
    by_contra hne'
    have h3 : u' ∈ κ.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne', hτκ hu'.1⟩
    rw [heq] at h3
    exact (Finset.mem_erase.mp h3).1 rfl
  have hzero : ∀ η ∈ maximalCones S, ∀ γ ∈ maximalIndependentSubsets η, τ ⊆ γ →
      projectionMultiplicity γ = maxSubsetMultiplicity η →
      (τ.filter (fun u => coneInvariant (insert v (η.erase u)) = coneInvariant η)).card = 0 := by
    intro η hη γ hγ hτγ hγm
    have hγη : γ ⊆ η := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hequ
    obtain ⟨-, h1, h2⟩ := (hnew η hη (hτγ.trans hγη) u hu).2 hequ
    unfold maxMultiplicityCount at h1
    have h3 : η.erase u = γ := Finset.card_le_one.mp h1 _ h2 γ (Finset.mem_filter.mpr ⟨hγ, hγm⟩)
    have h4 : u ∈ η.erase u := by rw [h3]; exact hτγ hu
    exact (Finset.mem_erase.mp h4).1 rfl
  have hle : fanInvariant S' ≤ fanInvariant S := by
    apply fanInvariant_le
    intro ζ hζ
    rw [maximalCones_of_isStarSubdivision hstar] at hζ
    rcases Finset.mem_union.mp hζ with h | h
    · exact coneInvariant_le_fanInvariant (Finset.mem_filter.mp h).1
    · obtain ⟨κ, hκ, hζ'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hκm, hτκ⟩ := Finset.mem_filter.mp hκ
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hζ'
      exact (hnew κ hκm hτκ u hu).1.trans (coneInvariant_le_fanInvariant hκm)
  have hcount : fanInvariant S' = fanInvariant S →
      ((maximalCones S').filter (fun η => coneInvariant η = fanInvariant S')).card ≤
        ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).card ∧
      ((∃ η ∈ maximalCones S, coneInvariant η = fanInvariant S ∧ ∃ γ ∈ maximalIndependentSubsets η, τ ⊆ γ ∧
          projectionMultiplicity γ = maxSubsetMultiplicity η) →
        ((maximalCones S').filter (fun η => coneInvariant η = fanInvariant S')).card <
          ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).card) := by
    intro heq
    have hsub : (maximalCones S').filter (fun η => coneInvariant η = fanInvariant S') ⊆
        ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => ¬ τ ⊆ κ) ∪
        (((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ)).biUnion
          (fun κ => (τ.filter (fun u => coneInvariant (insert v (κ.erase u)) = coneInvariant κ)).image
            (fun u => insert v (κ.erase u))) := by
      intro ζ hζ
      rw [Finset.mem_filter] at hζ
      obtain ⟨hζm, hζc⟩ := hζ
      rw [heq] at hζc
      rw [maximalCones_of_isStarSubdivision hstar] at hζm
      rcases Finset.mem_union.mp hζm with h | h
      · obtain ⟨hκm, hnτ⟩ := Finset.mem_filter.mp h
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hκm, hζc⟩, hnτ⟩)
      · obtain ⟨κ, hκ, hζ'⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hκm, hτκ⟩ := Finset.mem_filter.mp hκ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hζ'
        have h1 := (hnew κ hκm hτκ u hu).1
        have h2 := coneInvariant_le_fanInvariant hκm
        have hκc : coneInvariant κ = fanInvariant S := le_antisymm h2 (by rw [← hζc]; exact h1)
        have hζκ : coneInvariant (insert v (κ.erase u)) = coneInvariant κ := by rw [hζc, hκc]
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hκm, hκc⟩, hτκ⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hζκ⟩, rfl⟩⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)) (fun κ => τ ⊆ κ)
    have hbound := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun κ _ => Finset.card_image_le))) _))
    have hmemB : ∀ κ ∈ ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ),
        κ ∈ maximalCones S ∧ τ ⊆ κ := fun κ hκ =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hκ).1).1, (Finset.mem_filter.mp hκ).2⟩
    have hB1 : ∑ κ ∈ ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ),
        (τ.filter (fun u => coneInvariant (insert v (κ.erase u)) = coneInvariant κ)).card ≤
        (((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ)).card := by
      calc _ ≤ ∑ κ ∈ ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ), 1 :=
            Finset.sum_le_sum (fun κ hκ => hone κ (hmemB κ hκ).1 (hmemB κ hκ).2)
        _ = _ := by simp
    refine ⟨by omega, ?_⟩
    rintro ⟨η, hη, hηc, γ, hγ, hτγ, hγm⟩
    have hγη : γ ⊆ η := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1
    have hηB : η ∈ ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hη, hηc⟩, hτγ.trans hγη⟩
    have hlt : ∑ κ ∈ ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ),
        (τ.filter (fun u => coneInvariant (insert v (κ.erase u)) = coneInvariant κ)).card <
        (((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ)).card := by
      calc _ < ∑ κ ∈ ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).filter (fun κ => τ ⊆ κ), 1 :=
            Finset.sum_lt_sum (fun κ hκ => hone κ (hmemB κ hκ).1 (hmemB κ hκ).2)
              ⟨η, hηB, by rw [hzero η hη γ hγ hτγ hγm]; exact Nat.zero_lt_one⟩
        _ = _ := by simp
    omega
  unfold fanInvariantWithCount
  rcases hle.lt_or_eq with hlt | heq
  · have h : toLex (fanInvariant S', ((maximalCones S').filter (fun η => coneInvariant η = fanInvariant S')).card) <
        toLex (fanInvariant S, ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).card) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
    exact ⟨h.le, fun _ => h⟩
  · exact ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨heq, (hcount heq).1⟩),
      fun hyp => Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, (hcount heq).2 hyp⟩)⟩

theorem midpoint_step : MidpointStep := by
  exact midpoint_step_of_replacementFormula multiplicity_replacement_formula

end Desingularization.WeakFactorization.Fans

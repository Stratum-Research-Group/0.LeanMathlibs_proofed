import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BoundaryMonomials
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g}

theorem MonomialData.generatorMonomial_mem_monomials (D : MonomialData X.L) (k : Fin D.l) : D.generatorMonomial k ∈ D.monomialList :=
  List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)

theorem MonomialData.monomial_dominatingGenerator_mem_monomials (D : MonomialData X.L) (k : Fin D.l) : D.monomial (D.dominatingGenerator k) ∈ D.monomialList :=
  List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)

theorem MonomialData.generatorMonomial_mem_pairs (D : MonomialData X.L) (k : Fin D.l) : (D.generatorMonomial k, D.generatorLevel k) ∈ D.monomialLevelList :=
  (List.mem_ofFn' _ _).2 ⟨k, rfl⟩

theorem div_mul_mul_inv_eq_of_mul_eq_mul {F : Type u} [Field F] (a b c d s E1 E2 : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (h1 : E1 ≠ 0) (h2 : E2 ≠ 0) (h : a * d = b * c) :
    a / (b * (E1 * E2⁻¹)) = (c / (s * E1)) * (d / (s * E2))⁻¹ := by
  have ha : a = b * c / d := by rw [← h, mul_div_cancel_right₀ _ hd]
  rw [ha]
  field_simp

theorem mul_inv_pow_three_mul_eq {F : Type u} [Field F] (eN u v E Eν hk j : F) (t : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) (hE : E ≠ 0) (hEν : Eν ≠ 0) (h1 : hk = u * (eN * Eν)) (h2 : j = v * E) :
    eN * (E ^ (3 * t))⁻¹ = u⁻¹ * v ^ (4 * t) * (hk / j ^ (4 * t)) * (E ^ t * Eν⁻¹) := by
  subst h1 h2
  have e : E ^ (4 * t) = E ^ (3 * t) * E ^ t := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_pow, e]
  field_simp

theorem mul_inv_eq_div_mul_inv_mul {F : Type u} [Field F] (eN u E3 Eν hk xk : F) (hu : u ≠ 0) (hEν : Eν ≠ 0) (hx : xk ≠ 0) (h1 : hk = u * (eN * Eν)) :
    eN * E3⁻¹ = (hk / xk) * u⁻¹ * Eν⁻¹ * E3⁻¹ * xk := by
  subst h1
  field_simp

theorem doublePrimeMonomial_generator_eq {P : LocalData X} {D : MonomialData X.L} (hD : D.IsAdmissible X.ξ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (k : Fin D.l) :
    normalizedMonomial D co h (D.q k) = levelMonomial D h (D.q k) * ((co.monomial fun i => (co.μ i : ℤ)) ^ (3 * (P.e * D.generatorLevel k)))⁻¹ := by
  have hℓ : ((D.generatorLevel k : ℕ) : ℤ) = D.ℓ0 (D.q k) := Int.toNat_of_nonneg (hD.pos k).le
  unfold normalizedMonomial
  congr 1
  have hf : (fun i => -(3 * (P.e : ℤ) * D.ℓ0 (D.q k) * (co.μ i : ℤ))) =
      fun i => (-((3 * (P.e * D.generatorLevel k) : ℕ) : ℤ)) * (co.μ i : ℤ) := by
    funext i
    rw [← hℓ]
    push_cast
    ring
  rw [hf, co.boundaryMonomial_const_mul _ (fun i => (co.μ i : ℤ)), zpow_neg, zpow_natCast]

theorem dilatationTheorem_of_perfectBaseField [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : ExistsMonomialExponentsOfGenerators g := by
  intro X D hD hX Hf hHf P M hP he M₁ co h c1 c2 hmon
  have hρ := hX.res
  have hξ := hX.isLocalSubalgebra_centerAlgebra
  have hR' := hP.isLocalSubalgebra_blowupPoint
  have hB1R' : P.centerDilatedAlgebra ≤ P.R' := centerOn_le hP.chartAlgebra_le_blowupPoint
  have hh0 : ∀ k, h (D.generatorMonomial k) ≠ 0 := fun k h0 =>
    (c2.unit _ (D.generatorMonomial_mem_monomials k)).2.1 (by rw [h0, zero_div])
  have hs0 : ∀ k, h (D.monomial (D.dominatingGenerator k)) ≠ 0 := fun k h0 =>
    (c2.unit _ (D.monomial_dominatingGenerator_mem_monomials k)).2.1 (by rw [h0, zero_div])
  have hhm : ∀ k, h (D.generatorMonomial k) ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) P.R := fun k =>
    (c2.mem _ (D.generatorMonomial_mem_monomials k)).2
  have he0 : ∀ i, co.e i ≠ 0 := fun i => (c1.e_lift i).2.ne_zero (Units.ne_zero _)
  have heB : ∀ i, co.e i ∈ P.centerDilatedAlgebra := fun i => P.unitFractionAlgebra_le_centerDilatedAlgebra (c1.e_lift i).1
  have heξ : ∀ i, IsUnitIn X.ξ (co.e i) := fun i =>
    isUnitIn_of_lift_ne_zero hρ (c1.e_lift i).2 (Units.ne_zero _)
  choose νp hνp ūp hūp hlp using fun k => hmon k (hPlus D h k) (Or.inl rfl)
  choose νm hνm ūm hūm hlm using fun k => hmon k (hMinus D h k) (Or.inr rfl)
  have up : ∀ k, IsUnitIn P.centerDilatedAlgebra (hPlus D h k / (h (D.monomial (D.dominatingGenerator k)) * co.monomial fun i => (νp k i : ℤ))) := fun k =>
    c2.mon _ (D.monomial_dominatingGenerator_mem_monomials k) _ (hPlus_mem_monomialMultipleIdeal hD hhm k) (νp k) (hνp k) (ūp k) (hūp k) (hlp k)
  have um : ∀ k, IsUnitIn P.centerDilatedAlgebra (hMinus D h k / (h (D.monomial (D.dominatingGenerator k)) * co.monomial fun i => (νm k i : ℤ))) := fun k =>
    c2.mon _ (D.monomial_dominatingGenerator_mem_monomials k) _ (hMinus_mem_monomialMultipleIdeal hD hhm k) (νm k) (hνm k) (ūm k) (hūm k) (hlm k)
  let ν : Fin D.l → Fin co.C.r → ℤ := fun k i => (νp k i : ℤ) - (νm k i : ℤ)
  have hu : ∀ k, IsUnitIn P.centerDilatedAlgebra (h (D.generatorMonomial k) / (levelMonomial D h (D.q k) * co.monomial (ν k))) := by
    intro k
    have e1 : co.monomial (ν k) = co.monomial (fun i => (νp k i : ℤ)) * (co.monomial fun i => (νm k i : ℤ))⁻¹ :=
      co.boundaryMonomial_sub he0 _ _
    rw [e1, div_mul_mul_inv_eq_of_mul_eq_mul _ _ _ _ (h (D.monomial (D.dominatingGenerator k))) _ _ (levelMonomial_ne_zero hh0 _) (hPlus_ne_zero hh0 k) (hMinus_ne_zero hh0 k)
      (hs0 k) (co.boundaryMonomial_ne_zero he0 _) (co.boundaryMonomial_ne_zero he0 _) (mul_hMinus_eq_levelMonomial_mul_hPlus hh0 k)]
    exact IsUnitIn.mul (up k) (IsUnitIn.inv (um k))
  have hbd : ∀ k i, |ν k i| ≤ (M : ℤ) := by
    intro k i
    have h1 := hνp k i
    have h2 := hνm k i
    rw [abs_le]
    constructor
    · show -(M : ℤ) ≤ (νp k i : ℤ) - (νm k i : ℤ)
      omega
    · show (νp k i : ℤ) - (νm k i : ℤ) ≤ (M : ℤ)
      omega
  have hℓ1 : ∀ k, 1 ≤ D.generatorLevel k := fun k => by
    have := hD.pos k
    show 1 ≤ (D.ℓ0 (D.q k)).toNat
    omega
  have hv := c1.j_eq
  have hE0 : (co.monomial fun i => (co.μ i : ℤ)) ≠ 0 := co.boundaryMonomial_ne_zero he0 _
  have hk_eq : ∀ k, h (D.generatorMonomial k) =
      h (D.generatorMonomial k) / (levelMonomial D h (D.q k) * co.monomial (ν k)) * (levelMonomial D h (D.q k) * co.monomial (ν k)) := fun k =>
    (div_mul_cancel₀ _ (mul_ne_zero (levelMonomial_ne_zero hh0 _) (co.boundaryMonomial_ne_zero he0 _))).symm
  have hj_eq : P.j = P.j / (co.monomial fun i => (co.μ i : ℤ)) * (co.monomial fun i => (co.μ i : ℤ)) :=
    (div_mul_cancel₀ _ hE0).symm
  have hmemR : ∀ k, normalizedMonomial D co h (D.q k) ∈ P.R' := by
    intro k
    have hw : co.monomial (fun i => ((P.e * D.generatorLevel k : ℕ) : ℤ) * (co.μ i : ℤ) - ν k i) =
        (co.monomial fun i => (co.μ i : ℤ)) ^ (P.e * D.generatorLevel k) * (co.monomial (ν k))⁻¹ := by
      rw [co.boundaryMonomial_sub he0 (fun i => ((P.e * D.generatorLevel k : ℕ) : ℤ) * (co.μ i : ℤ)) (ν k),
        co.boundaryMonomial_const_mul _ (fun i => (co.μ i : ℤ)), zpow_natCast]
    have hwm : co.monomial (fun i => ((P.e * D.generatorLevel k : ℕ) : ℤ) * (co.μ i : ℤ) - ν k i) ∈ P.centerDilatedAlgebra := by
      refine co.boundaryMonomial_mem heB fun i => ?_
      have h1 : P.e ≤ P.e * D.generatorLevel k * co.μ i :=
        (Nat.le_mul_of_pos_right _ (hℓ1 k)).trans (Nat.le_mul_of_pos_right _ (c1.μ_pos i))
      have h2 : (P.e : ℤ) ≤ ((P.e * D.generatorLevel k : ℕ) : ℤ) * (co.μ i : ℤ) := by exact_mod_cast h1
      have h3 := (abs_le.1 (hbd k i)).2
      have h4 : (M : ℤ) ≤ (P.e : ℤ) := by exact_mod_cast he
      linarith
    have hq : h (D.generatorMonomial k) / P.j ^ (4 * (P.e * D.generatorLevel k)) ∈ P.R' := by
      rw [← mul_assoc]
      exact hP.dilatedAlgebra_le_blowupPoint (subset_adjoin _ _ ⟨(D.generatorMonomial k, D.generatorLevel k), D.generatorMonomial_mem_pairs k, h (D.generatorMonomial k), hhm k, rfl⟩)
    rw [doublePrimeMonomial_generator_eq hD, mul_inv_pow_three_mul_eq _ _ _ _ _ _ _ (P.e * D.generatorLevel k) (hu k).2.1 hv.2.1 hE0 (co.boundaryMonomial_ne_zero he0 (ν k))
      (hk_eq k) hj_eq, ← hw]
    exact mul_mem (mul_mem (mul_mem (hB1R' (hu k).2.2) (pow_mem (hB1R' hv.1) _)) hq) (hB1R' hwm)
  have hxn : ∀ k, D.generatorMonomial k ∈ nonunitsIn X.ξ := fun k =>
    ⟨hD.mem k, fun hU => hD.ne k (hD.inj _ hU)⟩
  have hmemN : ∀ k, normalizedMonomial D co h (D.q k) ∈ nonunitsIn X.ξ := by
    intro k
    rw [doublePrimeMonomial_generator_eq hD, mul_inv_eq_div_mul_inv_mul _ _ _ _ _ (D.generatorMonomial k) (hu k).2.1 (co.boundaryMonomial_ne_zero he0 (ν k)) (hD.generatorMonomial_ne_zero k) (hk_eq k)]
    refine mul_mem_nonunitsIn hξ (mul_mem (mul_mem (mul_mem (c2.unit _ (D.generatorMonomial_mem_monomials k)).1
      (hP.centerDilatedAlgebra_le_centerAlgebra (hu k).2.2)) (co.boundaryMonomial_isUnitIn heξ _).2.2) ?_) (hxn k)
    exact (isUnitIn_pow (co.boundaryMonomial_isUnitIn heξ _) _).2.2
  have hsat : ∀ b ∈ P.centerDilatedAlgebra, IsUnitIn P.R' b → IsUnitIn P.centerDilatedAlgebra b := fun b hb hU =>
    (isUnitIn_centerOn_iff hR' hP.chartAlgebra_le_blowupPoint hb).2 hU
  have hSR : (Set.range fun k => normalizedMonomial D co h (D.q k)) ⊆ P.R' := by
    rintro _ ⟨k, rfl⟩
    exact hmemR k
  have hSN : (Set.range fun k => normalizedMonomial D co h (D.q k)) ⊆ nonunitsIn X.ξ := by
    rintro _ ⟨k, rfl⟩
    exact hmemN k
  refine ⟨ν, hbd, hu, fun k => ⟨hmemR k, hmemN k⟩,
    nonUnits_center_adjoin_eq_span hR' hξ hP.le hB1R' hsat hSR hSN, fun f hf => ?_⟩
  obtain ⟨c, hc, hd⟩ :=
    exists_sub_mem_span_of_mem_center_adjoin hR' hB1R' hsat (fun x hx => mem_nonunitsIn_of_le hP.le (hSR hx) (hSN hx)) hf
  exact ⟨c, hc, mem_nonunitsIn_of_mem_span hξ ((centerOn_le (adjoin_le hB1R' hSR)).trans hP.le) hSN hd⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation

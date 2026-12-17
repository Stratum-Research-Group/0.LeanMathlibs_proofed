import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationOverPerfectField
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem div_mem_span_image_div {R : Subalgebra vk.integer K} {A : Set K} (d : K) {y : K} (hy : y ∈ Submodule.span R A) : y / d ∈ Submodule.span R ((fun f => f / d) '' A) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => rw [zero_div]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (r • x) / d = r • (x / d) := by rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_div_assoc]
    rw [this]; exact Submodule.smul_mem _ r hx

theorem fg_span_image_div_of_fg {R B : Subalgebra vk.integer K} (hRB : R ≤ B) {I : Set K} (hfg : (Submodule.span R I).FG) (d : K) : (Submodule.span B ((fun f => f / d) '' I)).FG := by
  classical
  obtain ⟨T, hT⟩ := hfg
  refine ⟨T.image fun f => f / d, ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · refine span_le.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have : t ∈ Submodule.span R I := by rw [← hT]; exact subset_span ht
    exact mem_span_of_le hRB (div_mem_span_image_div d this)
  · refine span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    have : f ∈ Submodule.span R (T : Set K) := by rw [hT]; exact subset_span hf
    exact mem_span_of_le hRB (div_mem_span_image_div d this)

set_option maxHeartbeats 650000 in
theorem span_le_span_of_forall_mem_add_nonunits_mul {B : Subalgebra vk.integer K} (hB : IsLocalSubalgebra B) {T S : Set K} (hfg : (Submodule.span B T).FG)
    (h : ∀ y ∈ T, ∃ t ∈ Submodule.span B S, ∃ w ∈ Submodule.span B {z | ∃ p ∈ nonunitsIn B, ∃ y' ∈ Submodule.span B T, z = p * y'}, y = t + w) : Submodule.span B T ≤ Submodule.span B S := by
  have : IsLocalRing B := isLocalSubalgebra_iff_isLocalRing.1 hB
  let mT : Submodule B K :=
    SMul.smul (M := Submodule B B) (α := Submodule B K) (IsLocalRing.maximalIdeal B) (Submodule.span B T)
  have hNN : Submodule.span B T ≤ Submodule.span B S ⊔ mT := by
    refine span_le.2 fun y hy => ?_
    obtain ⟨t, ht, w, hw, rfl⟩ := h y hy
    refine Submodule.add_mem _ (Submodule.mem_sup_left ht) (Submodule.mem_sup_right ?_)
    refine (span_le.2 ?_) hw
    rintro _ ⟨p, hp, y', hy', rfl⟩
    have : p * y' = (⟨p, hp.1⟩ : B) • y' := by rw [Subalgebra.smul_def, smul_eq_mul]
    show p * y' ∈ _
    rw [this]
    refine Submodule.smul_mem_smul (I := IsLocalRing.maximalIdeal B) (N := Submodule.span B T) ?_ hy'
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit]
    exact hp.2
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal B) hfg (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) hNN
end

theorem div_pow_eq_of_three_mul_eq_add {F : Type u} [Field F] (eN u v E Eν hk j : F) (t n m : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) (hE : E ≠ 0) (hEν : Eν ≠ 0) (h1 : hk = u * (eN * Eν)) (h2 : j = v * E)
    (h3 : 3 * t = n + m) : hk / j ^ n = u * (v ^ n)⁻¹ * (E ^ m * Eν) * (eN * (E ^ (3 * t))⁻¹) := by
  subst h1 h2
  rw [h3, pow_add, mul_pow]; field_simp

theorem mul_div_pow_two_mul_add_eq {F : Type u} [Field F] (a b j : F) (e c : ℕ) (hj : j ≠ 0) (hc : c ≤ 2 * e) :
    a * b / j ^ (2 * e + c) = j ^ (2 * e - c) * (a / j ^ (2 * e)) * (b / j ^ (2 * e)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
  have e1 : 2 * e - c = m := by omega
  rw [e1, hm]
  have e2 : j ^ (c + m + c) = j ^ c * j ^ m * j ^ c := by rw [pow_add, pow_add]
  rw [e2, pow_add]; field_simp

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem blowupIdealGeneratedByMonomials [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : BlowupIdealGeneratedByMonomials g := by
  intro X D hD hX Hf hHf P c M' hP hfg hkey hce M₁ M co h ν c1 c2 c3
  have hξ := hX.isLocalSubalgebra_centerAlgebra
  have hR' := hP.isLocalSubalgebra_blowupPoint
  have hB1R' : P.centerDilatedAlgebra ≤ P.R' := centerOn_le hP.chartAlgebra_le_blowupPoint
  have hh0 : ∀ k, h (D.generatorMonomial k) ≠ 0 := fun k h0 => (c2.unit _ (D.generatorMonomial_mem_monomials k)).2.1 (by rw [h0, zero_div])
  have he0 : ∀ i, co.e i ≠ 0 := fun i => (c1.e_lift i).2.ne_zero (Units.ne_zero _)
  have heB : ∀ i, co.e i ∈ P.centerDilatedAlgebra := fun i => P.unitFractionAlgebra_le_centerDilatedAlgebra (c1.e_lift i).1
  have hj0 : P.j ≠ 0 := hP.ju.2.1
  have hSR : (Set.range fun k => normalizedMonomial D co h (D.q k)) ⊆ P.R' := by rintro _ ⟨k, rfl⟩; exact (c3.mem k).1
  have hle : adjoinSet P.centerDilatedAlgebra (Set.range fun k => normalizedMonomial D co h (D.q k)) ≤ P.R' := adjoin_le hB1R' hSR
  have hBl : IsLocalSubalgebra (sharpCenterAlgebra D co h) := isLocalSubalgebra_centerOn hR' hle
  have hBξ : sharpCenterAlgebra D co h ≤ X.ξ := (centerOn_le hle).trans hP.le
  have hB1B : P.centerDilatedAlgebra ≤ sharpCenterAlgebra D co h := (le_adjoin _ _).trans (le_centerOn _ _)
  have hRB : P.R ≤ sharpCenterAlgebra D co h := ((le_adjoin _ _).trans ((le_adjoin _ _).trans (le_centerOn _ _))).trans hB1B
  have hℓ1 : ∀ k, 1 ≤ D.generatorLevel k := fun k => by
    have := hD.pos k
    show 1 ≤ (D.ℓ0 (D.q k)).toNat; omega
  have hv := c1.j_eq
  have hE0 : (co.monomial fun i => (co.μ i : ℤ)) ≠ 0 := co.boundaryMonomial_ne_zero he0 _
  have hk_eq : ∀ k, h (D.generatorMonomial k) = h (D.generatorMonomial k) / (levelMonomial D h (D.q k) * co.monomial (ν k)) * (levelMonomial D h (D.q k) * co.monomial (ν k)) := fun k =>
    (div_mul_cancel₀ _ (mul_ne_zero (levelMonomial_ne_zero hh0 _) (co.boundaryMonomial_ne_zero he0 _))).symm
  have hj_eq : P.j = P.j / (co.monomial fun i => (co.μ i : ℤ)) * (co.monomial fun i => (co.μ i : ℤ)) := (div_mul_cancel₀ _ hE0).symm
  have hA0 : ∀ k, h (D.generatorMonomial k) / P.j ^ (2 * P.e + c) ∈ Submodule.span (sharpCenterAlgebra D co h) (Set.range fun k => normalizedMonomial D co h (D.q k)) := by
    intro k
    have h0 : P.e ≤ P.e * D.generatorLevel k := Nat.le_mul_of_pos_right _ (hℓ1 k)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * P.e + c ≤ 3 * (P.e * D.generatorLevel k) by omega)
    have hmM : M' ≤ m := by omega
    have hw : co.monomial (fun i => ((m : ℕ) : ℤ) * (co.μ i : ℤ) + ν k i) = (co.monomial fun i => (co.μ i : ℤ)) ^ m * co.monomial (ν k) := by
      rw [co.boundaryMonomial_add he0 (fun i => ((m : ℕ) : ℤ) * (co.μ i : ℤ)) (ν k), co.boundaryMonomial_const_mul _ (fun i => (co.μ i : ℤ)), zpow_natCast]
    have hwm : co.monomial (fun i => ((m : ℕ) : ℤ) * (co.μ i : ℤ) + ν k i) ∈ P.centerDilatedAlgebra := by
      refine co.boundaryMonomial_mem heB fun i => ?_
      have h1 : m ≤ m * co.μ i := Nat.le_mul_of_pos_right _ (c1.μ_pos i)
      have h2 : (m : ℤ) ≤ ((m : ℕ) : ℤ) * (co.μ i : ℤ) := by exact_mod_cast h1
      have h3 := (abs_le.1 (c3.bd k i)).1
      have h4 : (M' : ℤ) ≤ (m : ℤ) := by exact_mod_cast hmM
      linarith
    rw [div_pow_eq_of_three_mul_eq_add _ _ _ _ _ _ _ (P.e * D.generatorLevel k) (2 * P.e + c) m (c3.hu k).2.1 hv.2.1 hE0 (co.boundaryMonomial_ne_zero he0 (ν k)) (hk_eq k) hj_eq hm, ← hw, ← doublePrimeMonomial_generator_eq hD]
    exact mul_mem_span (hB1B (mul_mem (mul_mem (c3.hu k).1 (isUnitIn_pow hv _).2.2) hwm)) (subset_span ⟨k, rfl⟩)
  have hA : ∀ t ∈ Submodule.span P.R (⋃ k, monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) P.R), t / P.j ^ (2 * P.e + c) ∈ Submodule.span (sharpCenterAlgebra D co h) (Set.range fun k => normalizedMonomial D co h (D.q k)) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      have e : x / P.j ^ (2 * P.e + c) = x / h (D.generatorMonomial k) * (h (D.generatorMonomial k) / P.j ^ (2 * P.e + c)) := by
        rw [div_mul_div_cancel₀ (hh0 k)]
      rw [e]
      exact mul_mem_span (hB1B (c2.gen _ (D.generatorMonomial_mem_monomials k) x hk)) (hA0 k)
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have : (r • x) / P.j ^ (2 * P.e + c) = (r : X.L.FormField) * (x / P.j ^ (2 * P.e + c)) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      rw [this]; exact mul_mem_span (hRB r.2) hx
  have hIjn : P.idealQuotient ⊆ nonunitsIn (sharpCenterAlgebra D co h) := fun y hy => by
    have := LocalData.IsAdapted.idealQuotient_subset_nonunits hX hP hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact mem_nonunitsIn_of_le hBξ (hB1B this.1) (div_mem_nonunitsIn hξ (hP.generators_subset_nonunitsIn hi) (isUnitIn_pow hP.ju _))
  have hBm : ∀ w ∈ Submodule.span P.R P.idealInMaximal * Submodule.span P.R P.idealInMaximal, w / P.j ^ (2 * P.e + c) ∈ Submodule.span (sharpCenterAlgebra D co h) {z | ∃ p ∈ nonunitsIn (sharpCenterAlgebra D co h), ∃ y' ∈ Submodule.span (sharpCenterAlgebra D co h) P.idealQuotient, z = p * y'} := by
    intro w hw
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [mul_div_pow_two_mul_add_eq a b P.j P.e c hj0 (by omega)]
      have ha' : a / P.j ^ (2 * P.e) ∈ nonunitsIn (sharpCenterAlgebra D co h) := mem_nonunitsIn_of_mem_span hBl hRB hIjn (div_mem_span_image_div _ ha)
      have hp : P.j ^ (2 * P.e - c) * (a / P.j ^ (2 * P.e)) ∈ nonunitsIn (sharpCenterAlgebra D co h) := mul_mem_nonunitsIn hBl (pow_mem (hRB hP.generator_mem_point) _) ha'
      exact subset_span ⟨_, hp, _, mem_span_of_le hRB (div_mem_span_image_div _ hb), rfl⟩
    | add x _ y _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
  have hNak : Submodule.span (sharpCenterAlgebra D co h) P.idealQuotient ≤ Submodule.span (sharpCenterAlgebra D co h) (Set.range fun k => normalizedMonomial D co h (D.q k)) := by
    refine span_le_span_of_forall_mem_add_nonunits_mul hBl (fg_span_image_div_of_fg hRB hfg _) ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.1 (hkey f hf)
    rw [pow_two] at hw
    refine ⟨_, hA t ht, _, hBm w hw, ?_⟩
    show f / P.j ^ (2 * P.e) = _
    rw [← add_div, htw, pow_add]; field_simp
  show sharpNonUnits D co h = _
  rw [c3.Ps_eq]
  apply Set.Subset.antisymm
  · refine (span_le (p := Submodule.span (sharpCenterAlgebra D co h) (Set.range fun k => normalizedMonomial D co h (D.q k)))).2 ?_
    rintro x (hx | hx)
    · rw [c1.P1] at hx
      exact hNak (mem_span_of_le hB1B hx)
    · exact subset_span hx
  · exact span_mono Set.subset_union_right

end Desingularization.SemistableReduction.LevelIdeals.Dilatation

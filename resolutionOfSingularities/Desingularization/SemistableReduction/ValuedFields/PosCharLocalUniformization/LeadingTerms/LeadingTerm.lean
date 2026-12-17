import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace LeadingTerm
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coeff_mem {c : k} : c ∈ valuationRing k w ↔ w (algebraMap k Ω c) ≤ 1 := by
  rw [Valuation.mem_integer_iff]; rfl

theorem eq_leadingTerm_add (γ : k) (hγ : γ ≠ 0) : ∃ a b : valuationRing k w, (b : k) ≠ 0 ∧ γ * b = a := by
  by_cases h : w (algebraMap k Ω γ) ≤ 1
  · exact ⟨⟨γ, coeff_mem.2 h⟩, 1, one_ne_zero, by simp⟩
  · have h' : w (algebraMap k Ω γ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
    exact ⟨1, ⟨γ⁻¹, coeff_mem.2 h'⟩, inv_ne_zero hγ, by simp [hγ]⟩

theorem leadingTerm_C (r : ℝ≥0) (c : Ω) (hc : c ≠ 0) : HighestTerm w r (PowerSeries.C c) 0 (w c) := by
  refine ⟨by simp, fun n => ?_, fun n hn => ?_⟩
  · rcases n with _ | n
    · simp
    · simp [PowerSeries.coeff_C]
  · rcases n with _ | n
    · exact absurd hn (lt_irrefl 0)
    · simp only [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), map_zero, zero_mul]
      exact (Valuation.pos_iff w).2 hc

theorem leadingTerm_one (r : ℝ≥0) : HighestTerm w r (1 : PowerSeries Ω) 0 1 := by
  have := leadingTerm_C (w := w) r (1 : Ω) one_ne_zero
  rwa [map_one, map_one] at this

theorem leadingTerm_pow (hT : HighestTermValue Ω w) {r : ℝ≥0} (hr0 : 0 < r) {F : PowerSeries Ω} {γ : ℝ≥0} (hγ : 0 < γ)
    (hF : HighestTerm w r F 0 γ) : ∀ n : ℕ, HighestTerm w r (F ^ n) 0 (γ ^ n)
  | 0 => by rw [pow_zero, pow_zero]; exact leadingTerm_one r
  | n + 1 => by
    rw [pow_succ, pow_succ]
    have := (hT r hr0).1 _ _ 0 0 _ _ (pow_pos hγ n) hγ (leadingTerm_pow hT hr0 hγ hF n) hF
    rwa [Nat.add_zero] at this

theorem leadingTerm_prod (hT : HighestTermValue Ω w) {r : ℝ≥0} (hr0 : 0 < r) {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries Ω) (γ : ι → ℝ≥0) (n : ι → ℕ) (hF : ∀ j, HighestTerm w r (F j) 0 (γ j))
    (hγ : ∀ j, 0 < γ j) : HighestTerm w r (∏ j ∈ s, F j ^ n j) 0 (∏ j ∈ s, γ j ^ n j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty]; exact leadingTerm_one r
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have := (hT r hr0).1 _ _ 0 0 _ _ (pow_pos (hγ a) _)
      (Finset.prod_pos fun j _ => pow_pos (hγ j) _) (leadingTerm_pow hT hr0 (hγ a) (hF a) (n a)) ih
    rwa [Nat.add_zero] at this

theorem algebraMap_apply (c : valuationRing k w) :
    algebraMap (valuationRing k w) (PowerSeries Ω) c = PowerSeries.C (algebraMap (valuationRing k w) Ω c) := by
  first
  | rfl
  | exact MvPowerSeries.algebraMap_apply
  | simp

theorem leadingTerm_monomial (hT : HighestTermValue Ω w) {l : IntermediateField k Ω} (S : MonomialChart w l)
    (Θ : S.R →ₐ[valuationRing k w] PowerSeries Ω)
    (hcoef : ∀ (g : S.R) n, w (PowerSeries.coeff n (Θ g)) ≤ 1)
    (hx : ∀ r : ℝ≥0, r < 1 → ∀ j (g : S.R), (g : Ω) = S.x j → HighestTerm w r (Θ g) 0 (w (S.x j)))
    (he : ∀ r : ℝ≥0, r < 1 → ∀ e : S.R, w (e : Ω) = 1 → HighestTerm w r (Θ e) 0 1) :
    ∀ r : ℝ≥0, r < 1 → ∀ g : S.R, S.monomial g → HighestTerm w r (Θ g) 0 (w (g : Ω)) := by
  intro r hr g hg
  obtain ⟨γ, hγ0, e, heR, he1, a, hga⟩ := hg
  obtain ⟨ϖ₁, ϖ₂, hϖ₂, hγϖ⟩ := eq_leadingTerm_add (w := w) γ hγ0
  have hx0 : ∀ j, S.x j ≠ 0 := fun j => S.valIndep.1 j
  have hxpos : ∀ j, 0 < w (S.x j) := fun j => (Valuation.pos_iff w).2 (hx0 j)
  have hp2 : algebraMap (valuationRing k w) Ω ϖ₂ ≠ 0 := by
    show algebraMap k Ω (ϖ₂ : k) ≠ 0; exact (_root_.map_ne_zero _).2 hϖ₂
  have hγm : algebraMap (valuationRing k w) Ω ϖ₁ = algebraMap k Ω γ * algebraMap (valuationRing k w) Ω ϖ₂ := by
    show algebraMap k Ω (ϖ₁ : k) = algebraMap k Ω γ * algebraMap k Ω (ϖ₂ : k)
    rw [← hγϖ, map_mul]
  have hp1 : algebraMap (valuationRing k w) Ω ϖ₁ ≠ 0 := by
    rw [hγm]; exact mul_ne_zero ((_root_.map_ne_zero _).2 hγ0) hp2
  let eR : S.R := ⟨e, heR⟩
  let xR : Fin S.r → S.R := fun j => ⟨S.x j, (S.x_mem j).1⟩
  have hzp : ∀ j, S.x j ^ a j * S.x j ^ (-a j).toNat = S.x j ^ (a j).toNat := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 j)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a j)
    linarith
  have hP : ∏ j, S.x j ^ (a j).toNat = (∏ j, S.x j ^ a j) * ∏ j, S.x j ^ (-a j).toNat := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => (hzp j).symm
  have hid : algebraMap (valuationRing k w) S.R ϖ₂ * g * ∏ j, xR j ^ (-a j).toNat =
      algebraMap (valuationRing k w) S.R ϖ₁ * eR * ∏ j, xR j ^ (a j).toNat := by
    apply Subtype.ext
    push_cast
    show algebraMap (valuationRing k w) Ω ϖ₂ * (g : Ω) * ∏ j, S.x j ^ (-a j).toNat =
      algebraMap (valuationRing k w) Ω ϖ₁ * e * ∏ j, S.x j ^ (a j).toNat
    rw [hga, hP, hγm]; ring
  have hn : w (algebraMap (valuationRing k w) Ω ϖ₂) * w (g : Ω) * ∏ j, w (S.x j) ^ (-a j).toNat =
      w (algebraMap (valuationRing k w) Ω ϖ₁) * ∏ j, w (S.x j) ^ (a j).toNat := by
    have := congrArg (fun z : S.R => w (z : Ω)) hid
    push_cast at this
    have e2 : (algebraMap (valuationRing k w) S.R ϖ₂ : Ω) = algebraMap (valuationRing k w) Ω ϖ₂ := rfl
    have e3 : (algebraMap (valuationRing k w) S.R ϖ₁ : Ω) = algebraMap (valuationRing k w) Ω ϖ₁ := rfl
    simpa [map_mul, map_prod, map_pow, he1, eR, xR, e2, e3] using this
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = w (algebraMap (valuationRing k w) Ω ϖ₂) * ∏ j, w (S.x j) ^ (-a j).toNat := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ mul_pos ((Valuation.pos_iff w).2 hp2)
    (Finset.prod_pos fun j _ => pow_pos (hxpos j) _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ρ = w (algebraMap (valuationRing k w) Ω ϖ₁) * ∏ j, w (S.x j) ^ (a j).toNat := ⟨_, rfl⟩
  have hgδ : w (g : Ω) * δ = ρ := by rw [hδ, hρ, ← hn]; ring
  have hΘ := congrArg Θ hid
  simp only [map_mul, map_prod, map_pow, AlgHom.commutes, algebraMap_apply] at hΘ
  have hΘ' : Θ g * (PowerSeries.C (algebraMap (valuationRing k w) Ω ϖ₂) * ∏ j, Θ (xR j) ^ (-a j).toNat) =
      PowerSeries.C (algebraMap (valuationRing k w) Ω ϖ₁) * Θ eR * ∏ j, Θ (xR j) ^ (a j).toNat := by
    rw [← hΘ]; ring
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with hr0 | hr0
  · subst hr0
    have hc := congrArg PowerSeries.constantCoeff hΘ'
    simp only [map_mul, map_prod, map_pow, PowerSeries.constantCoeff_C] at hc
    have hcx : ∀ j, w (PowerSeries.constantCoeff (Θ (xR j))) = w (S.x j) := fun j => by
      have := (hx 0 hr j (xR j) rfl).1
      rwa [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    have hce : w (PowerSeries.constantCoeff (Θ eR)) = 1 := by
      have := (he 0 hr eR he1).1
      rwa [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    have hw := congrArg w hc
    simp only [map_mul, map_prod, map_pow, hcx, hce, mul_one] at hw
    have hcg : w (PowerSeries.constantCoeff (Θ g)) = w (g : Ω) := by
      have : w (PowerSeries.constantCoeff (Θ g)) * δ = w (g : Ω) * δ := by
        rw [hgδ, hδ, hρ, ← hw]
      exact mul_right_cancel₀ hδ0.ne' this
    have hg0 : 0 < w (g : Ω) := by
      have hρ0 : 0 < ρ := hρ ▸ mul_pos ((Valuation.pos_iff w).2 hp1) (Finset.prod_pos fun j _ => pow_pos (hxpos j) _)
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, zero_mul] at hgδ
      exact hρ0.ne' hgδ.symm
    refine ⟨by rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, hcg], fun n => ?_, fun n hn => ?_⟩
    · rcases n with _ | n
      · rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, hcg]
      · rw [zero_pow (Nat.succ_ne_zero n), mul_zero]; positivity
    · rw [zero_pow (Nat.pos_iff_ne_zero.1 hn), mul_zero]; exact hg0
  · have hTR : HighestTerm w r (PowerSeries.C (algebraMap (valuationRing k w) Ω ϖ₁) * Θ eR * ∏ j, Θ (xR j) ^ (a j).toNat) 0 ρ := by
      have h1 := (hT r hr0).1 _ _ 0 0 _ _ ((Valuation.pos_iff w).2 hp1) one_pos (leadingTerm_C r _ hp1) (he r hr eR he1)
      have h2 := leadingTerm_prod hT hr0 Finset.univ (fun j => Θ (xR j)) (fun j => w (S.x j)) (fun j => (a j).toNat)
        (fun j => hx r hr j (xR j) rfl) hxpos
      have := (hT r hr0).1 _ _ 0 0 _ _ (mul_pos ((Valuation.pos_iff w).2 hp1) one_pos)
        (Finset.prod_pos fun j _ => pow_pos (hxpos j) _) h1 h2
      rw [hρ]; simpa using this
    have hHighestTerm : HighestTerm w r (PowerSeries.C (algebraMap (valuationRing k w) Ω ϖ₂) * ∏ j, Θ (xR j) ^ (-a j).toNat) 0 δ := by
      have h2 := leadingTerm_prod hT hr0 Finset.univ (fun j => Θ (xR j)) (fun j => w (S.x j)) (fun j => (-a j).toNat)
        (fun j => hx r hr j (xR j) rfl) hxpos
      have := (hT r hr0).1 _ _ 0 0 _ _ ((Valuation.pos_iff w).2 hp2)
        (Finset.prod_pos fun j _ => pow_pos (hxpos j) _) (leadingTerm_C r _ hp2) h2
      rw [hδ]; simpa using this
    have hne : Θ g ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hΘ'
      have := hTR.1
      rw [← hΘ', map_zero, map_zero, zero_mul] at this
      exact (mul_pos ((Valuation.pos_iff w).2 hp1) (Finset.prod_pos fun j _ => pow_pos (hxpos j) _)).ne' (hρ ▸ this.symm)
    obtain ⟨n, γg, hγg, hTg⟩ := (hT r hr0).2.2.2.1 (Θ g) hne hr (hcoef g)
    have hTL := (hT r hr0).1 _ _ n 0 γg δ hγg hδ0 hTg hHighestTerm
    rw [hΘ'] at hTL
    obtain ⟨hn0, hγeq⟩ := (hT r hr0).2.2.1 _ _ _ _ _ hTL hTR
    have hn' : n = 0 := by omega
    have hγ' : γg = w (g : Ω) := mul_right_cancel₀ hδ0.ne' (hγeq.trans hgδ.symm)
    rw [hn', hγ'] at hTg
    exact hTg

end LeadingTerm
end Desingularization.SemistableReduction.RegularModels.ChartExpansion

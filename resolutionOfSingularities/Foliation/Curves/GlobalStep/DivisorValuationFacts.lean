import Foliation.Curves.GlobalStep.UnionOfPreGoodOpens
import Foliation.Curves.GlobalStep.ModelComparisonConclusion

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels

universe u

section NV
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open IsDedekindDomain WithZero in

theorem exists_isNormalizedValuationOf_of_dvr_valuationRing (ξ : Subalgebra k K) [IsDiscreteValuationRing ξ] [IsFractionRing ξ K]
    (hval : ∀ x : K, x ∈ ξ ∨ x⁻¹ ∈ ξ) :
    ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (ξ : Set K) := by
  let v : HeightOneSpectrum ξ := ⟨IsLocalRing.maximalIdeal ξ, inferInstance,
    IsDiscreteValuationRing.not_a_field ξ⟩
  let w := v.valuation K
  have w0 : ∀ x : K, w x = 0 ↔ x = 0 := fun x => Valuation.zero_iff w
  let f : K → WithTop ℤ := fun x => if w x = 0 then ⊤ else ((-(log (w x)) : ℤ) : WithTop ℤ)
  have fne : ∀ x : K, x ≠ 0 → f x = ((-(log (w x)) : ℤ) : WithTop ℤ) := fun x hx => by
    simp only [f, if_neg (mt (w0 x).1 hx)]
  have f0 : f 0 = ⊤ := by simp [f]
  have f1 : f 1 = 0 := by rw [fne 1 one_ne_zero, map_one, log_one]; rfl
  have fmul : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; rw [zero_mul, f0, top_add]
    by_cases hy : y = 0
    · subst hy; rw [mul_zero, f0, add_top]
    rw [fne _ (mul_ne_zero hx hy), fne x hx, fne y hy, map_mul,
      log_mul ((w0 x).not.2 hx) ((w0 y).not.2 hy)]
    norm_cast; ring
  have fadd : ∀ x y, min (f x) (f y) ≤ f (x + y) := by
    intro x y
    by_cases hxy : x + y = 0
    · rw [hxy, f0]; exact le_top
    by_cases hx : x = 0
    · subst hx; rw [zero_add]; exact min_le_right _ _
    by_cases hy : y = 0
    · subst hy; rw [add_zero]; exact min_le_left _ _
    rw [fne _ hxy, fne x hx, fne y hy]
    have hw := Valuation.map_add w x y
    have nx := (w0 x).not.2 hx
    have ny := (w0 y).not.2 hy
    have nxy := (w0 _).not.2 hxy
    rcases le_total (w x) (w y) with h | h
    · rw [max_eq_right h] at hw
      have := (log_le_log nxy ny).2 hw
      exact le_trans (min_le_right _ _) (by exact_mod_cast (by omega : -log (w y) ≤ -log (w (x + y))))
    · rw [max_eq_left h] at hw
      have := (log_le_log nxy nx).2 hw
      exact le_trans (min_le_left _ _) (by exact_mod_cast (by omega : -log (w x) ≤ -log (w (x + y))))
  let ν : AddValuation K (WithTop ℤ) := AddValuation.of f f0 f1 fadd fmul
  have hν : ∀ x, ν x = f x := fun x => rfl

  have hmem : ∀ x : K, x ∈ ξ ↔ w x ≤ 1 := by
    intro x
    constructor
    · intro hx
      have := v.valuation_le_one (K := K) ⟨x, hx⟩
      simpa using this
    · intro hx
      rcases hval x with h | h
      · exact h
      · by_contra hxn
        have hlt : w x⁻¹ < 1 := by
          have := (v.valuation_lt_one_iff_mem (K := K) ⟨x⁻¹, h⟩).2 ?_
          · simpa using this
          · show (⟨x⁻¹, h⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
            intro hu
            obtain ⟨u, hu'⟩ := hu
            apply hxn
            have e : ((u⁻¹ : ξˣ) : ξ) * ⟨x⁻¹, h⟩ = 1 := by rw [← hu']; simp
            have e2 : (((u⁻¹ : ξˣ) : ξ) : K) * x⁻¹ = 1 := by
              have := congrArg (fun z : ξ => (z : K)) e; simpa using this
            have hx0 : x ≠ 0 := by rintro rfl; simp at e2
            have : (((u⁻¹ : ξˣ) : ξ) : K) = x := by
              field_simp at e2; exact e2
            rw [← this]; exact (((u⁻¹ : ξˣ) : ξ)).2
        rw [map_inv₀] at hlt
        have hx0 : w x ≠ 0 := by
          intro h0; have : x = 0 := (w0 x).1 h0
          subst this; exact hxn ξ.zero_mem
        have : 1 < w x := by
          have := one_lt_inv_iff₀.mpr ⟨zero_lt_iff.2 (inv_ne_zero hx0), hlt⟩
          rwa [inv_inv] at this
        exact absurd hx (not_le.2 this)
  refine ⟨ν, ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hν]
    rw [hmem]
    by_cases hx : x = 0
    · subst hx; simp [f0]
    · rw [fne x hx]
      have nx := (w0 x).not.2 hx
      rw [← exp_zero, ← log_le_iff_le_exp nx]
      constructor
      · intro h; have : (0 : ℤ) ≤ -log (w x) := by exact_mod_cast h
        omega
      · intro h; exact_mod_cast (by omega : (0 : ℤ) ≤ -log (w x))
  · obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have hπ0 : π ≠ 0 := by intro h; rw [h, map_zero] at hπ; exact WithZero.coe_ne_zero hπ.symm
    have hνπ : ν π = 1 := by
      rw [hν, fne π hπ0]; show ((-(log (w π)) : ℤ) : WithTop ℤ) = 1
      have : w π = exp (-1) := hπ
      rw [this, log_exp]; rfl
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · refine ⟨π ^ m, ?_⟩
      rw [AddValuation.map_pow, hνπ]; show m • ((1 : ℤ) : WithTop ℤ) = _
      rw [nsmul_intCast_eq_mul, mul_one]
    · refine ⟨(π ^ m)⁻¹, ?_⟩
      rw [AddValuation.map_inv, AddValuation.map_pow, hνπ]; show -(m • ((1 : ℤ) : WithTop ℤ)) = _
      rw [nsmul_intCast_eq_mul, mul_one]; rfl

end NV

section VR
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_iff_val_nonneg {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) (x : K) :
    x ∈ E ↔ 0 ≤ ν x := by
  rw [← hν.1]; rfl

theorem val_inv_eq_neg_intCast (ν : AddValuation K (WithTop ℤ)) {x : K} {a : ℤ} (ha : ν x = a) :
    ν x⁻¹ = ((-a : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_inv, ha]; rfl

theorem mem_or_inv_mem_of_isNormalizedValuationOf {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    ∀ x : K, x ∈ E ∨ x⁻¹ ∈ E := by
  intro x
  by_cases hx : x = 0
  · left; subst hx; exact E.zero_mem
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx
  rcases le_total 0 a with h | h
  · left; rw [← SetLike.mem_coe, mem_iff_val_nonneg hν, ha]; exact_mod_cast h
  · right; rw [← SetLike.mem_coe, mem_iff_val_nonneg hν, val_inv_eq_neg_intCast ν ha]
    exact_mod_cast (by omega : (0 : ℤ) ≤ -a)

theorem valuationDominates_of_dominates'' {ν : AddValuation K (WithTop ℤ)} {E OX : Subalgebra k K}
    (hν : IsNormalizedValuationOf ν (E : Set K)) (hd : Dominates E OX) : ValuationDominates ν (OX : Set K) := by
  intro x hx
  have hxE : x ∈ E := hd.1 hx
  have h0 : 0 ≤ ν x := (mem_iff_val_nonneg hν x).1 hxE
  refine ⟨h0, ⟨fun hp => ?_, fun hn => ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    right; intro hinv
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx0
    have h2 := (mem_iff_val_nonneg hν _).1 (hd.1 hinv)
    rw [val_inv_eq_neg_intCast ν ha] at h2; rw [ha] at hp
    have h3 : (0 : ℤ) < a := by exact_mod_cast hp
    have h4 : (0 : ℤ) ≤ -a := by exact_mod_cast h2
    omega
  · have hN := hd.2 ((isNonunitIn_iff_mem_nonUnits hx).1 hn)
    by_cases hx0 : x = 0
    · subst hx0; rw [AddValuation.map_zero]; exact lt_top_iff_ne_top.2 WithTop.zero_ne_top
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx0
    have hinv : x⁻¹ ∉ (E : Set K) := fun h => hN.2 ⟨hxE, hx0, h⟩
    rw [mem_iff_val_nonneg hν, val_inv_eq_neg_intCast ν ha] at hinv
    rw [ha]
    have : ¬ (0 : ℤ) ≤ -a := fun h => hinv (by exact_mod_cast h)
    exact_mod_cast (by omega : (0 : ℤ) < a)

theorem dominates_of_valuationDominates {ν : AddValuation K (WithTop ℤ)} {E OX : Subalgebra k K}
    (hν : IsNormalizedValuationOf ν (E : Set K)) (hd : ValuationDominates ν (OX : Set K)) : Dominates E OX := by
  refine ⟨fun x hx => (mem_iff_val_nonneg hν x).2 (hd x hx).1, fun x hx => ?_⟩
  have hxOX : x ∈ OX := hx.1
  have hpos := (hd x hxOX).2.2 ((isNonunitIn_iff_mem_nonUnits hxOX).2 hx)
  refine ⟨(mem_iff_val_nonneg hν x).2 hpos.le, fun hu => ?_⟩
  obtain ⟨-, hx0, hinv⟩ := hu
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx0
  have h2 := (mem_iff_val_nonneg hν _).1 hinv
  rw [val_inv_eq_neg_intCast ν ha] at h2; rw [ha] at hpos
  have : (0 : ℤ) < a := by exact_mod_cast hpos
  have : (0 : ℤ) ≤ -a := by exact_mod_cast h2
  omega

theorem val_algebraMap_base_eq_zero_of_isNormalizedValuationOf {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K}
    (hν : IsNormalizedValuationOf ν (E : Set K)) : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0 := by
  intro c hc
  have hx0 : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx0
  have h1 := (mem_iff_val_nonneg hν _).1 (E.algebraMap_mem c)
  have h2 := (mem_iff_val_nonneg hν _).1
    (show (algebraMap k K c)⁻¹ ∈ E by rw [← map_inv₀]; exact E.algebraMap_mem c⁻¹)
  rw [ha] at h1; rw [val_inv_eq_neg_intCast ν ha] at h2
  have : (0 : ℤ) ≤ a := by exact_mod_cast h1
  have : (0 : ℤ) ≤ -a := by exact_mod_cast h2
  rw [ha]; exact_mod_cast (by omega : a = 0)

theorem dominates_trans' {O R R₁ : Subalgebra k K} (h1 : Dominates O R) (h2 : Dominates R R₁) :
    Dominates O R₁ :=
  ⟨le_trans h2.1 h1.1, h2.2.trans h1.2⟩

theorem exists_centre_of_isPrincipalizingBlowupModel {D : Derivation k K K} {X W : Model k K} (hW : IsPrincipalizingBlowupModel D X W) {E : Subalgebra k K}
    (hE : E ∈ W) : ∃ R₀ ∈ X, Dominates E R₀ := by
  obtain ⟨J, -, -, rfl, -⟩ := hW
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hE
  exact ⟨R, hR, hdom⟩

theorem mul_derivation_div (D : Derivation k K K) (l a b : K) :
    l * D (a / b) = (b * (l * D a) - a * (l * D b)) * (b⁻¹) ^ 2 := by
  rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; ring

end VR
end Foliation.Curves.GlobalStep

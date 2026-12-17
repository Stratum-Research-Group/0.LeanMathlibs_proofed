import Desingularization.SemistableReduction.AbhyankarInequality.MonomialValue
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarMonomialValue
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem hasLeadingTerms_of_isImmediate {T : Set Ω} {K L : IntermediateField k Ω} (hT : HasLeadingTerms w T K)
    (hI : IsImmediate w K L) : HasLeadingTerms w T L := by
  intro a ha h0
  obtain ⟨c, hc, hac⟩ := hI a ha h0
  have hwc : w c = w a := Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hwc
    exact h0 ((Valuation.zero_iff w).1 hwc.symm)
  obtain ⟨t, ht, hct⟩ := hT c hc hc0
  refine ⟨t, ht, ?_⟩
  calc w (a - t) = w ((a - c) + (c - t)) := by ring_nf
    _ ≤ max (w (a - c)) (w (c - t)) := Valuation.map_add _ _ _
    _ < w a := max_lt hac (hwc ▸ hct)

theorem exists_isSeparable_pow_pow (p : ℕ) [hp : Fact p.Prime] [CharP k p] (F : IntermediateField k Ω) (a : Ω)
    (ha : IsIntegral F a) : ∃ n : ℕ, IsSeparable F (a ^ p ^ n) := by
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible (p := p) (minpoly.irreducible ha)
    hp.out.ne_zero
  refine ⟨n, ?_⟩
  have h0 : aeval (a ^ p ^ n) g = 0 := by
    rw [← expand_aeval, hgf, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd F _ h0)

theorem mem_of_pow_pow_mem (p : ℕ) (F L : IntermediateField k Ω) (hins : ∀ z ∈ L, z ^ p ∈ F → z ∈ F) :
    ∀ n : ℕ, ∀ b ∈ L, b ^ p ^ n ∈ F → b ∈ F
  | 0 => fun b _ h => by simpa using h
  | n + 1 => fun b hb h => hins b hb (mem_of_pow_pow_mem p F L hins n (b ^ p) (pow_mem hb p)
      (by rwa [← pow_mul, ← pow_succ']))

theorem isIntegral_of_isIntegral_tower (K F baseField : IntermediateField k Ω) (hA : baseField ≤ F) (hK : ∀ c ∈ K, IsIntegral baseField c)
    (a : Ω) (ha : IsIntegral K a) : IsIntegral F a := by
  have hKF : ∀ c ∈ (K : Set Ω), IsIntegral F c := by
    intro c hc
    letI : Algebra baseField F := (IntermediateField.inclusion hA).toRingHom.toAlgebra
    haveI : IsScalarTower baseField F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact (hK c hc).tower_top
  set KF := IntermediateField.adjoin F (K : Set Ω)
  haveI : Algebra.IsAlgebraic F KF := isAlgebraic_adjoin hKF
  let φ : K →+* KF :=
    { toFun := fun c => ⟨c, subset_adjoin F _ c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra K KF := φ.toAlgebra
  haveI : IsScalarTower K KF Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact isIntegral_trans (R := F) (A := KF) a ha.tower_top

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarMonomialValue

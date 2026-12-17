import Desingularization.SemistableReduction.SameTranscendenceDegree.MinpolySplittingField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace RootDistance
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem infDist_le_valuation_sub {E : IntermediateField k Ω} {T c : Ω} (hc : c ∈ E) : infDist w T E ≤ w (T - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : E)

theorem infDist_antitone {E E' : IntermediateField k Ω} (h : E ≤ E') (T : Ω) : infDist w T E' ≤ infDist w T E :=
  le_ciInf fun c => infDist_le_valuation_sub w (h c.2)

theorem exists_valuation_sub_lt_of_infDist_lt {E : IntermediateField k Ω} {T : Ω} {r : ℝ≥0} (h : infDist w T E < r) :
    ∃ c ∈ E, w (T - c) < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

theorem valuation_sub_lt_of_lt_of_lt {x y g : Ω} {c : ℝ≥0} (hx : w (x - g) < c) (hy : w (g - y) < c) : w (x - y) < c := by
  have : x - y = (x - g) + (g - y) := by ring
  rw [this]; exact w.map_add_lt hx hy

theorem isIntegral_mono {F F' : IntermediateField k Ω} (h : F ≤ F') {x : Ω} (hx : IsIntegral F x) :
    IsIntegral F' x := by
  let _ : Algebra F F' := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F F' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_of_mem_sup_adjoin {F : IntermediateField k Ω} {x : Ω} (hx : IsIntegral F x) :
    ∀ y ∈ F ⊔ k⟮x⟯, IsIntegral F y := by
  intro y hy
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hy
  have := adjoin.finiteDimensional hx
  exact (Algebra.IsIntegral.isIntegral (⟨y, hy⟩ : F⟮x⟯)).map (IsScalarTower.toAlgHom F F⟮x⟯ Ω)

section
variable (p : ℕ) [Fact p.Prime] [CharP Ω p]

theorem valuation_sub_pow_prime_pow (x y : Ω) (n : ℕ) : w (x ^ p ^ n - y ^ p ^ n) = w (x - y) ^ p ^ n := by
  rw [← sub_pow_char_pow, map_pow]

theorem pow_prime_pow_lt_iff {a b : ℝ≥0} (n : ℕ) : a ^ p ^ n < b ^ p ^ n ↔ a < b :=
  pow_lt_pow_iff_left₀ (by positivity) (by positivity) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end

theorem exists_isSeparable_pow_prime_pow (p : ℕ) [Fact p.Prime] {F : Type u} [Field F] [Algebra F Ω] [CharP F p] {τ : Ω}
    (hτ : IsIntegral F τ) : ∃ e : ℕ, IsSeparable F (τ ^ p ^ e) := by
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible p (minpoly.irreducible hτ)
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, hg.of_dvd (minpoly.dvd _ _ ?_)⟩
  rw [← expand_aeval, hgf, minpoly.aeval]

def subgroupMovingLessThan {E : IntermediateField k Ω} {M : IntermediateField E Ω} [FiniteDimensional E M]
    (hG : IsConjugateIsometric w E) (t : M) (R : ℝ≥0) (hR : 0 < R) : Subgroup (M ≃ₐ[E] M) where
  carrier := {σ | w ((σ t : M) - (t : Ω)) < R}
  one_mem' := by simpa using hR
  mul_mem' := by
    intro σ τ hσ hτ
    simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at *
    have e : ((σ (τ t) : M) : Ω) - t = ((σ (τ t - t) : M) : Ω) + (((σ t : M) : Ω) - t) := by
      simp [map_sub]
    rw [e]
    refine w.map_add_lt ?_ hσ
    rw [valuation_algEquiv_apply_eq w hG]; simpa using hτ
  inv_mem' := by
    intro σ hσ
    simp only [Set.mem_ofPred_eq, AlgEquiv.aut_inv] at *
    have e : ((σ.symm t : M) : Ω) - t = ((σ.symm t - t : M) : Ω) := by simp
    rw [e, ← valuation_algEquiv_apply_eq w hG σ, map_sub, AlgEquiv.apply_symm_apply]
    push_cast
    rw [w.map_sub_swap]; exact hσ

theorem mem_subgroupMovingLessThan_iff {E : IntermediateField k Ω} {M : IntermediateField E Ω} [FiniteDimensional E M]
    {hG : IsConjugateIsometric w E} {t : M} {R : ℝ≥0} {hR : 0 < R} {σ : M ≃ₐ[E] M} :
    σ ∈ subgroupMovingLessThan w hG t R hR ↔ w ((σ t : M) - (t : Ω)) < R := Iff.rfl

end RootDistance
end Desingularization.SemistableReduction.GoodCharts

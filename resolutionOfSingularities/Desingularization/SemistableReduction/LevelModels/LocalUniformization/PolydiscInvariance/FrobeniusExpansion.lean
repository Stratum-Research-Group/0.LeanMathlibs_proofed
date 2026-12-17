import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DeformedEmbeddingSeparability
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k Ω T : Type u} [Field k] [Field Ω] [Algebra k Ω] [CommRing T] [Algebra k T]

def eqLocus (R₁ R₂ : IntermediateField k Ω) (f : R₁ →ₐ[k] T) (g : R₂ →ₐ[k] T) : IntermediateField k Ω where
  carrier := {z | ∃ (h₁ : z ∈ R₁) (h₂ : z ∈ R₂), f ⟨z, h₁⟩ = g ⟨z, h₂⟩}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha⟩ ⟨hb1, hb2, hb⟩
    refine ⟨R₁.mul_mem ha1 hb1, R₂.mul_mem ha2 hb2, ?_⟩
    have e1 := map_mul f ⟨a, ha1⟩ ⟨b, hb1⟩
    have e2 := map_mul g ⟨a, ha2⟩ ⟨b, hb2⟩
    exact (e1.trans (by rw [ha, hb])).trans e2.symm
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha⟩ ⟨hb1, hb2, hb⟩
    refine ⟨R₁.add_mem ha1 hb1, R₂.add_mem ha2 hb2, ?_⟩
    have e1 := map_add f ⟨a, ha1⟩ ⟨b, hb1⟩
    have e2 := map_add g ⟨a, ha2⟩ ⟨b, hb2⟩
    exact (e1.trans (by rw [ha, hb])).trans e2.symm
  algebraMap_mem' c := ⟨R₁.algebraMap_mem c, R₂.algebraMap_mem c, by
    have e1 := f.commutes c
    have e2 := g.commutes c
    exact e1.trans e2.symm⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha⟩
    refine ⟨R₁.inv_mem ha1, R₂.inv_mem ha2, ?_⟩
    by_cases h0 : a = 0
    · subst h0
      have e1 : f ⟨(0 : Ω)⁻¹, R₁.inv_mem ha1⟩ = 0 := by
        rw [show (⟨(0 : Ω)⁻¹, R₁.inv_mem ha1⟩ : R₁) = 0 from Subtype.ext (by simp), map_zero]
      have e2 : g ⟨(0 : Ω)⁻¹, R₂.inv_mem ha2⟩ = 0 := by
        rw [show (⟨(0 : Ω)⁻¹, R₂.inv_mem ha2⟩ : R₂) = 0 from Subtype.ext (by simp), map_zero]
      rw [e1, e2]
    · have m1 : f ⟨a, ha1⟩ * f ⟨a⁻¹, R₁.inv_mem ha1⟩ = 1 := by
        rw [← map_mul, show (⟨a, ha1⟩ * ⟨a⁻¹, R₁.inv_mem ha1⟩ : R₁) = 1 from Subtype.ext (by simp [h0]), map_one]
      have m2 : g ⟨a, ha2⟩ * g ⟨a⁻¹, R₂.inv_mem ha2⟩ = 1 := by
        rw [← map_mul, show (⟨a, ha2⟩ * ⟨a⁻¹, R₂.inv_mem ha2⟩ : R₂) = 1 from Subtype.ext (by simp [h0]), map_one]
      calc f ⟨a⁻¹, _⟩ = f ⟨a⁻¹, _⟩ * (g ⟨a, ha2⟩ * g ⟨a⁻¹, R₂.inv_mem ha2⟩) := by rw [m2, mul_one]
        _ = (f ⟨a, ha1⟩ * f ⟨a⁻¹, R₁.inv_mem ha1⟩) * g ⟨a⁻¹, R₂.inv_mem ha2⟩ := by rw [ha]; ring
        _ = g ⟨a⁻¹, _⟩ := by rw [m1, one_mul]

end

section
variable {R : Type u} [CommRing R] {σ τ : Type}

theorem constantCoeff_subst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (h0 : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ R) : constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
    have : constantCoeff (d.prod fun s e => a s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero hi (by rw [map_pow, h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    rw [this, smul_zero]

theorem expand_injective (p : ℕ) (hp : p ≠ 0) : Function.Injective (expand p hp : MvPowerSeries σ R → MvPowerSeries σ R) := by
  intro F G h
  ext m
  rw [← coeff_expand_smul p hp F m, ← coeff_expand_smul p hp G m, h]

theorem map_injective {S : Type u} [CommRing S] (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (map f : MvPowerSeries σ R → MvPowerSeries σ S) := by
  intro F G h
  ext m
  exact hf (by rw [← coeff_map, ← coeff_map, h])

variable (p : ℕ) [ExpChar R p]

theorem C_add_pow_expChar_pow (n : ℕ) (a : R) (φ : MvPowerSeries σ R) :
    (C a + φ) ^ p ^ n = C (a ^ p ^ n) + expand (p ^ n) (pow_ne_zero n (expChar_ne_zero R p)) (map (iterateFrobenius R p n) φ) := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p), map_add, map_add, expand_C, map_C, map_expand,
    iterateFrobenius_def]

theorem eq_of_pow_expChar_pow_eq [IsReduced R] (n : ℕ) {F G : MvPowerSeries σ R} (h : F ^ p ^ n = G ^ p ^ n) : F = G := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p), ← map_iterateFrobenius_expand p (expChar_ne_zero R p)] at h
  exact expand_injective _ _ (map_injective _ (iterateFrobenius_inj R p n) h)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc

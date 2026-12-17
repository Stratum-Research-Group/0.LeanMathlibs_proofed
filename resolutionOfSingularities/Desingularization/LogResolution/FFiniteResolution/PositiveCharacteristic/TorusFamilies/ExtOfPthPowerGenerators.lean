import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k : Type u} [Field k]

theorem eqOn_adjoin {K L : Type u} [Field K] [Algebra k K] [CommRing L] [Algebra k L] (S : Set K)
    (φ ψ : K →ₐ[k] L) (h : ∀ f ∈ S, φ f = ψ f) : ∀ f ∈ IntermediateField.adjoin k S, φ f = ψ f := by
  intro f hf
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h2 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [h2, mul_one]
      _ = (φ x * φ x⁻¹) * ψ x⁻¹ := by rw [← hx]; ring
      _ = ψ x⁻¹ := by rw [h1, one_mul]

theorem eq_of_adjoin_eq_top_of_eqOn {K L : Type u} [Field K] [Algebra k K] [CommRing L] [Algebra k L] (S : Set K)
    (φ ψ : K →ₐ[k] L) (hS : IntermediateField.adjoin k S = ⊤) (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ := by
  ext f
  exact eqOn_adjoin S φ ψ h f (by rw [hS]; trivial)

theorem ringHom_eqOn_adjoin {K L : Type u} [Field K] [Algebra k K] [CommRing L] (S : Set K)
    (φ ψ : K →+* L) (hk : ∀ c : k, φ (algebraMap k K c) = ψ (algebraMap k K c)) (h : ∀ f ∈ S, φ f = ψ f) :
    ∀ f ∈ IntermediateField.adjoin k S, φ f = ψ f := by
  intro f hf
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact hk x
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h2 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [h2, mul_one]
      _ = (φ x * φ x⁻¹) * ψ x⁻¹ := by rw [← hx]; ring
      _ = ψ x⁻¹ := by rw [h1, one_mul]

theorem primeSubfieldAlgHom_ext_of_adjoin_eq_top {K L : Type u} [Field K] [Algebra k K] [CommRing L] [Algebra (⊥ : Subfield k) L] (S : Set K)
    (φ ψ : K →ₐ[(⊥ : Subfield k)] L) (hS : IntermediateField.adjoin k S = ⊤)
    (hk : ∀ c : k, φ (algebraMap k K c) = ψ (algebraMap k K c)) (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ := by
  ext f
  exact ringHom_eqOn_adjoin S φ.toRingHom ψ.toRingHom hk h f (by rw [hS]; trivial)

theorem eqOn_of_isPGenerating {K L : Type u} [Field K] [Algebra k K] [CommRing L] [Nontrivial L] {σ : Type} {R : Subalgebra k K}
    {S : Set K} (hS : GlobalPresentations.IsPGenerating R S) (φ ψ : K →+* MvPowerSeries σ L)
    (hc : ∀ f ∈ R, constantCoeff (φ f) = constantCoeff (ψ f)) (hx' : ∀ x ∈ S, φ x = ψ x) : ∀ f ∈ R, φ f = ψ f := by
  obtain ⟨hp, hSR, hgen⟩ := hS
  obtain ⟨hpp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp
  have : Fact (ringExpChar K).Prime := ⟨hpp⟩
  have : CharP (MvPowerSeries σ L) (ringExpChar K) := charP_of_injective_ringHom φ.injective _
  have key : ∀ n : ℕ, ∀ f ∈ R, ((n + 1 : ℕ) : ℕ∞) ≤ (φ f - ψ f).order := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have : (1 : ℕ∞) ≤ (φ f - ψ f).order :=
        one_le_order_iff_constCoeff_eq_zero.2 (by rw [map_sub, hc f hf, sub_self])
      simpa using this
    | succ n ih =>
      intro f hf
      have hf' := hgen f hf
      clear hf
      induction hf' using Subring.closure_induction with
      | mem x hx =>
        rcases hx with ⟨g, hg, rfl⟩ | hx
        · rw [map_pow, map_pow, ← sub_pow_char]
          refine le_trans ?_ (le_order_pow _)
          refine le_trans ?_ (nsmul_le_nsmul_right (ih g hg) _)
          rw [nsmul_eq_mul, ← Nat.cast_mul]
          exact_mod_cast (by nlinarith : n + 1 + 1 ≤ ringExpChar K * (n + 1))
        · rw [hx' x hx]; simp
      | zero => simp
      | one => simp
      | add x y _ _ hx hy =>
        have e : φ (x + y) - ψ (x + y) = (φ x - ψ x) + (φ y - ψ y) := by simp only [map_add]; ring
        rw [e]; exact le_trans (le_min hx hy) min_order_le_add
      | neg x _ hx =>
        have e : φ (-x) - ψ (-x) = (-1) * (φ x - ψ x) := by simp only [map_neg]; ring
        rw [e]; exact le_trans (le_trans hx le_add_self) le_order_mul
      | mul x y _ _ hx hy =>
        have e : φ (x * y) - ψ (x * y) = φ x * (φ y - ψ y) + ψ y * (φ x - ψ x) := by simp only [map_mul]; ring
        rw [e]
        exact le_trans (le_min (le_trans (le_trans hy le_add_self) le_order_mul)
          (le_trans (le_trans hx le_add_self) le_order_mul)) min_order_le_add
  intro f hf
  refine sub_eq_zero.1 (MvPowerSeries.ext fun d => ?_)
  rw [map_zero]
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) (key d.degree f hf))

theorem ext_of_generatesOverPthPowers {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K)
    (φ ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ L) (hsep : GeneratesOverPthPowers k x)
    (hc : ∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) (hx : ∀ i, φ (x i) = ψ (x i)) : φ = ψ :=
  AlgHom.ext fun f => eqOn_of_isPGenerating hsep φ.toRingHom ψ.toRingHom (fun f _ => hc f)
    (by rintro _ ⟨i, rfl⟩; exact hx i) f trivial

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension

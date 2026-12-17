import Foliation.Curves.GlobalStep.ValuationPolynomialBounds

namespace Foliation.Curves.GlobalStep

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem val_exists_intCast_of_ne_zero (μ : AddValuation K (WithTop ℤ)) (x : K) (hx : x ≠ 0) : ∃ a : ℤ, μ x = a := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (by rwa [Ne, AddValuation.top_iff] : μ x ≠ ⊤)
  exact ⟨a, ha.symm⟩

theorem val_pow_of_val_eq_one (μ : AddValuation K (WithTop ℤ)) (s : K) (hs : μ s = 1) (m : ℕ) :
    μ (s ^ m) = ((m : ℤ) : WithTop ℤ) := by
  rw [μ.map_pow, hs]; simp

section DVRGen

variable (μ : AddValuation K (WithTop ℤ)) (s : K) (hs : μ s = 1)
  (E : IntermediateField k K) (hsE : s ∈ E) (R : Subalgebra k K)
  (hR : ∀ x, x ∈ R ↔ x ∈ E ∧ 0 ≤ μ x)

include hR in
theorem valSubalgebra_isUnit_iff_val_eq_zero (r : R) : IsUnit r ↔ μ (r : K) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := congrArg (fun x : R => μ (x : K)) u.mul_inv
    simp only [MulMemClass.coe_mul, μ.map_mul, OneMemClass.coe_one, μ.map_one] at h1
    have h2 := ((hR _).mp u.1.2).2
    have h3 := ((hR _).mp u⁻¹.1.2).2
    exact ((add_eq_zero_iff_of_nonneg h2 h3).mp h1).1
  · intro h
    have hr : (r : K) ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at h; exact WithTop.top_ne_zero h
    have hmem : (r : K)⁻¹ ∈ R :=
      (hR _).mpr ⟨E.inv_mem ((hR _).mp r.2).1, by rw [μ.map_inv, h, neg_zero]⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (by simp [hr])⟩

include hs in
theorem ne_zero_of_val_eq_one : s ≠ 0 := by
  intro h; rw [h, AddValuation.map_zero] at hs; exact WithTop.top_ne_one hs

include hs hsE hR in
theorem valSubalgebra_uniformizer_mem : s ∈ R := (hR s).mpr ⟨hsE, by rw [hs]; norm_num⟩

include hs hsE hR in
theorem valSubalgebra_irreducible_uniformizer : Irreducible (⟨s, valSubalgebra_uniformizer_mem μ s hs E hsE R hR⟩ : R) := by
  constructor
  · rw [valSubalgebra_isUnit_iff_val_eq_zero μ E R hR]; simp [hs]
  · intro a b hab
    have hab' : s = (a : K) * (b : K) := by
      have := congrArg (fun x : R => (x : K)) hab; simpa using this
    have hs0 := ne_zero_of_val_eq_one μ s hs
    have ha0 : (a : K) ≠ 0 := by intro h; rw [h, zero_mul] at hab'; exact hs0 hab'
    have hb0 : (b : K) ≠ 0 := by intro h; rw [h, mul_zero] at hab'; exact hs0 hab'
    obtain ⟨α, hα⟩ := val_exists_intCast_of_ne_zero μ _ ha0
    obtain ⟨β, hβ⟩ := val_exists_intCast_of_ne_zero μ _ hb0
    have h1 : α + β = 1 := by
      have := congrArg μ hab'
      rw [μ.map_mul, hα, hβ, hs] at this
      exact_mod_cast this.symm
    have hα0 : 0 ≤ α := by have := ((hR _).mp a.2).2; rw [hα] at this; exact_mod_cast this
    have hβ0 : 0 ≤ β := by have := ((hR _).mp b.2).2; rw [hβ] at this; exact_mod_cast this
    rcases (show α = 0 ∨ β = 0 by omega) with h | h
    · left; rw [valSubalgebra_isUnit_iff_val_eq_zero μ E R hR, hα, h]; rfl
    · right; rw [valSubalgebra_isUnit_iff_val_eq_zero μ E R hR, hβ, h]; rfl

include hs hsE hR in
theorem valSubalgebra_hasUnitMulPowIrreducibleFactorization : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization R := by
  refine ⟨⟨s, valSubalgebra_uniformizer_mem μ s hs E hsE R hR⟩, valSubalgebra_irreducible_uniformizer μ s hs E hsE R hR, fun {x} hx => ?_⟩
  have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨a, ha⟩ := val_exists_intCast_of_ne_zero μ _ hx'
  have ha0 : 0 ≤ a := by have := ((hR _).mp x.2).2; rw [ha] at this; exact_mod_cast this
  lift a to ℕ using ha0 with m
  have hs0 := ne_zero_of_val_eq_one μ s hs
  have hsm : (s ^ m : K) ≠ 0 := pow_ne_zero _ hs0
  have hv : μ ((x : K) / s ^ m) = 0 := by
    have h1 : μ ((x : K) / s ^ m) + μ (s ^ m) = μ x := by
      rw [← μ.map_mul, div_mul_cancel₀ _ hsm]
    rw [ha, val_pow_of_val_eq_one μ s hs m] at h1
    exact WithTop.add_right_cancel (WithTop.coe_ne_top) (h1.trans (zero_add _).symm)
  have hu : (x : K) / s ^ m ∈ R :=
    (hR _).mpr ⟨div_mem ((hR _).mp x.2).1 (pow_mem hsE m), by rw [hv]⟩
  refine ⟨m, ((valSubalgebra_isUnit_iff_val_eq_zero μ E R hR ⟨_, hu⟩).mpr hv).unit, Subtype.ext ?_⟩
  simp [mul_div_cancel₀ _ hsm]

include hs hsE hR in
theorem valSubalgebra_isDiscreteValuationRing : IsDiscreteValuationRing R :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization (valSubalgebra_hasUnitMulPowIrreducibleFactorization μ s hs E hsE R hR)

include hs hsE hR in
theorem valSubalgebra_maximalIdeal_eq_span_uniformizer [IsLocalRing R] :
    IsLocalRing.maximalIdeal R = Ideal.span {(⟨s, valSubalgebra_uniformizer_mem μ s hs E hsE R hR⟩ : R)} := by
  have := valSubalgebra_isDiscreteValuationRing μ s hs E hsE R hR
  exact (valSubalgebra_irreducible_uniformizer μ s hs E hsE R hR).maximalIdeal_eq

end DVRGen

end Foliation.Curves.GlobalStep

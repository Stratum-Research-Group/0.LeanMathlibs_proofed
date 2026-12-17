import Desingularization.LogResolution.StableChartRefinement.StabilityHypotheses
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace StableToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def PreservesBallNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra k Ω) (h : Ω ≃ₐ[k] Ω) : Prop :=
  ∀ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S R₀.x π → ∃ π'' : S₀ →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S₀ R₀.x π'' ∧
    ∀ f ∈ A₀, ∀ (f' : S) (f₀ : S₀), (f' : Ω) = h f → (f₀ : Ω) = f → ‖π f'‖ = ‖π'' f₀‖

theorem normValuation_le_one_of_mem_centerRing {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : ∀ f ∈ C.R, normValuation Ω f ≤ 1 := by
  obtain ⟨κ, B, hB, hRB⟩ := C.aff
  intro f hf
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, -, h1, rfl⟩ := hf'
  rw [map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem normValuation_map_eq_monomialCoords {S₀ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (i : Fin r) (f : S₀) (hf : (f : Ω) = x i) : normValuation Ω (π f) = normValuation Ω (x i) := by
  have hlt := hb.2 i f hf
  rw [← hf] at hlt ⊢
  exact Valuation.map_eq_of_sub_lt _ hlt

theorem normValuation_map_eq_one_of_isInUnitBall {S₀ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (f : S₀) (hf : normValuation Ω (f : Ω) = 1) : normValuation Ω (π f) = 1 := by
  obtain ⟨θ, hθ, hθf⟩ := hb.1
  have hlt := (hθf f).trans_lt hθ
  rw [← hf] at hlt ⊢
  exact Valuation.map_eq_of_sub_lt _ hlt

theorem normValuation_map_le_one_of_isInUnitBall {S₀ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (f : S₀) (hf : normValuation Ω (f : Ω) ≤ 1) : normValuation Ω (π f) ≤ 1 := by
  obtain ⟨θ, hθ, hθf⟩ := hb.1
  have h1 := (hθf f).trans_lt hθ
  have hsplit : π f = (π f - f) + f := by ring
  rw [hsplit]
  exact (Valuation.map_add _ _ _).trans (max_le h1.le hf)

theorem normValuation_map_monomial_of_isInUnitBall {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (S₀ : Subalgebra k Ω) (hR : R₀.R ≤ S₀)
    (π : S₀ →ₐ[k] Ω) (hb : IsInUnitBall (normValuation Ω) S₀ R₀.x π) (μ : S₀) (hμ : R₀.IsMonomial (μ : Ω)) :
    normValuation Ω (π μ) = normValuation Ω (μ : Ω) := by
  obtain ⟨e, he, we, c, hc⟩ := hμ
  have hx0 : ∀ i, R₀.x i ≠ 0 := R₀.valIndep.1
  let xs : Fin R₀.r → S₀ := fun i => ⟨R₀.x i, hR (R₀.x_mem i).1⟩
  let es : S₀ := ⟨e, hR he⟩
  let pos : S₀ := ∏ i, xs i ^ (c i).toNat
  let neg : S₀ := ∏ i, xs i ^ (-c i).toNat
  have hpos : (pos : Ω) = ∏ i, R₀.x i ^ (c i).toNat := by simp [pos, xs]
  have hneg : (neg : Ω) = ∏ i, R₀.x i ^ (-c i).toNat := by simp [neg, xs]
  have key : ∀ i, R₀.x i ^ c i * R₀.x i ^ (-c i).toNat = R₀.x i ^ (c i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    omega
  have iden : μ * neg = es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hc, hneg, hpos, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [key]
    rfl
  have vx : ∀ i, normValuation Ω (π (xs i)) = normValuation Ω (R₀.x i) := fun i => normValuation_map_eq_monomialCoords hb i (xs i) rfl
  have vpos : normValuation Ω (π pos) = normValuation Ω (pos : Ω) := by
    rw [hpos]
    simp only [pos, map_prod, map_pow, vx]
  have vneg : normValuation Ω (π neg) = normValuation Ω (neg : Ω) := by
    rw [hneg]
    simp only [neg, map_prod, map_pow, vx]
  have vneg0 : normValuation Ω (neg : Ω) ≠ 0 := by
    rw [hneg, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ (hx0 i))
  have ve : normValuation Ω (π es) = 1 := normValuation_map_eq_one_of_isInUnitBall hb es we
  have i1 : normValuation Ω (π μ) * normValuation Ω (neg : Ω) = normValuation Ω (pos : Ω) := by
    rw [← vneg, ← map_mul, ← map_mul, iden, map_mul, map_mul, ve, one_mul, vpos]
  have i2 : normValuation Ω (μ : Ω) * normValuation Ω (neg : Ω) = normValuation Ω (pos : Ω) := by
    rw [← map_mul, ← Subalgebra.coe_mul, iden, Subalgebra.coe_mul, map_mul]
    change normValuation Ω e * _ = _
    rw [we, one_mul]
  exact mul_right_cancel₀ vneg0 (i1.trans i2.symm)

theorem ne_zero_of_isMonomial {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (μ : Ω) (hμ : R₀.IsMonomial μ) : μ ≠ 0 := by
  obtain ⟨e, -, we, c, rfl⟩ := hμ
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at we
  exact mul_ne_zero e0 (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (R₀.valIndep.1 i))

theorem monomialNormBound_of_preservesBallNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra k Ω)
    (hA₀ : A₀ ≤ R₀.R) (hR : R₀.R ≤ S₀) (h : Ω ≃ₐ[k] Ω) (hM : ∀ f ∈ A₀, h f ∈ S)
    (hB : PreservesBallNorms R₀ A₀ S S₀ h) : MonomialNormBound R₀ A₀ S h := by
  refine ⟨hM, fun π hπ m hm μ hμ hmono hq m' μ' hm' hμ' => ?_⟩
  obtain ⟨π'', hb, hn⟩ := hB π hπ
  have cv : ∀ (f' : S) (f₀ : S₀), ‖π f'‖ = ‖π'' f₀‖ → normValuation Ω (π f') = normValuation Ω (π'' f₀) :=
    fun f' f₀ e => by
      change ‖(π f' : Ω)‖₊ = ‖(π'' f₀ : Ω)‖₊
      exact NNReal.eq e
  let μ₀ : S₀ := ⟨μ, hR (hA₀ hμ)⟩
  let q₀ : S₀ := ⟨m / μ, hR hq⟩
  let m₀ : S₀ := ⟨m, hR (hA₀ hm)⟩
  have eμ : normValuation Ω (π μ') = normValuation Ω μ :=
    (cv μ' μ₀ (hn μ hμ μ' μ₀ hμ' rfl)).trans (normValuation_map_monomial_of_isInUnitBall R₀ S₀ hR π'' hb μ₀ hmono)
  refine ⟨eμ, ?_⟩
  have μ0 : μ ≠ 0 := ne_zero_of_isMonomial R₀ μ hmono
  have hm₀ : m₀ = μ₀ * q₀ := Subtype.ext (by simp [m₀, μ₀, q₀, mul_div_cancel₀ _ μ0])
  rw [cv m' m₀ (hn m hm m' m₀ hm' rfl), hm₀, map_mul, map_mul,
    normValuation_map_monomial_of_isInUnitBall R₀ S₀ hR π'' hb μ₀ hmono]
  exact mul_le_of_le_one_right' (normValuation_map_le_one_of_isInUnitBall hb q₀ (normValuation_le_one_of_mem_centerRing R₀ _ hq))

end StableToricRefinement

end Desingularization.LogResolution.PushedBall

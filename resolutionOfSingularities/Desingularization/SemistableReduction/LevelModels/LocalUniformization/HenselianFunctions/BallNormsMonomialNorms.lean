import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PreservesMonomialNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def PreservesBallNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : Ω ≃ₐ[k] Ω) : Prop :=
  ∀ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S R₀.x π → ∃ π'' : S₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S₀ R₀.x π'' ∧
    ∀ f ∈ A₀, ∀ (f' : S) (f₀ : S₀), (f' : Ω) = h f → (f₀ : Ω) = f → ‖π f'‖ = ‖π'' f₀‖

theorem normValuation_le_one_of_mem_ring {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : ∀ f ∈ C.R, normValuation Ω f ≤ 1 := by
  obtain ⟨B, hB, hRB⟩ := C.aff
  intro f hf
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, -, h1, rfl⟩ := hf'
  rw [map_div₀, h1, div_one]; exact hB.2.1 g hg

theorem normValuation_map_boundaryCoord_of_isInUnitBall {S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (i : Fin r) (f : S₀) (hf : (f : Ω) = x i) : normValuation Ω (π f) = normValuation Ω (x i) := by
  have := hb.2 i f hf
  rw [← hf] at this ⊢
  exact Valuation.map_eq_of_sub_lt _ this

theorem normValuation_map_eq_one_of_isInUnitBall {S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (f : S₀) (hf : normValuation Ω (f : Ω) = 1) : normValuation Ω (π f) = 1 := by
  have := hb.1 f
  rw [← hf] at this ⊢
  exact Valuation.map_eq_of_sub_lt _ this

theorem normValuation_map_le_one_of_isInUnitBall {S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hb : IsInUnitBall (normValuation Ω) S₀ x π) (f : S₀) (hf : normValuation Ω (f : Ω) ≤ 1) : normValuation Ω (π f) ≤ 1 := by
  have h1 := hb.1 f
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h1.le hf)

theorem normValuation_map_of_isMonomial {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hR : R₀.R ≤ S₀)
    (π : S₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hb : IsInUnitBall (normValuation Ω) S₀ R₀.x π) (μ : S₀) (hμ : R₀.IsMonomial (μ : Ω)) :
    normValuation Ω (π μ) = normValuation Ω (μ : Ω) := by
  obtain ⟨γ, hγ, e, he, we, c, hc⟩ := hμ
  obtain ⟨gn, gd, hgd, hg⟩ : ∃ gn gd : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap k Ω gd.1 ≠ 0 ∧
      algebraMap k Ω gd.1 * algebraMap k Ω γ = algebraMap k Ω gn.1 := by
    by_cases h : normValuation Ω (algebraMap k Ω γ) ≤ 1
    · exact ⟨⟨γ, h⟩, ⟨1, by simp⟩, by simp, by simp⟩
    · have h' : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact ⟨⟨1, by simp⟩, ⟨γ⁻¹, h'⟩, by simpa using hγ, by simp [hγ]⟩
  let cn : S₀ := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S₀ gn
  let cd : S₀ := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S₀ gd
  have hcn : (cn : Ω) = algebraMap k Ω gn.1 := rfl
  have hcd : (cd : Ω) = algebraMap k Ω gd.1 := rfl
  have pcn : π cn = algebraMap k Ω gn.1 := π.commutes gn
  have pcd : π cd = algebraMap k Ω gd.1 := π.commutes gd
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
    congr 1; omega
  have iden : cd * μ * neg = cn * es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hc, hneg, hpos, hcn, hcd, ← hg]
    simp only [← key, Finset.prod_mul_distrib]
    change _ = _ * _ * e * _
    ring
  have vx : ∀ i, normValuation Ω (π (xs i)) = normValuation Ω (R₀.x i) := fun i => normValuation_map_boundaryCoord_of_isInUnitBall hb i (xs i) rfl
  have vpos : normValuation Ω (π pos) = normValuation Ω (pos : Ω) := by
    rw [hpos]; simp only [pos, map_prod, map_pow, vx]
  have vneg : normValuation Ω (π neg) = normValuation Ω (neg : Ω) := by
    rw [hneg]; simp only [neg, map_prod, map_pow, vx]
  have vneg0 : normValuation Ω (neg : Ω) ≠ 0 := by
    rw [hneg, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ (hx0 i))
  have ve : normValuation Ω (π es) = 1 := normValuation_map_eq_one_of_isInUnitBall hb es we
  have i1 : normValuation Ω (algebraMap k Ω gd.1) * normValuation Ω (π μ) * normValuation Ω (neg : Ω) = normValuation Ω (algebraMap k Ω gn.1) * normValuation Ω (pos : Ω) := by
    rw [← vneg, ← pcd, ← Valuation.map_mul, ← Valuation.map_mul, ← map_mul π, ← map_mul π, iden, map_mul π, map_mul π,
      Valuation.map_mul, Valuation.map_mul, ve, mul_one, vpos, pcn]
  have i2 : normValuation Ω (algebraMap k Ω gd.1) * normValuation Ω (μ : Ω) * normValuation Ω (neg : Ω) = normValuation Ω (algebraMap k Ω gn.1) * normValuation Ω (pos : Ω) := by
    rw [← hcd, ← Valuation.map_mul, ← Valuation.map_mul, ← Subalgebra.coe_mul, ← Subalgebra.coe_mul, iden, Subalgebra.coe_mul,
      Subalgebra.coe_mul, Valuation.map_mul, Valuation.map_mul]
    change _ * normValuation Ω e * _ = _; rw [we, mul_one, hcn]
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hgd) (mul_right_cancel₀ vneg0 (i1.trans i2.symm))

theorem ne_zero_of_isMonomial {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (μ : Ω) (hμ : R₀.IsMonomial μ) : μ ≠ 0 := by
  obtain ⟨γ, hγ, e, -, we, c, rfl⟩ := hμ
  have e0 : e ≠ 0 := by rintro rfl; simp at we
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) e0)
    (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (R₀.valIndep.1 i))

theorem preservesMonomialNorms_of_preservesBallNorms {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hA₀ : A₀ ≤ R₀.R) (hR : R₀.R ≤ S₀) (h : Ω ≃ₐ[k] Ω) (hM : ∀ f ∈ A₀, h f ∈ S)
    (hB : PreservesBallNorms R₀ A₀ S S₀ h) : PreservesMonomialNorms R₀ A₀ S h := by
  refine ⟨hM, fun π hπ m hm μ hμ hmono hq m' μ' hm' hμ' => ?_⟩
  obtain ⟨π'', hb, hn⟩ := hB π hπ
  have cv : ∀ (f' : S) (f₀ : S₀), ‖π f'‖ = ‖π'' f₀‖ → normValuation Ω (π f') = normValuation Ω (π'' f₀) := fun f' f₀ e => by
    change ‖(π f' : Ω)‖₊ = ‖(π'' f₀ : Ω)‖₊; exact NNReal.eq e
  let μ₀ : S₀ := ⟨μ, hR (hA₀ hμ)⟩
  let q₀ : S₀ := ⟨m / μ, hR hq⟩
  let m₀ : S₀ := ⟨m, hR (hA₀ hm)⟩
  have eμ : normValuation Ω (π μ') = normValuation Ω μ := (cv μ' μ₀ (hn μ hμ μ' μ₀ hμ' rfl)).trans (normValuation_map_of_isMonomial R₀ S₀ hR π'' hb μ₀ hmono)
  refine ⟨eμ, ?_⟩
  have μ0 : μ ≠ 0 := ne_zero_of_isMonomial R₀ μ hmono
  have hm₀ : m₀ = μ₀ * q₀ := Subtype.ext (by simp [m₀, μ₀, q₀, mul_div_cancel₀ _ μ0])
  rw [cv m' m₀ (hn m hm m' m₀ hm' rfl), hm₀, map_mul, map_mul,
    normValuation_map_of_isMonomial R₀ S₀ hR π'' hb μ₀ hmono]
  exact mul_le_of_le_one_right' (normValuation_map_le_one_of_isInUnitBall hb q₀ (normValuation_le_one_of_mem_ring R₀ _ hq))

end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

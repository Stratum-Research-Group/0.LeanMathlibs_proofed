import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_map_eq_one_of_mem_chart_ring {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : ∀ f : B, ‖π f‖ ≤ 1) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : ‖π ⟨e, hB he⟩‖ = 1 := by
  have hi := inv_mem_chart_ring_of_norm_eq_one C he h1
  have he0 : e ≠ 0 := by rintro rfl; simp at h1
  have hm : (⟨e, hB he⟩ : B) * ⟨e⁻¹, hB hi⟩ = 1 := Subtype.ext (by simp [he0])
  have h := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h2 := hπ ⟨e⁻¹, hB hi⟩
  have h3 := hπ ⟨e, hB he⟩
  nlinarith [norm_nonneg (π ⟨e, hB he⟩), norm_nonneg (π ⟨e⁻¹, hB hi⟩)]

theorem norm_map_eq_of_isMonomial {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : IsCentredPoint B C.x π) (f : B) (hf : C.IsMonomial (f : Ω)) : ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨γ, hγ, e, he, he1, a, hfe⟩ := hf
  obtain ⟨gn, gd, hgd, hg⟩ : ∃ gn gd : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap k Ω gd.1 ≠ 0 ∧
      algebraMap k Ω gd.1 * algebraMap k Ω γ = algebraMap k Ω gn.1 := by
    by_cases h : normValuation Ω (algebraMap k Ω γ) ≤ 1
    · exact ⟨⟨γ, h⟩, ⟨1, by simp⟩, by simp, by simp⟩
    · have h' : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact ⟨⟨1, by simp⟩, ⟨γ⁻¹, h'⟩, by simpa using hγ, by simp [hγ]⟩
  let cn : B := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B gn
  let cd : B := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B gd
  have pcn : π cn = algebraMap k Ω gn.1 := π.commutes gn
  have pcd : π cd = algebraMap k Ω gd.1 := π.commutes gd
  let xB : Fin C.r → B := fun i => ⟨C.x i, hB (C.x_mem i).1⟩
  let D : B := ∏ i, xB i ^ (-a i).toNat
  let Nn : B := cn * ⟨e, hB he⟩ * ∏ i, xB i ^ (a i).toNat
  have hx : ∀ i, ‖π (xB i)‖ = ‖C.x i‖ := fun i => (hπ.2 i (xB i) rfl)
  have hDc : (D : Ω) = ∏ i, C.x i ^ (-a i).toNat := by simp [D, xB]
  have hNc : (Nn : Ω) = algebraMap k Ω gn.1 * e * ∏ i, C.x i ^ (a i).toNat := by
    have : ((∏ i, xB i ^ (a i).toNat : B) : Ω) = ∏ i, C.x i ^ (a i).toNat := by simp [xB]
    simp only [Nn, Subalgebra.coe_mul, this]; rfl
  have he' : ‖e‖ = 1 := by rw [← coe_nnnorm, show ‖e‖₊ = 1 from he1]; rfl
  have hFD : cd * f * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hDc, hNc, hfe, ← hg]
    change algebraMap k Ω gd.1 * _ * _ = _
    rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    congr 3; refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (boundaryCoord_ne_zero C i)]; congr 1; omega
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]; simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]; simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx, pcn,
      norm_map_eq_one_of_mem_chart_ring hB π (fun g => (hπ.1 g).1) he he1, he']
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (boundaryCoord_ne_zero C i))
  have h1 : ‖algebraMap k Ω gd.1‖ * ‖π f‖ * ‖(D : Ω)‖ = ‖algebraMap k Ω gd.1‖ * ‖(f : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖algebraMap k Ω gd.1‖ * ‖π f‖ * ‖(D : Ω)‖ = ‖π cd‖ * ‖π f‖ * ‖π D‖ := by rw [hD, pcd]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← norm_mul, ← map_mul, ← map_mul, hFD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖algebraMap k Ω gd.1‖ * ‖(f : Ω)‖ * ‖(D : Ω)‖ := by
        rw [← hFD, Subalgebra.coe_mul, Subalgebra.coe_mul, norm_mul, norm_mul]; rfl
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hgd) (mul_right_cancel₀ hD0 h1)

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

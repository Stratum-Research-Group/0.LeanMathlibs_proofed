import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousSections
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {j : ℕ}
  {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t j}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.exists_isHomogeneous_unit_mul_mem_homogeneousSections (hG : GradingProperties Λ) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {A R : Subalgebra Λ H.K} (hA : H.F.G.IsHomogeneous A) (hsub : spec A ⊆ H.F.X) (hR : R ∈ spec A) {a : Fin (S.N + 1)}
    (hya : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) :
    ∃ h ∈ A, IsHomogeneous H.F.G h ∧ IsUnitIn R h ∧ h * ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya)) ∈ homogeneousSections ym d P A := by
  classical
  set u := ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya)) with hu_def
  have hu0 : u ∈ H.F.G.pc 0 := ym.deg0 _
  obtain ⟨h0, h0A, h0H, h0U, h0m⟩ := exists_isHomogeneous_denominator_of_mem_piece_zero hG hA hR (map_dehomogenize_mem ym hP hya) hu0
  have hden : ∀ c : Fin (S.N + 1), ∃ h ∈ A, IsHomogeneous H.F.G h ∧ IsUnitIn R h ∧
      h * ym.ρ ⟨S.s c / S.s a, ratio_mem_domain ym hya c⟩ ^ d ∈ A := by
    intro c
    obtain ⟨y, hy, hyR⟩ := hya c
    have e : y = ⟨S.s c / S.s a, ratio_mem_domain ym hya c⟩ := Subtype.ext hy
    rw [← e]
    exact exists_isHomogeneous_denominator_of_mem_piece_zero hG hA hR (pow_mem hyR d) (pow_mem_piece_zero (ym.deg0 y) d)
  choose hf hfA hfH hfU hfm using hden
  refine ⟨h0 * ∏ c, hf c, mul_mem h0A (prod_mem fun c _ => hfA c),
    isHomogeneous_mul h0H (Finset.prod_induction _ _ (fun x y => isHomogeneous_mul) ⟨0, H.F.G.one⟩ fun c _ => hfH c),
    isUnitIn_mul h0U (Finset.prod_induction _ _ (fun x y => isUnitIn_mul) (isUnitIn_one R) fun c _ => hfU c), ?_, ?_, ?_⟩
  · rw [mul_right_comm]; exact mul_mem h0m (prod_mem fun c _ => hfA c)
  · exact isHomogeneous_mul (isHomogeneous_mul h0H (Finset.prod_induction _ _ (fun x y => isHomogeneous_mul) ⟨0, H.F.G.one⟩ fun c _ => hfH c))
      ⟨0, hu0⟩
  · intro R' hR'
    have hR'X := hsub hR'
    have hAR' := le_of_mem_spec hR'
    obtain ⟨c, hyc⟩ := exists_index_residueMap_coordinate_div_mem ym hR'X
    rw [pullbackFormIdeal_eq_span_dehomogenize ym hP hR'X hyc]
    have e := dehomogenize_eq_ratio_pow_mul ym hP (ratio_mem_domain ym hya) (ratio_mem_domain ym hyc)
    have hprod := Finset.mul_prod_erase Finset.univ hf (Finset.mem_univ c)
    set r := h0 * (∏ c' ∈ Finset.univ.erase c, hf c') * (hf c * ym.ρ ⟨S.s c / S.s a, ratio_mem_domain ym hya c⟩ ^ d)
    have hr : r ∈ R' := hAR' (mul_mem (mul_mem h0A (prod_mem fun c _ => hfA c)) (hfm c))
    have eq : h0 * (∏ c, hf c) * u = r * ym.ρ (formQuotientByCoordinatePow ym hP c (ratio_mem_domain ym hyc)) := by
      rw [hu_def, e, map_mul, map_pow, ← hprod]; ring
    rw [eq]
    exact Submodule.smul_mem _ (⟨r, hr⟩ : R') (Submodule.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.isGeneratedOn_pullbackFormIdeal_homogeneousSections (hG : GradingProperties Λ) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {A : Subalgebra Λ H.K} (hA : H.F.G.IsHomogeneous A) (hsub : spec A ⊆ H.F.X) : IsGeneratedOn A (pullbackFormIdeal ym d P) (homogeneousSections ym d P A) := by
  refine ⟨fun f hf => hf.1, fun R hR => ?_⟩
  have hRX := hsub hR
  obtain ⟨a, hya⟩ := exists_index_residueMap_coordinate_div_mem ym hRX
  apply Set.Subset.antisymm
  · rw [pullbackFormIdeal_eq_span_dehomogenize ym hP hRX hya]
    show ((Submodule.span R _ : Submodule R H.K) : Set H.K) ⊆ ((Submodule.span R _ : Submodule R H.K) : Set H.K)
    refine Submodule.span_le.2 ?_
    rintro z rfl
    obtain ⟨h, _, _, hU, hm⟩ := exists_isHomogeneous_unit_mul_mem_homogeneousSections hG ym hP hA hsub hR hya
    have e : ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya)) = h⁻¹ * (h * ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya))) := by
      rw [inv_mul_cancel_left₀ hU.2.1]
    rw [e]
    exact Submodule.smul_mem _ (⟨h⁻¹, hU.2.2⟩ : R) (Submodule.subset_span hm)
  · show ((Submodule.span R _ : Submodule R H.K) : Set H.K) ⊆ ((Submodule.span R _ : Submodule R H.K) : Set H.K)
    exact Submodule.span_le.2 fun f hf => hf.2.2 R hR

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal

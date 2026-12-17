import Desingularization.SemistableReduction.StableCharts.ResidueIndependenceAndRegularParameters
import Desingularization.SemistableReduction.StableCharts.AdjoinImageAffineModel
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace CenterSubalgebraNormValuation
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_iff {f : Ω} : normValuation Ω f = 1 ↔ ‖f‖ = 1 := by
  rw [normValuation_eq_nnnorm, ← NNReal.coe_inj, coe_nnnorm, NNReal.coe_one]

theorem exists_finset_centerSubalgebra_le_of_norm_eq {L : IntermediateField k Ω} (φ₁ : L →ₐ[k] Ω) (S T : Finset L)
    (h : localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => φ₁ f) '' (S : Set L))) ≤
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => φ₁ f) '' (T : Set L)))) :
    ∃ D : Finset L, (∀ d ∈ D, ‖φ₁ d‖ = 1) ∧ ∀ φ₂ : L →ₐ[k] Ω, ((∀ d ∈ D, ‖φ₂ d‖ = ‖φ₁ d‖) →
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => φ₂ f) '' (S : Set L))) ≤
        localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => φ₂ f) '' (T : Set L)))) := by
  have key : ∀ s ∈ S, ∃ g ∈ Algebra.adjoin k (T : Set L), ∃ d ∈ Algebra.adjoin k (T : Set L),
      ‖φ₁ d‖ = 1 ∧ s * d = g := by
    intro s hs
    have hm : φ₁ s ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => φ₁ f) '' (S : Set L))) :=
      le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin ⟨s, hs, rfl⟩)
    obtain ⟨g, hg, d, hd, hd1, hgd⟩ := h hm
    obtain ⟨g', hg', rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hg
    obtain ⟨d', hd', rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hd
    have hd0 : φ₁ d' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hd1
      exact zero_ne_one hd1
    refine ⟨g', hg', d', hd', normValuation_eq_one_iff.1 hd1, ?_⟩
    apply φ₁.toRingHom.injective
    change φ₁ (s * d') = φ₁ g'
    rw [map_mul, hgd, div_mul_cancel₀ _ hd0]
  choose! g hg d hd hd1 hsd using key
  refine ⟨S.image d, ?_, fun φ₂ hK => ?_⟩
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
    exact hd1 s hs
  · apply localizationAtCenterSubalgebra_le_of_le
    apply Algebra.adjoin_le
    rintro _ ⟨s, hs, rfl⟩
    have h2 : ‖φ₂ (d s)‖ = 1 := by
      rw [hK _ (Finset.mem_image_of_mem d hs)]
      exact hd1 s hs
    have h20 : φ₂ (d s) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h2
      exact zero_ne_one h2
    refine ⟨φ₂ (g s), apply_mem_adjoin_image φ₂ (hg s hs), φ₂ (d s), apply_mem_adjoin_image φ₂ (hd s hs),
      normValuation_eq_one_iff.2 h2, ?_⟩
    rw [eq_div_iff h20, ← map_mul, hsd s hs]

theorem map_eval_map_aeval {L : Type*} [CommRing L] [Algebra k L] (φ : L →ₐ[k] Ω) {ι : Type*} (ft : ι → L) (a : L)
    (Q : (MvPolynomial ι k)[X]) :
    φ ((Q.map (MvPolynomial.aeval ft).toRingHom).eval a) =
      (Q.map (MvPolynomial.aeval (fun i => φ (ft i))).toRingHom).eval (φ a) := by
  rw [eval_map, eval_map]
  change φ.toRingHom (eval₂ _ a Q) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  have := MvPolynomial.comp_aeval (R := k) ft φ
  exact congrArg AlgHom.toRingHom this

theorem adjoin_centerSubalgebra (B : Subalgebra k Ω) :
    IntermediateField.adjoin k (localizationAtCenterSubalgebra (normValuation Ω) B : Set Ω) = IntermediateField.adjoin k (B : Set Ω) := by
  refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ (le_localizationAtCenterSubalgebra B))
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (IntermediateField.subset_adjoin _ _ hg) (IntermediateField.subset_adjoin _ _ hh)

theorem mem_field_of_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨B, ⟨-, -, hfrac⟩, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by
    rw [← hR]
    exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hfrac _).2 ⟨g, hg, h, hh, rfl⟩

end CenterSubalgebraNormValuation
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

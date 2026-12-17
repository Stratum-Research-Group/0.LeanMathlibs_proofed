import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedRingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isResidueMap_of_isPoint_of_surjective {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hpt : IsPoint ξ)
    (hs : Function.Surjective ρ) : IsResidueMap ξ ρ := by
  obtain ⟨A, -, hA⟩ := hpt
  have hloc : IsLocalSubalgebra ξ := (LocalSubalgebras.mem_spec_iff.1 hA).1
  have hU : ∀ f : ξ, IsUnitIn ξ (f : K) → ρ f ≠ 0 := by
    intro f hf h0
    have hm : f * (⟨(f : K)⁻¹, hf.2.2⟩ : ξ) = 1 := Subtype.ext (mul_inv_cancel₀ hf.2.1)
    have := congrArg ρ hm
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  refine ⟨hs, fun f => ⟨fun h0 hf => hU f hf h0, fun hf => ?_⟩⟩
  by_contra h0
  obtain ⟨g, hg⟩ := hs (ρ f)⁻¹
  have h1 : ρ (1 - f * g) = 0 := by rw [map_sub, map_one, map_mul, hg, mul_inv_cancel₀ h0, sub_self]
  rcases hloc ((f * g : ξ) : K) (f * g).2 with h | h
  · refine hf ⟨f.2, fun e => h.2.1 (by rw [Subalgebra.coe_mul, e, zero_mul]), ?_⟩
    have e : (f : K)⁻¹ = (g : K) * ((f * g : ξ) : K)⁻¹ := by
      have hfg := h.2.1
      rw [Subalgebra.coe_mul] at hfg ⊢
      have hf0 := left_ne_zero_of_mul hfg
      have hg0 := right_ne_zero_of_mul hfg
      field_simp
    rw [e]
    exact ξ.mul_mem g.2 h.2.2
  · exact hU (1 - f * g) h h1

theorem hasCoeffsInFieldOfDefinition_map_liftToSubalgebra (hRLev : ResidueMapPreservesLargeFieldOfDefinition vk) {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ)
    (hpt : IsPoint ξ) {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) (hL : HasCoeffsInFieldOfDefinition vk F) :
    HasCoeffsInFieldOfDefinition vk (map ρ.toRingHom (liftToSubalgebra hF)) := by
  obtain ⟨K₀, hK₀, hc⟩ := hL
  obtain ⟨K₁, -, h01, -, hL'⟩ := hRLev ξ ρ hρ hpt K₀ hK₀
  refine ⟨_, hL', fun d => ?_⟩
  rw [coeff_map, coeff_liftToSubalgebra]
  exact Subfield.subset_closure ⟨⟨coeff d F, hF d⟩, h01 (hc d), rfl⟩

theorem exists_inducesPresentation (hRLev : ResidueMapPreservesLargeFieldOfDefinition vk) (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (p : LocalPresentation vk K) : IsResidueMap ξ ρ →
    Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' → IsPoint ξ → MapsCoeffsInto p.τ ξ →
    MapsCoeffsInto p.τ (nonunitsIn ξ) → p.T ∈ ξ → ∃ p', InducesPresentation ξ ρ p p' := by
  rintro ⟨hs, hker⟩ - - hpt hk hkn hT
  rcases p with ⟨N, τ, i0, T, ε, fT, lv⟩
  have hk' : MapsCoeffsInto τ ξ := hk
  have hkn' : MapsCoeffsInto τ (nonunitsIn ξ) := hkn
  have hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictRingHom ξ τ hk' f) = 0 := by
    intro f hf
    have hn : (f : K) ∈ nonunitsIn ξ := ⟨f.2, (hker f).1 hf⟩
    ext d
    rw [coeff_map, map_zero]
    exact (hker _).2 (hkn' _ hn d).2
  have hτ' := inducedAlgHom_apply ξ ρ τ hk' hs hK
  have hid0 : ∀ x, constantCoeff (inducedAlgHom ξ ρ τ hk' hs hK x) = x := by
    intro x
    obtain ⟨f, rfl⟩ := hs x
    rw [hτ', ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    exact congrArg ρ (Subtype.ext (by
      show coeff 0 (τ f) = f
      rw [coeff_zero_eq_constantCoeff_apply]; exact i0 f))
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑(inducedAlgHom ξ ρ τ hk' hs hK) := by
    obtain ⟨K₀, hK₀, hτ0⟩ := lv
    obtain ⟨K₁, -, -, ⟨Cs, hCs⟩, hL⟩ := hRLev ξ ρ ⟨hs, hker⟩ hpt K₀ hK₀
    have h1 : ∀ f ∈ K₁, ∀ d, coeff d (τ f) ∈ K₁ := by
      rw [hCs]; exact coeff_mem_adjoin_constants_of_coeff_mem τ i0 hτ0 Cs
    refine ⟨_, hL, ChainLiftsToCube.coeff_mem_closure_of_coeff_generators_mem _ hid0 _ fun y hy d => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hτ', coeff_map]
    exact Subfield.subset_closure ⟨coeff d (restrictRingHom ξ τ hk' x), h1 x hx d, rfl⟩
  refine ⟨⟨N, inducedAlgHom ξ ρ τ hk' hs hK, hid0, ρ ⟨T, hT⟩, ε, ?_, hlev⟩, ?_⟩
  · rw [hτ', restrictRingHom_eq ξ τ hk' ⟨T, hT⟩ (G := C ⟨T, hT⟩) (by simp [fT]), map_C]
    rfl
  · rw [inducesPresentation_mk_iff]
    exact ⟨fun _ => rfl, ⟨hT, rfl⟩, isInducedAlong_of_exists_mvPowerSeries fun f => ⟨restrictRingHom ξ τ hk' f, map_val_restrictRingHom _ _ _ _, (hτ' f).symm⟩⟩

set_option maxHeartbeats 800000 in
theorem hasGroupLaw_of_inducesPresentation (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K') :
    Function.Surjective ρ → InducesPresentation ξ ρ p p' → p.HasGroupLaw → p'.HasGroupLaw := by
  intro hs hind hg
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨h, -⟩ := id hind
  subst h
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨hT, rfl⟩, hI⟩ := hind
  dsimp only [LocalPresentation.HasGroupLaw] at hg ⊢
  intro x
  obtain ⟨f, rfl⟩ := hs x
  let L : Fin N' → MvPowerSeries (Fin N' ⊕ Fin N') ξ := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if ε i then C ⟨T, hT⟩ * X (Sum.inl i) * X (Sum.inr i) else 0)
  have hL0 : ∀ i, constantCoeff (L i) = 0 := by
    intro i
    by_cases hi : ε i <;>
      simp only [L, hi, Bool.false_eq_true, if_true, if_false, RingHom.map_add, map_mul, map_zero,
        constantCoeff_C, constantCoeff_X, mul_zero, add_zero]
  have hLv : (fun i => map ξ.val.toRingHom (L i)) = fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin N' ⊕ Fin N') K) := by
    funext i
    by_cases hi : ε i <;>
      simp only [L, hi, Bool.false_eq_true, if_true, if_false, RingHom.map_add, map_mul, map_zero, map_X, map_C] <;> rfl
  obtain ⟨G, hG1, hG2⟩ := hI.exists_mvPowerSeries_map_eq f
  obtain ⟨H, hH1, hH2⟩ := (hI.composeExpansions hI).exists_mvPowerSeries_map_eq f
  have hHG : H = subst L G := map_val_injective ξ _ (by
    rw [map_subst _ L hL0, hH1, hG1, hLv]; exact hg f)
  rw [← hH2, hHG, map_subst _ L hL0, hG2]
  congr 1
  funext i
  by_cases hi : ε i <;>
    simp only [L, hi, hε i, Bool.false_eq_true, if_true, if_false, RingHom.map_add, map_mul, map_zero, map_X, map_C] <;> rfl

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties

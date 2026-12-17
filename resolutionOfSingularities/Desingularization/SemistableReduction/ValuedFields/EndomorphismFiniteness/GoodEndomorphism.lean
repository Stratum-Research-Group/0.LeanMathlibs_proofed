import Desingularization.SemistableReduction.ValuedFields.EndomorphismFiniteness.AlgebraicResidue
open Polynomial
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

theorem isGood_forall {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
    [CompleteSpace KK] [CharP KK p] (hPB : PullbackProperties.{u} p) (Z : EndomorphismData p KK) (θ : Z.K')
    (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0)
    (hgd : ‖aeval θ (derivative g)‖ = 1) (Γ : Subgroup (Z.fieldExtension ≃+* Z.fieldExtension))
    (hΓ : ∀ g ∈ Γ, (∀ y, ‖(g y : KK)‖ = ‖(y : KK)‖) ∧
      (∀ y : Z.fieldExtension, (y : KK) ∈ Z.L → g y = y) ∧ (∀ (y : Z.fieldExtension) i, (y : KK) = Z.s i → g y = y) ∧
      ∀ y : Z.fieldExtension, (y : KK) ∈ Z.F.P.map Z.K'.subtype → ((g y : Z.fieldExtension) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
        (y ≠ 0 → ‖((g y - y : Z.fieldExtension) : KK)‖ < ‖(y : KK)‖)) :
    ∀ γ ∈ Γ, AdmissibleGroup (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd) γ := by
  intro γ hγ
  have h1 := hΓ γ hγ
  have h2 := hΓ γ⁻¹ (Γ.inv_mem hγ)
  exact good_of_gamma hPB Z θ g hm hg1 hg0 hgd γ h1.1 h1.2.2.1 h1.2.2.2 h2.2.2.2

theorem endomorphism_finite_of {p : ℕ} [Fact p.Prime] (h3 : DimensionThree.SemistableReductionDimThree.{u} p) (hEndomorphismAlgebra : endomorphismAlgebra.{u} p)
    (hTraceOfWound : traceOfWound.{u} p) (hPB : PullbackProperties.{u} p) (hB : BestApproximation.{u}) (hH : restrictionOfResidue.{u}) :
    IsFiniteEndomorphism.{u} p := by
  intro KK _ _ _ _ Z hW Γ hΓ y hy hy1 hyFE
  classical
  obtain ⟨θ, g, K1, hK1, hθ₀, hm, hg1, hg0, hgd, M', hM', hWi⟩ := exists_reduction_data h3 Z hW
  have hsep : IsSeparable Z.Kc θ := isSeparable_of_isSimple g θ hg0 (fun h => by
    rw [h, norm_zero] at hgd; exact zero_ne_one hgd)
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).P, ‖x‖ = r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := Z.F.onto r hr
    exact ⟨(x : KK), Subfield.mem_map.2 ⟨x, hx, rfl⟩, hxr⟩
  have hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).P := by
    refine sphericallyComplete_of_isometry (fun x : Z.F.P =>
      (⟨((x : Z.K') : KK), Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩ : (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).P))
      (Isometry.of_dist_eq fun a b => rfl) ?_ Z.sph
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hz
    exact ⟨⟨x, hx⟩, rfl⟩
  have hac : IsAlgClosed (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).P := by
    have := Z.ac
    let f : Z.F.P →+* (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd).P :=
      ((CompletionRamification.embedding Z).comp Z.F.P.subtype).codRestrict _ (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
    have hs : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hz
      exact ⟨⟨x, hx⟩, rfl⟩
    exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, hs⟩)
  obtain ⟨u, hu⟩ := CompletionRamification.exists_unit Z θ g hm hg1 hg0 hgd K1 hK1 hPB hsep
  obtain ⟨ybar, hV, hVmem⟩ := residue_of Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi
  exact endomorphism_finite hEndomorphismAlgebra hB hH (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd) (CompletionRamification.mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi)
    (CompletionRamification.span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1) hac hsph honto u hu
    (CompletionRamification.indexSet Z θ g hm hg1 hg0 hgd K1 hK1 hM') (CompletionRamification.indexSet_bounded Z θ g hm hg1 hg0 hgd K1 hK1 hM')
    (CompletionRamification.isWound_indexSet Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi hTraceOfWound hPB hW hθ₀ hsep)
    (fun σ hσ A hAK1 hA1 hlow hdiag hAM =>
      CompletionRamification.indexSet_sup_eq Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi σ hσ A hAK1 hA1 hlow hdiag hAM)
    Z.τ (isAlgebraic_of Z θ g hm hg1 hg0 hgd) Z.K' (subfield_le_subfield Z θ g hm hg1 hg0 hgd K1 hK1) ybar hV hVmem
    Γ (isGood_forall hPB Z θ g hm hg1 hg0 hgd Γ hΓ) (fun γ hγ => (hΓ γ hγ).2.1)
    (fun γ hγ => (hΓ γ hγ).2.2.2) ⟨y, hyFE⟩ hy1 (generator_closure_le_span _ _ hy)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness

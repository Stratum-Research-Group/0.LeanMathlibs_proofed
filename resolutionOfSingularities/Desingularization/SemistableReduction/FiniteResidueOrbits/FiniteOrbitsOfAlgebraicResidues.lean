import Desingularization.SemistableReduction.FiniteResidueOrbits.ResidueAlgebraicIndependence
open Polynomial
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues
open Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem isResiduallyTrivialIsometry_of_mem {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
    [CompleteSpace KK] [CharP KK p] (hPB : OrthonormalPBasisTransfer.{u} p) (Z : ReductionSetup p KK) (θ : Z.K')
    (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0)
    (hgd : ‖aeval θ (derivative g)‖ = 1) (Γ : Subgroup (Z.compositum ≃+* Z.compositum))
    (hΓ : ∀ g ∈ Γ, (∀ y, ‖(g y : KK)‖ = ‖(y : KK)‖) ∧
      (∀ y : Z.compositum, (y : KK) ∈ Z.L → g y = y) ∧ (∀ (y : Z.compositum) i, (y : KK) = Z.s i → g y = y) ∧
      ∀ y : Z.compositum, (y : KK) ∈ Z.F.P.map Z.K'.subtype → ((g y : Z.compositum) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
        (y ≠ 0 → ‖((g y - y : Z.compositum) : KK)‖ < ‖(y : KK)‖)) :
    ∀ γ ∈ Γ, IsResiduallyTrivialIsometry (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd) γ := by
  intro γ hγ
  have h1 := hΓ γ hγ
  have h2 := hΓ γ⁻¹ (Γ.inv_mem hγ)
  exact isResiduallyTrivialIsometry_simpleRootSetup hPB Z θ g hm hg1 hg0 hgd γ h1.1 h1.2.2.1 h1.2.2.2 h2.2.2.2

theorem finiteOrbitsOnResidueClasses_of_flagResiduesAlgebraic {p : ℕ} [Fact p.Prime] (h3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (hFiniteOrbitsOfWoundStab : FiniteOrbitsOfWoundStabilizer.{u} p)
    (hWoundInvariance : IsWoundInvariance.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p) (hB : ExistsBestApproximation.{u}) (hH : FlagResiduesAlgebraicOverAdjoinResidues.{u}) :
    FiniteOrbitsOnResidueClasses.{u} p := by
  intro KK _ _ _ _ Z hW Γ hΓ y hy hy1 hyFE
  classical
  obtain ⟨θ, g, K1, hK1, hθ₀, hm, hg1, hg0, hgd, M', hM', hWi⟩ := exists_simple_root_adjoin_frame_of_isWound h3 Z hW
  have hsep : IsSeparable Z.Kc θ := isSeparable_of_simple_root g θ hg0 (fun h => by
    rw [h, norm_zero] at hgd; exact zero_ne_one hgd)
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).P, ‖x‖ = r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := Z.F.onto r hr
    exact ⟨(x : KK), Subfield.mem_map.2 ⟨x, hx, rfl⟩, hxr⟩
  have hsph : Desingularization.AbsorbingWords.SphericallyComplete (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).P := by
    refine sphericallyComplete_of_surjective_isometry (fun x : Z.F.P =>
      (⟨((x : Z.K') : KK), Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩ : (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).P))
      (Isometry.of_dist_eq fun a b => rfl) ?_ Z.sph
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hz
    exact ⟨⟨x, hx⟩, rfl⟩
  have hac : IsAlgClosed (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).P := by
    have := Z.ac
    let f : Z.F.P →+* (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd).P :=
      ((ResidueFieldFrameSetup.baseFieldEmbedding Z).comp Z.F.P.subtype).codRestrict _ (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
    have hs : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hz
      exact ⟨⟨x, hx⟩, rfl⟩
    exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, hs⟩)
  obtain ⟨u, hu⟩ := ResidueFieldFrameSetup.exists_isPBasis Z θ g hm hg1 hg0 hgd K1 hK1 hPB hsep
  obtain ⟨ybar, hV, hVmem⟩ := exists_algebraicIndependent_residues_frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi
  exact exists_finset_orbit_dist_lt_one hFiniteOrbitsOfWoundStab hB hH (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd) (ResidueFieldFrameSetup.frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi)
    (ResidueFieldFrameSetup.perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1) hac hsph honto u hu
    (ResidueFieldFrameSetup.reducedRelations Z θ g hm hg1 hg0 hgd K1 hK1 hM') (ResidueFieldFrameSetup.boundedTotalDegree_reducedRelations Z θ g hm hg1 hg0 hgd K1 hK1 hM')
    (ResidueFieldFrameSetup.isWound_reducedRelations Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi hWoundInvariance hPB hW hθ₀ hsep)
    (fun σ hσ A hAK1 hA1 hlow hdiag hAM =>
      ResidueFieldFrameSetup.stabilizesSpan_reducedRelations_residueMatrix Z θ g hm hg1 hg0 hgd K1 hK1 hM' hWi σ hσ A hAK1 hA1 hlow hdiag hAM)
    Z.τ (isAlgebraic_of_mem_imageSubfield_simpleRootSetup Z θ g hm hg1 hg0 hgd) Z.K' (baseClosureAdjoinRoot_simpleRootSetup_le Z θ g hm hg1 hg0 hgd K1 hK1) ybar hV hVmem
    Γ (isResiduallyTrivialIsometry_of_mem hPB Z θ g hm hg1 hg0 hgd Γ hΓ) (fun γ hγ => (hΓ γ hγ).2.1)
    (fun γ hγ => (hΓ γ hγ).2.2.2) ⟨y, hyFE⟩ hy1 (mem_span_of_mem_closure_union _ _ hy)

end Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues

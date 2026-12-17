import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueKernelLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism.existsSliceResidueIso (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (s : Fin e → Λ) (φ : Λ →+* Λ) :
    ExistsSliceResidueIso Λ p κ red s t φ := by
  intro hW D X f hf _ _ _ K' _ _ ρ hρs hρk
  haveI := hW.isNoetherianRing_of_frobeniusLiftBase; haveI := hW.isDomain
  obtain ⟨σ, hσs, hσk, hσC, hσT⟩ := exists_surjective_residueMap_point Λ p D X
  have hle : X.ξ ≤ (TorsorPointExtension.localizationAtForm X f hf.1) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.le_localizationAt _ _
  let π₀ : X.ξ →ₐ[Λ] imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ :=
    (ρ.comp (Subalgebra.inclusion hle)).codRestrict (imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ)
      (fun x => ⟨⟨(x : D.Hp.K), hle x.2⟩, x.2, rfl⟩)
  have hπs : Function.Surjective π₀ := by
    rintro ⟨_, ⟨a, ha, rfl⟩⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have hπv : ∀ x : X.ξ, ((π₀ x : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) : K') = ρ ⟨x, hle x.2⟩ :=
    fun _ => rfl
  have hnu : ∀ x : X.ξ, ρ ⟨x, hle x.2⟩ = 0 → σ x = 0 := by
    intro x hx
    rw [hσk]
    intro hu
    have := (hρk _).1 hx
    exact this ⟨hle hu.1, hu.2.1, hle hu.2.2⟩
  have hker : RingHom.ker π₀.toRingHom ≤ RingHom.ker σ.toRingHom := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    exact hnu x (congrArg Subtype.val hx :)
  let R : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ →+* D.XT.KT (D.j + 1) :=
    π₀.toRingHom.liftOfRightInverse (Function.surjInv hπs) (Function.rightInverse_surjInv hπs)
      ⟨σ.toRingHom, hker⟩
  have hR : ∀ x, R (π₀ x) = σ x := fun x =>
    π₀.toRingHom.liftOfRightInverse_comp_apply (Function.surjInv hπs)
      (Function.rightInverse_surjInv hπs) ⟨σ.toRingHom, hker⟩ x
  let ρX : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ →ₐ[Λ] D.XT.KT (D.j + 1) :=
    { R with
      commutes' := fun c => by
        have : algebraMap Λ (imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) c = π₀ (algebraMap Λ X.ξ c) :=
          (π₀.commutes c).symm
        show R _ = _
        rw [this, hR, σ.commutes] }
  have hρX : ∀ x, ρX (π₀ x) = σ x := hR
  have hunit : ∀ x : X.ξ, IsUnitIn X.ξ (x : D.Hp.K) ↔
      IsUnitIn (imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) ((π₀ x : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) : K') := by
    intro x
    constructor
    · intro hu
      let xi : X.ξ := ⟨_, hu.2.2⟩
      have h1 : ρ ⟨x, hle x.2⟩ * ρ ⟨xi, hle xi.2⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hu.2.1)
      refine ⟨(π₀ x).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
      rw [hπv, ← eq_inv_of_mul_eq_one_right h1]
      exact (π₀ xi).2
    · intro hu
      obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.1 hu.2.2
      let xa : X.ξ := ⟨a, ha⟩
      have hxa : ((π₀ xa : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) : K') =
          ((π₀ x : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) : K')⁻¹ := hae
      have h0 : ((π₀ (x * xa - 1) : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) : K') = 0 := by
        rw [map_sub, map_mul, map_one, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, hxa,
          mul_inv_cancel₀ hu.2.1, sub_self]
      have hs := hnu _ (by rw [← hπv]; exact h0)
      rw [map_sub, map_mul, map_one, sub_eq_zero] at hs
      have := left_ne_zero_of_mul_eq_one hs
      rw [Ne, hσk, not_not] at this
      exact this
  have hηξ : ∀ z : D.xm.η, algebraMap D.H.K D.Hp.K z ∈ X.ξ := fun z => by
    have : (z : D.H.K) ∈ comapBase (K := D.H.K) X.ξ := by rw [X.ξover]; exact z.2
    exact this
  refine ⟨ρX, fun w => ?_, fun y => ?_, fun z x hx h => ?_, fun x hx h => ?_⟩
  · obtain ⟨x, rfl⟩ := hσs w
    exact ⟨π₀ x, hρX x⟩
  · obtain ⟨x, rfl⟩ := hπs y
    rw [hρX, hσk, hunit]
  · have hxξ : (x : D.Hp.K) ∈ X.ξ := by rw [hx]; exact hηξ z
    have : (⟨ρ x, h⟩ : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) = π₀ ⟨x, hxξ⟩ := Subtype.ext rfl
    rw [this, hρX]; exact hσC z _ hx
  · have hxξ : (x : D.Hp.K) ∈ X.ξ := by rw [hx]; exact X.ξT.1
    have : (⟨ρ x, h⟩ : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) = π₀ ⟨x, hxξ⟩ := Subtype.ext rfl
    rw [this, hρX]; exact hσT _ hx

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism

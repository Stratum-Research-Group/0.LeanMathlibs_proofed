import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RestrictedIdealPrincipal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K'] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem one_mem_of_one_mem_restrictIdeal (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hRB : NormalizedClosureRestrictionProperties vk)
    (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K} {ρ : ξ →ₐ[vk.integer] K'} {φ : IdealSheaf vk A.K} (hξX : ξ ∈ A.variety) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStableIdeal φ) (R' : Subalgebra vk.integer K') (R : Subalgebra vk.integer A.K) (hBel : LiesOver A.variety ρ R' R)
    (hloc : CommutativeAlgebra.IsLocalSubalgebra R') (h1' : (1 : K') ∈ restrictIdeal A.variety ρ φ R') : (1 : A.K) ∈ φ R := by
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.variety ξ ρ A.F.var hξX hρ
  rw [hform φ R' R hloc hBel] at h1'
  obtain ⟨hRX, hRξ, hdom⟩ := hBel
  by_contra hn
  have hat := hI.at_pt (isOpenSubspace_self hV A.F.var) hφ.1.1 hRX
  obtain ⟨O, -, hRO, -⟩ := hV.pt A.F.var hRX
  have hRloc : CommutativeAlgebra.IsLocalSubalgebra R := (hB.spec_iff.1 hRO).1
  have hsubNonU : φ R ⊆ nonunitsIn R := by
    intro f hf
    refine ⟨hat.1 hf, fun hu => hn ?_⟩
    have := Submodule.smul_mem (Submodule.span R (φ R)) (⟨f⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hf)
    rw [← hat.2.1]
    simpa [span, Subalgebra.smul_def, inv_mul_cancel₀ hu.2.1] using this
  have himg : residueImageSet ρ (φ R) ⊆ nonunitsIn R' := by
    rintro z ⟨f, hf, rfl⟩
    apply hdom.2
    refine ⟨Subalgebra.mem_map.2 ⟨f, hat.1 hf, rfl⟩, fun hu => ?_⟩
    obtain ⟨hh, hhR, hhe⟩ := Subalgebra.mem_map.1 hu.2.2
    have hhR' : (hh : A.K) ∈ R := hhR
    have h1 : ρ (f * hh - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      change ρ f * ρ hh - 1 = 0
      rw [hhe, mul_inv_cancel₀ hu.2.1, sub_self]
    have hnu : ¬ IsUnitIn ξ ((f * hh - 1 : ξ) : A.K) := (hρ.2 _).1 h1
    have hmemR : ((f * hh - 1 : ξ) : A.K) ∈ R := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
      exact R.sub_mem (R.mul_mem (hat.1 hf) hhR') R.one_mem
    have hnR : ((f * hh - 1 : ξ) : A.K) ∈ nonunitsIn R :=
      ⟨hmemR, fun hu' => hnu ⟨(f * hh - 1).2, hu'.2.1, hRξ hu'.2.2⟩⟩
    have hfh : (f : A.K) * hh ∈ nonunitsIn R := by rw [mul_comm]; exact mul_mem_nonunitsIn hhR' (hsubNonU hf)
    have : (1 : A.K) ∈ nonunitsIn R := by
      rw [← hB.nonU_add hRloc]
      have e : (1 : A.K) = (f : A.K) * hh - ((f * hh - 1 : ξ) : A.K) := by simp
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span hfh) (Submodule.subset_span hnR)
    exact this.2 (isUnitIn_one R)
  have : (1 : K') ∈ nonunitsIn R' := by
    rw [← hB.nonU_add hloc]; exact Submodule.span_mono himg h1'
  exact this.2 (isUnitIn_one R')

theorem hasLogCoordinates_restrictIdeal (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hRB : NormalizedClosureRestrictionProperties vk) (hCB : CutConsequencesOfHorizontal vk)
    (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K} {ρ : ξ →ₐ[vk.integer] K'} {φ : IdealSheaf vk A.K} {r c : ℕ} (hξX : ξ ∈ A.variety)
    (hρ : IsResidueMap ξ ρ) (hφ : A.IsStableIdeal φ) (hφπ : ∀ R ∈ A.variety, (1 : A.K) ∈ φ R → (1 : A.K) ∈ A.F.π R)
    (hcut : ∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ φ R → ClosureCutOutByCoordinates A.F.π ξ R r c)
    (R' : Subalgebra vk.integer K') (hR' : R' ∈ restrictedSpace A.variety ρ) (h1' : (1 : K') ∈ restrictIdeal A.variety ρ φ R') :
    HasLogCoordinates (restrictIdeal A.variety ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : CommutativeAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  have h1R := one_mem_of_one_mem_restrictIdeal hB hI hV hRB A hξX hρ hφ R' R hBel hloc h1'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hRO, -⟩ := hV.pt A.F.var hRX
  have hess : IsEssentiallyFiniteType R := ⟨O, hOc.1, hOc.2.1, hRO⟩
  have hξR : ξ ∈ spec R := (hV.gen A.F.var hRX).2 ⟨hξX, hRξ⟩
  obtain ⟨-, -, hnorm, ⟨C, -⟩, -⟩ := hCB A.F.π ξ R ρ r c hess hξR hρ (hcut R hRX hRξ h1R) (hφπ R hRX h1R)
  obtain ⟨-, -, hpts, -⟩ := hRB A.variety ξ ρ A.F.var hξX hρ
  have he : R' = residueImage ρ R := ((hpts R hRX hRξ).2.2.2.1 hnorm R').1 ⟨hR', hBel⟩
  subst he
  exact ⟨logCoordOfRadicalEq C (radical_eq_of_one_mem h1' rfl)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame

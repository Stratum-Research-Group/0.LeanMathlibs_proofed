import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictIdealPrincipal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K'] [Desingularization.LogResolution.FFiniteCharPos k]

theorem one_mem_of_one_mem_restrictIdeal (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k)
    (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : IdealSheaf k A.K} (hξX : ξ ∈ A.space) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStable φ) (R' : Subalgebra k K') (R : Subalgebra k A.K) (hBel : LiesOverInClosure A.space ρ R' R)
    (hloc : BirationalSubalgebras.IsLocalSubalgebra R') (h1' : (1 : K') ∈ restrictIdeal A.space ρ φ R') : (1 : A.K) ∈ φ R := by
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  rw [hform φ R' R hloc hBel] at h1'
  obtain ⟨hRX, hRξ, hdom⟩ := hBel
  by_contra hn
  have hat := hI.at_pt (isOpenIn_self hV A.F.var) hφ.1.1 hRX
  obtain ⟨O, -, hRO, -⟩ := hV.pt A.F.var hRX
  have hRloc : BirationalSubalgebras.IsLocalSubalgebra R := (hB.spec_iff.1 hRO).1
  have hsubNonU : φ R ⊆ nonUnitsIn R := by
    intro f hf
    refine ⟨hat.1 hf, fun hu => hn ?_⟩
    have := Submodule.smul_mem (Submodule.span R (φ R)) (⟨f⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hf)
    rw [← hat.2.1]
    simpa [spanIn, Subalgebra.smul_def, inv_mul_cancel₀ hu.2.1] using this
  have himg : residueImageSet ρ (φ R) ⊆ nonUnitsIn R' := by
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
    have hnR : ((f * hh - 1 : ξ) : A.K) ∈ nonUnitsIn R :=
      ⟨hmemR, fun hu' => hnu ⟨(f * hh - 1).2, hu'.2.1, hRξ hu'.2.2⟩⟩
    have hfh : (f : A.K) * hh ∈ nonUnitsIn R := by rw [mul_comm]; exact mul_mem_nonUnitsIn hhR' (hsubNonU hf)
    have : (1 : A.K) ∈ nonUnitsIn R := by
      rw [← hB.nonU_add hRloc]
      have e : (1 : A.K) = (f : A.K) * hh - ((f * hh - 1 : ξ) : A.K) := by simp
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span hfh) (Submodule.subset_span hnR)
    exact this.2 (isUnitIn_one R)
  have : (1 : K') ∈ nonUnitsIn R' := by
    rw [← hB.nonU_add hloc]; exact Submodule.span_mono himg h1'
  exact this.2 (isUnitIn_one R')

theorem isLogRegular_restrictIdeal (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hRB : ClosureNormalizationProperties k) (hCB : TransverseCutProperties k)
    (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'} {φ : IdealSheaf k A.K} {r c : ℕ} (hξX : ξ ∈ A.space)
    (hρ : IsResidueMap ξ ρ) (hφ : A.IsStable φ)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c)
    (R' : Subalgebra k K') (hR' : R' ∈ restrictSpace A.space ρ) (h1' : (1 : K') ∈ restrictIdeal A.space ρ φ R') :
    IsLogRegular (restrictIdeal A.space ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  have h1R := one_mem_of_one_mem_restrictIdeal hB hI hV hRB A hξX hρ hφ R' R hBel hloc h1'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hRO, -⟩ := hV.pt A.F.var hRX
  have hess : IsEssentiallyFiniteType R := ⟨O, hOc.1, hOc.2.1, hRO⟩
  have hξR : ξ ∈ spec R := (hV.gen A.F.var hRX).2 ⟨hξX, hRξ⟩
  obtain ⟨-, -, hnorm, ⟨C, -⟩, -⟩ := hCB A.F.π ξ R ρ r c hess hξR hρ (hcut R hRX hRξ h1R)
  obtain ⟨-, -, hpts, -⟩ := hRB A.space ξ ρ A.F.var hξX hρ
  have he : R' = residueImage ρ R := ((hpts R hRX hRξ).2.2.2.1 hnorm R').1 ⟨hR', hBel⟩
  subst he
  exact ⟨logCoordOfRadEq C (radicalIn_eq_of_one_mem h1' rfl)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsRestrictedFrame

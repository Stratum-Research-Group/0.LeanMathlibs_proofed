import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ScaledUnitSubgroup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem baseUnits_mem_scaledUnitSubgroup (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) {π : IdealSheaf k K} {R : Subalgebra k K}
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) (i : Fin c.r) :
    c.e i ∈ scaledUnitSubgroup τ R := by
  apply mem_of_forall_prod_zpow_mem c.e c.Q c.gen
  intro a ha
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hMonomialsMemMono K π R hPt hπR c a ha
  exact mem_scaledUnitSubgroup_of_isUnitMultiple hA (hK.kmono τ hm hPt hk hπR hne hπ h1 h2 h3)

theorem baseUnits_mem_scaledUnitSubgroup_of_isLogTaylorTranslation (hA : PowerSeriesMapProperties k) {πR : Set K} {R : Subalgebra k K} (c : LogCoordinates R πR)
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTaylorTranslation c 1 τ₀) (i : Fin c.r) :
    c.e i ∈ scaledUnitSubgroup τ₀ R := by
  apply mem_scaledUnitSubgroup_of_isUnitMultiple hA
  refine ⟨1 + C 1 * X (Sum.inl i),
    hasCoeffsIn_add R (hasCoeffsIn_one R) (hasCoeffsIn_mul R (hasCoeffsIn_C R R.one_mem) (hasCoeffsIn_X R _)),
    by simp, hT.1 i⟩

theorem preserves_of_isLogTaylorTranslation (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hPt : IsPoint R)
    (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) :
    Preserves τ₀ R := by
  obtain ⟨τ₁, hm₁, hT₁, hk₁⟩ := (hTP K π R hPt c).1 1
  have he : τ₀ = τ₁ := (hTP K π R hPt c).2 τ₀ τ₁ hm₀ hm₁
    (fun i => (hT.1 i).trans (hT₁.1 i).symm)
    (fun i => (hT.2.1 i).trans (hT₁.2.1 i).symm)
    (fun i => (hT.2.2 i).trans (hT₁.2.2 i).symm)
  rw [he]
  exact hk₁ R.one_mem

theorem hasCoeffsIn_radicalIn_of_isLogTaylorTranslation (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K}
    {R : Subalgebra k K} (hPt : IsPoint R) (hπR : π R ⊆ R) (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) :
    ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ₀ f) := by
  have hk := preserves_of_isLogTaylorTranslation hTP hPt c τ₀ hm₀ hT
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  set x₀ : Kˣ := ∏ i, c.e i ^ a₀ i with hx₀
  have hm0R : (x₀ : K) ∈ R := (hMonomialsMemMono K π R hPt hπR c a₀ ha₀).1.1
  obtain ⟨U, ⟨hU1, -, -⟩, hU⟩ := prod_zpow_mem c.e (scaledUnitSubgroup τ₀ R) (baseUnits_mem_scaledUnitSubgroup_of_isLogTaylorTranslation hA c τ₀ hT) a₀
  have hc : ∀ f ∈ ({(x₀ : K)} : Set K), HasCoeffsIn (radicalIn R {(x₀ : K)}) (τ₀ f) := by
    intro f hf d
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [← hx₀] at hU
    rw [hU, coeff_C_mul]
    refine ⟨R.mul_mem hm0R (hU1 d), 1, ?_⟩
    rw [pow_one]
    show _ ∈ Submodule.span R _
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨_, hU1 d⟩, by rw [Algebra.smul_def, mul_comm]; rfl⟩
  have hkr := hK.krad τ₀ hk (Set.singleton_subset_iff.mpr hm0R) hc
  intro f hf
  have hfr : f ∈ radicalIn R (π R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr ⊢
  exact hkr f hfr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive

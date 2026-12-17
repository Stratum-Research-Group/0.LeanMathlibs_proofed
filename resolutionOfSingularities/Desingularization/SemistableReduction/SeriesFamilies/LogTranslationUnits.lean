import Desingularization.SemistableReduction.SeriesFamilies.NormalizedUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem unit_mem_unitsWithNormalizedImage_of_isDeformation (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : SeriesAlgHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsDeformation τ) (hk : PreservesCoeffs τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f)) (i : Fin c.r) :
    c.e i ∈ unitsWithNormalizedImage τ R := by
  apply mem_of_forall_prod_zpow_mem c.e c.Q c.gen
  intro a ha
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hMonoidMonomialsAreMonomial K π R hPt hπR c a ha
  exact mem_unitsWithNormalizedImage_of_mapsToUnitMultiple hA (hK.kmono τ hm hPt hk hπR hne hπ h1 h2 h3)

theorem unit_mem_unitsWithNormalizedImage_of_isLogTranslation (hA : CoeffSpanProperties k) {πR : Set K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R πR)
    (τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTranslation c 1 τ₀) (i : Fin c.r) : c.e i ∈ unitsWithNormalizedImage τ₀ R := by
  apply mem_unitsWithNormalizedImage_of_mapsToUnitMultiple hA
  refine ⟨1 + C 1 * X (Sum.inl i), hasCoeffsIn_add R (hasCoeffsIn_one R) (hasCoeffsIn_mul R (hasCoeffsIn_C R R.one_mem) (hasCoeffsIn_X R _)),
    by simp, hT.1 i⟩

theorem preservesCoeffs_of_isLogTranslation (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hPt : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsDeformation τ₀) (hT : IsLogTranslation c 1 τ₀) : PreservesCoeffs τ₀ R := by
  obtain ⟨τ₁, hm₁, hT₁, hk₁⟩ := (hTP K π R hPt c).1 1
  have he : τ₀ = τ₁ := (hTP K π R hPt c).2 τ₀ τ₁ hm₀ hm₁ (fun i => (hT.1 i).trans (hT₁.1 i).symm)
    (fun i => (hT.2.1 i).trans (hT₁.2.1 i).symm) (fun i => (hT.2.2 i).trans (hT₁.2.2 i).symm)
  rw [he]
  exact hk₁ R.one_mem

theorem hasCoeffsIn_radical_of_isLogTranslation (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} (hPt : IsPoint R) (hπR : π R ⊆ R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsDeformation τ₀) (hT : IsLogTranslation c 1 τ₀) :
    ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ₀ f) := by
  have hk := preservesCoeffs_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  set x₀ : Kˣ := ∏ i, c.e i ^ a₀ i with hx₀
  have hm0R : (x₀ : K) ∈ R := (hMonoidMonomialsAreMonomial K π R hPt hπR c a₀ ha₀).1.1
  obtain ⟨U, ⟨hU1, -, -⟩, hU⟩ := prod_zpow_mem c.e (unitsWithNormalizedImage τ₀ R) (unit_mem_unitsWithNormalizedImage_of_isLogTranslation hA c τ₀ hT) a₀
  have hc : ∀ f ∈ ({(x₀ : K)} : Set K), HasCoeffsIn (Desingularization.LogRegularModels.radical R {(x₀ : K)}) (τ₀ f) := by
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
  have hfr : f ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr ⊢
  exact hkr f hfr

end Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution

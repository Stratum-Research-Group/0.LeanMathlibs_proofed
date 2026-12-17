import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.UnitsUnderDominance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K) :
    MvPowerSeries (Fin N) K' :=
  fun d => if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) G)

theorem coeff_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K)
    (d : Fin N →₀ ℕ) : coeff d (rescaledQuotientSeries i T e G) =
      if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) G) := rfl

theorem rescaleRenameMap_eq_C_mul_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K)
    (hG : constantCoeff G = 0) : BallTranslations.rescaleRenameMap i T e G = C T * rescaledQuotientSeries i T e G := by
  classical
  ext d
  rw [BallTranslations.coeff_rescaleRenameMap, coeff_C_mul, coeff_rescaledQuotientSeries]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hG]
  · rw [if_neg hd]
    have h1 : Finsupp.degree d ≠ 0 := by
      rwa [Ne, Finsupp.degree_eq_zero_iff]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]

theorem hasCoeffsIn_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) {G : MvPowerSeries σ K}
    {y : Subalgebra k K} {z : Subalgebra k K'} (hG : HasCoeffsIn (y : Set K) G) (hT : T ∈ z) (hyz : y.map i ≤ z) :
    HasCoeffsIn (z : Set K') (rescaledQuotientSeries i T e G) := by
  intro d
  rw [coeff_rescaledQuotientSeries]
  split_ifs
  · exact z.zero_mem
  · exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.2 ⟨_, hG _, rfl⟩))

theorem constantCoeff_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K) :
    constantCoeff (rescaledQuotientSeries i T e G) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaledQuotientSeries, if_pos rfl]
end

theorem exists_mem_ne_zero_of_logCoordinates (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (hPt : BirationalSubalgebras.IsPoint R) (hπR : π R ⊆ R) (c : LogCoordinates R (π R)) : ∃ f ∈ π R, f ≠ 0 := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  have hm : ((∏ i, c.e i ^ a₀ i : Kˣ) : K) ∈ R := (hMonomialsMemMono K π R hPt hπR c a₀ ha₀).1.1
  have hx : ((∏ i, c.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R (π R) := by
    rw [hrad]
    exact ⟨hm, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hx
  by_contra hne
  push_neg at hne
  have hsub : spanIn R (π R) ⊆ {0} := by
    intro x hx
    have : Submodule.span R (π R) ≤ ⊥ := Submodule.span_le.2 (fun f hf => by simp [hne f hf])
    have := this hx
    simpa using this
  have h0 := hsub hn
  simp only [Set.mem_singleton_iff] at h0
  exact (pow_ne_zero n (Units.ne_zero _)) h0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant

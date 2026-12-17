import Desingularization.SemistableReduction.LocalDominatingModels.UnitsUnderComap
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.BallPresentationCoeffsIndependent
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def rescaleDivByVar (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K) :
    MvPowerSeries (Fin N) K' :=
  fun d => if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) G)

theorem coeff_rescaleDivByVar (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K)
    (d : Fin N →₀ ℕ) : coeff d (rescaleDivByVar i T e G) =
      if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) G) := rfl

theorem rescaleRenameMap_eq_C_mul_rescaleDivByVar (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K)
    (hG : constantCoeff G = 0) : BallPresentations.rescaleRenameMap i T e G = C T * rescaleDivByVar i T e G := by
  classical
  ext d
  rw [BallPresentations.coeff_rescaleRenameMap, coeff_C_mul, coeff_rescaleDivByVar]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hG]
  · rw [if_neg hd]
    have h1 : Finsupp.degree d ≠ 0 := by
      rwa [Ne, Finsupp.degree_eq_zero_iff]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]

theorem hasCoeffsIn_rescaleDivByVar (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) {G : MvPowerSeries σ K}
    {y : Subalgebra k K} {z : Subalgebra k K'} (hG : HasCoeffsIn (y : Set K) G) (hT : T ∈ z) (hyz : y.map i ≤ z) :
    HasCoeffsIn (z : Set K') (rescaleDivByVar i T e G) := by
  intro d
  rw [coeff_rescaleDivByVar]
  split_ifs
  · exact z.zero_mem
  · exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.2 ⟨_, hG _, rfl⟩))

theorem constantCoeff_rescaleDivByVar (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K) :
    constantCoeff (rescaleDivByVar i T e G) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaleDivByVar, if_pos rfl]
end

theorem exists_mem_ne_zero_of_logCoordinates (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hPt : BirationalAlgebra.IsPoint R) (hπR : π R ⊆ R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) : ∃ f ∈ π R, f ≠ 0 := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  have hm : ((∏ i, c.e i ^ a₀ i : Kˣ) : K) ∈ R := (hMonoidMonomialsAreMonomial K π R hPt hπR c a₀ ha₀).1.1
  have hx : ((∏ i, c.e i ^ a₀ i : Kˣ) : K) ∈ Desingularization.LogRegularModels.radical R (π R) := by
    rw [hrad]
    exact ⟨hm, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hx
  by_contra hne
  push_neg at hne
  have hsub : Desingularization.LogRegularModels.spanIn R (π R) ⊆ {0} := by
    intro x hx
    have : Submodule.span R (π R) ≤ ⊥ := Submodule.span_le.2 (fun f hf => by simp [hne f hf])
    have := this hx
    simpa using this
  have h0 := hsub hn
  simp only [Set.mem_singleton_iff] at h0
  exact (pow_ne_zero n (Units.ne_zero _)) h0

end Desingularization.SemistableReduction.Cubes.BallPresentationCoeffsIndependent

import Desingularization.SemistableReduction.PolydiscInvariance.BlockSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def monomialFst (σ' σ : Type) : ((σ' ⊕ σ) →₀ ℕ) →+ (σ' →₀ ℕ) :=
  (AddMonoidHom.fst _ _).comp (Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom)

theorem monomialFst_apply (d : (σ' ⊕ σ) →₀ ℕ) : monomialFst σ' σ d = (splitMonomial d).1 := rfl

theorem coeff_mapCoeffsSwapRingHom_sumFinsuppEquiv_symm (φ : K →+* MvPowerSeries σ K) (A : MvPowerSeries σ' K) (a : σ' →₀ ℕ) (e : σ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, e)) (mapCoeffsSwapRingHom φ A) = coeff e (φ (coeff a A)) := by
  rw [coeff_mapCoeffsSwapRingHom, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

theorem hasCoeffsIn_nonUnits_subst_sumElimX_sub (hB : SubalgebraSpectrumProperties k) [Finite σ] [Finite σ'] {z : Subalgebra k K} (hz : IsLocalSubalgebra z)
    {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgN : ∀ i, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (g i - X (Sum.inr i))) {D : MvPowerSeries (σ' ⊕ σ) K} (hD : HasCoeffsIn (z : Set K) D) :
    HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (subst (sumElimX g) D - D) := by
  have hgz : ∀ i, HasCoeffsIn (z : Set K) (g i) := fun i => by
    have := mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn z _).add_mem (mem_seriesWithCoeffsIn.mpr (hasCoeffsIn_of_hasCoeffsIn_nonUnits (hgN i)))
      (mem_seriesWithCoeffsIn.mpr (hasCoeffsIn_X z (Sum.inr i : σ' ⊕ σ))))
    rwa [sub_add_cancel] at this
  have h := hasCoeffsIn_nonUnits_subst_sub_subst hB hz (c := sumElimX g) (c' := X) hD
    (fun s => by cases s with
      | inl a => exact hasCoeffsIn_X z _
      | inr i => exact hgz i)
    (fun s => by cases s with
      | inl a => simp [sumElimX]
      | inr i => exact hg0 i)
    (fun s => hasCoeffsIn_X z s) (fun s => constantCoeff_X s)
    (fun s => by cases s with
      | inl a => intro d; show coeff d (X (Sum.inl a) - X (Sum.inl a)) ∈ _; rw [sub_self, map_zero]; exact zero_mem_nonUnits z
      | inr i => exact hgN i)
  rwa [subst_self, id] at h

theorem mem_nonUnits_of_sub_mem (hB : SubalgebraSpectrumProperties k) {z : Subalgebra k K} (hz : IsLocalSubalgebra z) {x y : K} (h1 : x - y ∈ Desingularization.LogRegularModels.nonUnits z) (h2 : y ∈ Desingularization.LogRegularModels.nonUnits z) :
    x ∈ Desingularization.LogRegularModels.nonUnits z := by
  have := add_mem_nonUnits hB hz h1 h2; rwa [sub_add_cancel] at this

theorem coeff_apply_coeff_apply_mem_nonUnits (hB : SubalgebraSpectrumProperties k) [Finite σ] [Finite σ'] {z : Subalgebra k K} (hz : IsLocalSubalgebra z) {φ : SeriesAlgHom k K σ}
    {α : SeriesAlgHom k K σ'} (hφz : PreservesCoeffs φ (z : Set K)) (hαz : PreservesCoeffs α (z : Set K))
    {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgN : ∀ i, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (g i - X (Sum.inr i)))
    (hid : ∀ f, mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) =
      subst (sumElimX g) (mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)))
    (hnv : ∀ a : σ' →₀ ℕ, a ≠ 0 → ∀ f ∈ z, coeff a (α f) ∈ Desingularization.LogRegularModels.nonUnits z)
    {f : K} (hf : f ∈ z) (a : σ' →₀ ℕ) (ha : a ≠ 0) (e : σ →₀ ℕ) : coeff e (φ (coeff a (α f))) ∈ Desingularization.LogRegularModels.nonUnits z := by
  have hD : HasCoeffsIn (z : Set K) (mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)) := fun d => by
    rw [coeff_mapCoeffsRingHom]; exact hαz _ (hφz f hf _) _
  have h1 := hasCoeffsIn_nonUnits_subst_sumElimX_sub hB hz hg0 hgN hD (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, e))
  rw [← hid, map_sub, coeff_mapCoeffsSwapRingHom_sumFinsuppEquiv_symm] at h1
  apply mem_nonUnits_of_sub_mem hB hz h1
  rw [coeff_mapCoeffsRingHom, splitMonomial_sumFinsuppEquivProdFinsupp_symm]; exact hnv a ha _ (hφz f hf e)

theorem coeff_apply_coeff_mem_nonUnits_of_eq_C_mul (hA : CoeffSpanProperties k) (hB : SubalgebraSpectrumProperties k) [Finite σ] [Finite σ'] {z : Subalgebra k K} (hz : IsLocalSubalgebra z) {φ : SeriesAlgHom k K σ}
    {α : SeriesAlgHom k K σ'} (hαz : PreservesCoeffs α (z : Set K))
    {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgN : ∀ i, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (g i - X (Sum.inr i)))
    (hid : ∀ f, mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) =
      subst (sumElimX g) (mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)))
    (hnv : ∀ a : σ' →₀ ℕ, a ≠ 0 → ∀ f ∈ z, coeff a (α f) ∈ Desingularization.LogRegularModels.nonUnits z)
    {m : K} (hm0 : m ≠ 0) {V : MvPowerSeries σ' K} {W : MvPowerSeries σ K} (hV : HasCoeffsIn (z : Set K) V)
    (hαm : α m = C m * V) (hW : HasCoeffsIn (z : Set K) W) (hW0 : constantCoeff W = 1) (hφm : φ m = C m * W)
    (hVn : ∀ a, a ≠ 0 → coeff a V ∈ Desingularization.LogRegularModels.nonUnits z) (a : σ' →₀ ℕ) (ha : a ≠ 0) (e : σ →₀ ℕ) :
    coeff e (φ (coeff a V)) ∈ Desingularization.LogRegularModels.nonUnits z := by
  classical
  have hc := hasSubst_sumElimX hg0
  have hφc : ∀ y, (φ : K →+* MvPowerSeries σ K) y = φ y := fun _ => rfl
  have hαc : ∀ y, (α : K →+* MvPowerSeries σ' K) y = α y := fun _ => rfl
  have hms1 : HasCoeffsIn (z : Set K) (mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) := fun d => by
    rw [coeff_mapCoeffsRingHom]; exact hαz _ (hW _) _
  have hDz : HasCoeffsIn (z : Set K) (rename (inlEmbedding σ' σ) V * mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) :=
    mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn z _).mul_mem (mem_seriesWithCoeffsIn.mpr (hasCoeffsIn_rename_inlEmbedding hV)) (mem_seriesWithCoeffsIn.mpr hms1))
  have hDg := coeff_mul_mem_nonUnits_of_map_ne_zero hB hz (monomialFst σ' σ) (hasCoeffsIn_rename_inlEmbedding hV) hms1
    (fun d hd => by
      rw [coeff_rename_inlEmbedding]; split_ifs
      · exact hVn _ hd
      · exact zero_mem_nonUnits z)
    (fun d hd => by rw [coeff_mapCoeffsRingHom]; exact hnv _ hd _ (hW _))
  have hms : mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ m) =
      C m * (rename (inlEmbedding σ' σ) V * mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) := by
    rw [hφm, map_mul, mapCoeffsRingHom_C, hαc, hαm, map_mul, rename_C]; ring
  have hqq : mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) (α m) =
      C m * (rename (inrEmbedding σ' σ) W * mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) V) := by
    rw [hαm, map_mul, mapCoeffsSwapRingHom_C, hφc, hφm, map_mul, rename_C]; ring
  have hid_m := hid m
  rw [hqq, hms, subst_mul hc, subst_C] at hid_m
  have h1 := C_mul_left_cancel hm0 hid_m
  have hWi : rename (inrEmbedding σ' σ) W⁻¹ * rename (inrEmbedding σ' σ) W = 1 := by
    rw [← map_mul, MvPowerSeries.inv_mul_cancel W (by rw [hW0]; exact one_ne_zero), map_one]
  have h2 : mapCoeffsSwapRingHom (σ := σ') (φ : K →+* MvPowerSeries σ K) V =
      rename (inrEmbedding σ' σ) W⁻¹ * subst (sumElimX g) (rename (inlEmbedding σ' σ) V * mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) := by
    rw [← h1, ← mul_assoc, hWi, one_mul]
  have hWiz : HasCoeffsIn (z : Set K) W⁻¹ := (hA.coefIn_inv hW (by rw [hW0]; exact isUnitIn_one z)).1
  have hN := hasCoeffsIn_nonUnits_subst_sumElimX_sub hB hz hg0 hgN hDz
  have hSz : HasCoeffsIn (z : Set K) (subst (sumElimX g) (rename (inlEmbedding σ' σ) V * mapCoeffsRingHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W)) :=
    fun d => by
      have := z.add_mem (hN d).1 (hDz d)
      rwa [map_sub, sub_add_cancel] at this
  have hRz : HasCoeffsIn (z : Set K) (rename (inrEmbedding σ' σ) W⁻¹) := fun d => by
    rw [coeff_rename_inrEmbedding]; split_ifs
    · exact hWiz _
    · exact z.zero_mem
  have hfin := coeff_mul_mem_nonUnits_of_map_ne_zero hB hz (monomialFst σ' σ) hRz hSz
    (fun d hd => by
      rw [coeff_rename_inrEmbedding, if_neg (show ¬ (splitMonomial d).1 = 0 from hd)]; exact zero_mem_nonUnits z)
    (fun d hd => by
      have := add_mem_nonUnits hB hz (hN d) (hDg d hd)
      rwa [map_sub, sub_add_cancel] at this)
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, e)) (by rw [monomialFst_apply, splitMonomial_sumFinsuppEquivProdFinsupp_symm]; exact ha)
  rw [← h2, coeff_mapCoeffsSwapRingHom_sumFinsuppEquiv_symm] at hfin
  exact hfin

end Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization

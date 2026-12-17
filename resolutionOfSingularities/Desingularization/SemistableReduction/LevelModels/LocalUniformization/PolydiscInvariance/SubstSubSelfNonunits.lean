import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SubstitutionFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def monomialFst (σ' σ : Type) : ((σ' ⊕ σ) →₀ ℕ) →+ (σ' →₀ ℕ) :=
  (AddMonoidHom.fst _ _).comp (Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom)

theorem monomialFst_apply (d : (σ' ⊕ σ) →₀ ℕ) : monomialFst σ' σ d = (splitMonomial d).1 := rfl

theorem coeff_coeffwiseMapSwap_sumFinsuppEquivProdFinsupp_symm (φ : K →+* MvPowerSeries σ K) (A : MvPowerSeries σ' K) (a : σ' →₀ ℕ) (e : σ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, e)) (coeffwiseMapSwap φ A) = coeff e (φ (coeff a A)) := by
  rw [coeff_coeffwiseMapSwap, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

theorem hasCoeffsIn_nonunitsIn_subst_sub_self (hB : SpecLocalizationProperties vk) [Finite σ] [Finite σ'] {z : Subalgebra vk.integer K} (hz : IsLocalSubalgebra z)
    {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgN : ∀ i, HasCoeffsIn (nonunitsIn z) (g i - X (Sum.inr i))) {D : MvPowerSeries (σ' ⊕ σ) K} (hD : HasCoeffsIn (z : Set K) D) :
    HasCoeffsIn (nonunitsIn z) (subst (substitutionFamily g) D - D) := by
  have hgz : ∀ i, HasCoeffsIn (z : Set K) (g i) := fun i => by
    have := mem_powerSeriesWithCoeffsIn.mp ((powerSeriesWithCoeffsIn z _).add_mem (mem_powerSeriesWithCoeffsIn.mpr (hasCoeffsIn_of_hasCoeffsIn_nonunitsIn (hgN i)))
      (mem_powerSeriesWithCoeffsIn.mpr (hasCoeffsIn_X z (Sum.inr i : σ' ⊕ σ))))
    rwa [sub_add_cancel] at this
  have h := subst_sub_subst_hasCoeffsIn_nonunitsIn hB hz (c := substitutionFamily g) (c' := X) hD
    (fun s => by cases s with
      | inl a => exact hasCoeffsIn_X z _
      | inr i => exact hgz i)
    (fun s => by cases s with
      | inl a => simp [substitutionFamily]
      | inr i => exact hg0 i)
    (fun s => hasCoeffsIn_X z s) (fun s => constantCoeff_X s)
    (fun s => by cases s with
      | inl a => intro d; show coeff d (X (Sum.inl a) - X (Sum.inl a)) ∈ _; rw [sub_self, map_zero]; exact zero_mem_nonunitsIn z
      | inr i => exact hgN i)
  rwa [subst_self, id] at h

theorem mem_nonunitsIn_of_sub_mem (hB : SpecLocalizationProperties vk) {z : Subalgebra vk.integer K} (hz : IsLocalSubalgebra z) {x y : K} (h1 : x - y ∈ nonunitsIn z) (h2 : y ∈ nonunitsIn z) :
    x ∈ nonunitsIn z := by
  have := add_mem_nonunitsIn hB hz h1 h2
  rwa [sub_add_cancel] at this

theorem coeff_apply_coeff_mem_nonunitsIn_of_mem (hB : SpecLocalizationProperties vk) [Finite σ] [Finite σ'] {z : Subalgebra vk.integer K} (hz : IsLocalSubalgebra z) {φ : PowerSeriesHom vk K σ}
    {α : PowerSeriesHom vk K σ'} (hφz : MapsCoeffsInto φ (z : Set K)) (hαz : MapsCoeffsInto α (z : Set K))
    {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgN : ∀ i, HasCoeffsIn (nonunitsIn z) (g i - X (Sum.inr i)))
    (hid : ∀ f, coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) =
      subst (substitutionFamily g) (coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)))
    (hnv : ∀ a : σ' →₀ ℕ, a ≠ 0 → ∀ f ∈ z, coeff a (α f) ∈ nonunitsIn z)
    {f : K} (hf : f ∈ z) (a : σ' →₀ ℕ) (ha : a ≠ 0) (e : σ →₀ ℕ) : coeff e (φ (coeff a (α f))) ∈ nonunitsIn z := by
  have hD : HasCoeffsIn (z : Set K) (coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)) := fun d => by
    rw [coeff_coeffwiseMapHom]; exact hαz _ (hφz f hf _) _
  have h1 := hasCoeffsIn_nonunitsIn_subst_sub_self hB hz hg0 hgN hD (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, e))
  rw [← hid, map_sub, coeff_coeffwiseMapSwap_sumFinsuppEquivProdFinsupp_symm] at h1
  apply mem_nonunitsIn_of_sub_mem hB hz h1
  rw [coeff_coeffwiseMapHom, splitMonomial_sumFinsuppEquivProdFinsupp_symm]; exact hnv a ha _ (hφz f hf e)

theorem coeff_apply_coeff_mem_nonunitsIn_of_eq_C_mul (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) [Finite σ] [Finite σ'] {z : Subalgebra vk.integer K} (hz : IsLocalSubalgebra z) {φ : PowerSeriesHom vk K σ}
    {α : PowerSeriesHom vk K σ'} (hαz : MapsCoeffsInto α (z : Set K))
    {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgN : ∀ i, HasCoeffsIn (nonunitsIn z) (g i - X (Sum.inr i)))
    (hid : ∀ f, coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) =
      subst (substitutionFamily g) (coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)))
    (hnv : ∀ a : σ' →₀ ℕ, a ≠ 0 → ∀ f ∈ z, coeff a (α f) ∈ nonunitsIn z)
    {m : K} (hm0 : m ≠ 0) {V : MvPowerSeries σ' K} {W : MvPowerSeries σ K} (hV : HasCoeffsIn (z : Set K) V)
    (hαm : α m = C m * V) (hW : HasCoeffsIn (z : Set K) W) (hW0 : constantCoeff W = 1) (hφm : φ m = C m * W)
    (hVn : ∀ a, a ≠ 0 → coeff a V ∈ nonunitsIn z) (a : σ' →₀ ℕ) (ha : a ≠ 0) (e : σ →₀ ℕ) :
    coeff e (φ (coeff a V)) ∈ nonunitsIn z := by
  classical
  have hc := hasSubst_substitutionFamily hg0
  have hφc : ∀ y, (φ : K →+* MvPowerSeries σ K) y = φ y := fun _ => rfl
  have hαc : ∀ y, (α : K →+* MvPowerSeries σ' K) y = α y := fun _ => rfl
  have hms1 : HasCoeffsIn (z : Set K) (coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) := fun d => by
    rw [coeff_coeffwiseMapHom]; exact hαz _ (hW _) _
  have hDz : HasCoeffsIn (z : Set K) (rename (inlEmbedding σ' σ) V * coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) :=
    mem_powerSeriesWithCoeffsIn.mp ((powerSeriesWithCoeffsIn z _).mul_mem (mem_powerSeriesWithCoeffsIn.mpr (hasCoeffsIn_rename_inlEmbedding hV)) (mem_powerSeriesWithCoeffsIn.mpr hms1))
  have hDg := coeff_mul_mem_nonunitsIn_of_ne_zero hB hz (monomialFst σ' σ) (hasCoeffsIn_rename_inlEmbedding hV) hms1
    (fun d hd => by
      rw [coeff_rename_inlEmbedding]; split_ifs
      · exact hVn _ hd
      · exact zero_mem_nonunitsIn z)
    (fun d hd => by rw [coeff_coeffwiseMapHom]; exact hnv _ hd _ (hW _))
  have hms : coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ m) =
      C m * (rename (inlEmbedding σ' σ) V * coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) := by
    rw [hφm, map_mul, coeffwiseMapHom_C, hαc, hαm, map_mul, rename_C]; ring
  have hqq : coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α m) =
      C m * (rename (inrEmbedding σ' σ) W * coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) V) := by
    rw [hαm, map_mul, coeffwiseMapSwap_C, hφc, hφm, map_mul, rename_C]; ring
  have hid_m := hid m
  rw [hqq, hms, subst_mul hc, subst_C] at hid_m
  have h1 := eq_of_C_mul_eq_C_mul hm0 hid_m
  have hWi : rename (inrEmbedding σ' σ) W⁻¹ * rename (inrEmbedding σ' σ) W = 1 := by
    rw [← map_mul, MvPowerSeries.inv_mul_cancel W (by rw [hW0]; exact one_ne_zero), map_one]
  have h2 : coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) V =
      rename (inrEmbedding σ' σ) W⁻¹ * subst (substitutionFamily g) (rename (inlEmbedding σ' σ) V * coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W) := by
    rw [← h1, ← mul_assoc, hWi, one_mul]
  have hWiz : HasCoeffsIn (z : Set K) W⁻¹ := (hA.coefIn_inv hW (by rw [hW0]; exact isUnitIn_one z)).1
  have hN := hasCoeffsIn_nonunitsIn_subst_sub_self hB hz hg0 hgN hDz
  have hSz : HasCoeffsIn (z : Set K) (subst (substitutionFamily g) (rename (inlEmbedding σ' σ) V * coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) W)) :=
    fun d => by
      have := z.add_mem (hN d).1 (hDz d)
      rwa [map_sub, sub_add_cancel] at this
  have hRz : HasCoeffsIn (z : Set K) (rename (inrEmbedding σ' σ) W⁻¹) := fun d => by
    rw [coeff_rename_inrEmbedding]; split_ifs
    · exact hWiz _
    · exact z.zero_mem
  have hfin := coeff_mul_mem_nonunitsIn_of_ne_zero hB hz (monomialFst σ' σ) hRz hSz
    (fun d hd => by
      rw [coeff_rename_inrEmbedding, if_neg (show ¬ (splitMonomial d).1 = 0 from hd)]; exact zero_mem_nonunitsIn z)
    (fun d hd => by
      have := add_mem_nonunitsIn hB hz (hN d) (hDg d hd)
      rwa [map_sub, sub_add_cancel] at this)
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, e)) (by rw [monomialFst_apply, splitMonomial_sumFinsuppEquivProdFinsupp_symm]; exact ha)
  rw [← h2, coeff_coeffwiseMapSwap_sumFinsuppEquivProdFinsupp_symm] at hfin
  exact hfin

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends

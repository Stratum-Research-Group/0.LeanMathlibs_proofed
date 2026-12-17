import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ₁ σ₂ : Type}

theorem coeff_composeExpansions (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) := rfl

theorem coeff_mapDomain_rename_embedding {σ τ : Type} (e : σ ↪ τ) (F : MvPowerSeries σ K) (z : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e z) (rename e F) = coeff z F := by
  rw [← Finsupp.embDomain_eq_mapDomain]
  exact coeff_embDomain_rename e F z

theorem eq_mapDomain_inr_of_fst_eq_zero (d : σ₁ ⊕ σ₂ →₀ ℕ) (h : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0) :
    d = Finsupp.mapDomain Sum.inr (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext x
  rcases x with a | b
  · have := congrArg (fun g => g a) h
    simp only [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [this, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨b, hb⟩
    cases hb
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.snd_sumFinsuppEquivProdFinsupp]

theorem eq_mapDomain_inl_of_snd_eq_zero (d : σ₁ ⊕ σ₂ →₀ ℕ) (h : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    d = Finsupp.mapDomain Sum.inl (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
  ext x
  rcases x with a | b
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.fst_sumFinsuppEquivProdFinsupp]
  · have := congrArg (fun g => g b) h
    simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [this, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨a, ha⟩
    cases ha

theorem sumFinsuppEquivProdFinsupp_mapDomain_inr_fst (z : σ₂ →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain Sum.inr z :
    σ₁ ⊕ σ₂ →₀ ℕ)).1 = 0 := by
  ext a
  rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.mapDomain_of_notMem_range]
  · rfl
  · rintro ⟨b, hb⟩
    cases hb

theorem sumFinsuppEquivProdFinsupp_mapDomain_inl_snd (z : σ₁ →₀ ℕ) : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain Sum.inl z :
    σ₁ ⊕ σ₂ →₀ ℕ)).2 = 0 := by
  ext b
  rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.mapDomain_of_notMem_range]
  · rfl
  · rintro ⟨a, ha⟩
    cases ha

theorem composeExpansions_eq_rename_inr [Finite σ₂] (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (h : ∀ e, τ₁ (coeff e (τ₂ f)) = C (coeff e (τ₂ f))) :
    composeExpansions τ₁ τ₂ f = rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂) (τ₂ f) := by
  classical
  ext d
  rw [coeff_composeExpansions, h, coeff_C]
  split_ifs with h1
  · conv_rhs => rw [eq_mapDomain_inr_of_fst_eq_zero d h1]
    exact (coeff_mapDomain_rename_embedding Function.Embedding.inr _ _).symm
  · rw [coeff_rename_eq_zero]
    rintro ⟨z, rfl⟩
    exact h1 (sumFinsuppEquivProdFinsupp_mapDomain_inr_fst z)

theorem composeExpansions_eq_rename_inl_of_eq_C (τ₁ : PowerSeriesHom vk K σ₁) (τ₂ : K → MvPowerSeries σ₂ K) (f c : K) (h : τ₂ f = C c) :
    composeExpansions τ₁ τ₂ f = rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ c) := by
  classical
  ext d
  rw [coeff_composeExpansions, h, coeff_C]
  split_ifs with h2
  · conv_rhs => rw [eq_mapDomain_inl_of_snd_eq_zero d h2]
    exact (coeff_mapDomain_rename_embedding Function.Embedding.inl _ _).symm
  · rw [map_zero, map_zero, coeff_rename_eq_zero]
    rintro ⟨z, rfl⟩
    exact h2 (sumFinsuppEquivProdFinsupp_mapDomain_inl_snd z)

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ τ : Type}

theorem coeff_rename_equiv (e : σ ≃ τ) (F : MvPowerSeries σ K) (d : τ →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.mapDomain e.symm d) F := by
  have h : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [h]
  exact coeff_mapDomain_rename_embedding e.toEmbedding F _

theorem coeff_mapDomain_rename_equiv (e : σ ≃ τ) (F : MvPowerSeries σ K) (z : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e z) (rename e F) = coeff z F := coeff_mapDomain_rename_embedding e.toEmbedding F z

theorem rename_symm_rename (e : σ ≃ τ) (F : MvPowerSeries σ K) : rename e.symm (rename e F) = F := by
  ext d
  rw [coeff_rename_equiv, Equiv.symm_symm, coeff_mapDomain_rename_equiv]

theorem prod_pow_mapDomain (f : σ → τ) (z : σ →₀ ℕ) (v : K) :
    (Finsupp.mapDomain f z).prod (fun _ n => v ^ n) = z.prod (fun _ n => v ^ n) :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero v) (fun _ _ _ => pow_add v _ _)

theorem radiusPow_mapDomain (f : σ → τ) (z : σ →₀ ℕ) (ρ : τ → ℝ) : radiusPow ρ (Finsupp.mapDomain f z) = radiusPow (ρ ∘ f) z :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem rescale_rename_equiv (e : σ ≃ τ) (v : K) (F : MvPowerSeries σ K) :
    rescale (fun _ => v) (rename e F) = rename e (rescale (fun _ => v) F) := by
  ext d
  rw [coeff_rescale, coeff_rename_equiv, coeff_rename_equiv, coeff_rescale, prod_pow_mapDomain]

theorem hasCoeffsIn_rename_equiv_iff (e : σ ≃ τ) (S : Set K) (F : MvPowerSeries σ K) :
    HasCoeffsIn S (rename e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.mapDomain e d)
    rwa [coeff_mapDomain_rename_equiv] at this
  · intro h d
    rw [coeff_rename_equiv]
    exact h _

theorem isBoundedOnPolydisc_rename_equiv (e : σ ≃ τ) {w : SeminormPoint vk K} {ρ : τ → ℝ} {F : MvPowerSeries σ K} {t : ℝ}
    (h : IsBoundedOnPolydisc w (ρ ∘ e) F t) : IsBoundedOnPolydisc w ρ (rename e F) t := by
  refine ⟨(hasCoeffsIn_rename_equiv_iff e _ F).2 h.1, fun d => ?_⟩
  rw [coeff_rename_equiv]
  have h1 := h.2 (Finsupp.mapDomain e.symm d)
  have h2 : radiusPow (ρ ∘ e) (Finsupp.mapDomain e.symm d) = radiusPow ρ d := by
    rw [radiusPow_mapDomain]
    have : (ρ ∘ e) ∘ e.symm = ρ := by
      funext t
      simp
    rw [this]
  rwa [h2] at h1

theorem isBoundedOnPolydisc_of_rename_equiv (e : σ ≃ τ) {w : SeminormPoint vk K} {ρ : τ → ℝ} {F : MvPowerSeries σ K} {t : ℝ}
    (h : IsBoundedOnPolydisc w ρ (rename e F) t) : IsBoundedOnPolydisc w (ρ ∘ e) F t := by
  have h' : IsBoundedOnPolydisc w ((ρ ∘ e) ∘ e.symm) (rename e F) t := by
    have : (ρ ∘ e) ∘ e.symm = ρ := by
      funext t
      simp
    rwa [this]
  have := isBoundedOnPolydisc_rename_equiv e.symm (F := rename e F) (ρ := ρ ∘ e) (by simpa using h')
  rwa [rename_symm_rename] at this

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates

import Desingularization.SemistableReduction.SeriesFamilies.EqModMaximalIdeal
import Desingularization.SemistableReduction.SeriesFamilies.RenameEquiv
import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyCodim
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) {V : Desingularization.LogRegularModels.Model k K} (hv : Desingularization.LogRegularModels.IsNormalVariety V) {z : Subalgebra k K} (hz : z ∈ V) :
    BirationalAlgebra.IsLocalSubalgebra z := by
  obtain ⟨⟨s, -, -, -, hW⟩, -⟩ := hv
  rw [hW] at hz
  obtain ⟨A, -, hzA⟩ := Set.mem_iUnion₂.1 hz
  exact ((hb.spec_iff).1 hzA).1

theorem sumFinsuppEquivProdFinsupp_mapDomain_inl {σ β : Type} (d₀ : σ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ β) d₀) = (d₀, 0) := by
  ext a
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · simp [Finsupp.mapDomain_of_notMem_range]

theorem eq_fst_and_snd_eq_zero_of_mapDomain_inl {σ β : Type} (d : σ ⊕ β →₀ ℕ) (d₀ : σ →₀ ℕ) (h : Finsupp.mapDomain Sum.inl d₀ = d) :
    d₀ = (Finsupp.sumFinsuppEquivProdFinsupp d).1 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  subst h
  rw [sumFinsuppEquivProdFinsupp_mapDomain_inl]
  exact ⟨rfl, rfl⟩

theorem coeff_rename_inl_of_snd_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    coeff d (rename (Sum.inl : σ → σ ⊕ β) F) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 F := by
  classical
  have hex : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d := by
    refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp d).1, ?_⟩
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    rw [sumFinsuppEquivProdFinsupp_mapDomain_inl]
    ext a
    · rfl
    · rw [h2]
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_pos hex, (eq_fst_and_snd_eq_zero_of_mapDomain_inl d _ hex.choose_spec).1]

theorem coeff_rename_inl_of_snd_ne_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0) : coeff d (rename (Sum.inl : σ → σ ⊕ β) F) = 0 := by
  classical
  have hex : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d :=
    fun ⟨d₀, h⟩ => h2 (eq_fst_and_snd_eq_zero_of_mapDomain_inl d d₀ h).2
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_neg hex]

theorem coeff_compExpand {σ β : Type} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (x : K) (d : σ ⊕ β →₀ ℕ) :
    coeff d (compExpand τ₁ τ₂ x) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ x))) := rfl

theorem compExpand_sub_rename_inl_mem_nonunits {σ β : Type} {z : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K)
    (h0 : ∀ f, constantCoeff (τ₂ f) = f) (n x : K)
    (hsmall : ∀ d₁ (d₂ : β →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ (τ₁ (coeff d₂ (τ₂ x))) ∈ Desingularization.LogRegularModels.nonUnits z) :
    ∀ d, coeff d (C n⁻¹ * compExpand τ₁ τ₂ x - rename Sum.inl (C n⁻¹ * τ₁ x)) ∈ Desingularization.LogRegularModels.nonUnits z := by
  intro d
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [map_sub, coeff_rename_inl_of_snd_eq_zero _ d h2, coeff_C_mul, coeff_C_mul, coeff_compExpand, h2,
      coeff_zero_eq_constantCoeff_apply, h0, sub_self]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  · rw [map_sub, coeff_rename_inl_of_snd_ne_zero _ d h2, sub_zero, coeff_C_mul, coeff_compExpand]
    exact hsmall _ _ h2

end Desingularization.SemistableReduction.BallFamilies.BallCodimension

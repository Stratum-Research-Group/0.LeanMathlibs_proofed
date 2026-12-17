import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CongruenceModNonUnits
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RenameEquivAppend
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem (hb : BirationalSubalgebras.SubalgebraSpecProperties k) {V : BirationalSpace k K} (hv : IsNormalSeparatedVariety V) {z : Subalgebra k K} (hz : z ∈ V) :
    BirationalSubalgebras.IsLocalSubalgebra z := by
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

theorem coeff_renameVars_inl_of_snd_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    coeff d (renameVars (Sum.inl : σ → σ ⊕ β) F) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 F := by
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

theorem coeff_renameVars_inl_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0) : coeff d (renameVars (Sum.inl : σ → σ ⊕ β) F) = 0 := by
  classical
  have hex : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d :=
    fun ⟨d₀, h⟩ => h2 (eq_fst_and_snd_eq_zero_of_mapDomain_inl d d₀ h).2
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_neg hex]

theorem coeff_compExpansion {σ β : Type} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (x : K) (d : σ ⊕ β →₀ ℕ) :
    coeff d (compExpansion τ₁ τ₂ x) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ x))) := rfl

theorem coeff_compExpansion_sub_renameVars_mem_nonUnitsIn {σ β : Type} {z : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K)
    (h0 : ∀ f, constantCoeff (τ₂ f) = f) (n x : K)
    (hsmall : ∀ d₁ (d₂ : β →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ (τ₁ (coeff d₂ (τ₂ x))) ∈ nonUnitsIn z) :
    ∀ d, coeff d (C n⁻¹ * compExpansion τ₁ τ₂ x - renameVars Sum.inl (C n⁻¹ * τ₁ x)) ∈ nonUnitsIn z := by
  intro d
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [map_sub, coeff_renameVars_inl_of_snd_eq_zero _ d h2, coeff_C_mul, coeff_C_mul, coeff_compExpansion, h2,
      coeff_zero_eq_constantCoeff_apply, h0, sub_self]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  · rw [map_sub, coeff_renameVars_inl_eq_zero _ d h2, sub_zero, coeff_C_mul, coeff_compExpansion]
    exact hsmall _ _ h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

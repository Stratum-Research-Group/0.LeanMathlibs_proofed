import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftedPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def formalGroupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem formalGroupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) : HasSubst (formalGroupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold formalGroupLaw; split_ifs <;> simp)

theorem formalGroupLaw_map (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (formalGroupLaw n T ε j).map (i : K →+* K') = formalGroupLaw n (i T) ε j := by
  unfold formalGroupLaw; split_ifs <;> simp

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem compExpansion_map_eq_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (f : K) : compExpansion τ' τ' (i f) = mapCoeffs i (compExpansion τ τ f) := by
  ext d; rw [coeff_compExpansion, h, coeff_mapCoeffs, h, coeff_mapCoeffs, coeff_mapCoeffs, coeff_compExpansion]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := DFunLike.congr_fun h1 x; simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := DFunLike.congr_fun h2 x; simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this

theorem compExpansion_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
    (h₁ : τ₁ x = C x) (h₂ : τ₂ x = C x) : compExpansion τ₁ τ₂ x = C x := by
  classical
  ext d
  rw [coeff_compExpansion, h₂, coeff_C, coeff_C]
  by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [if_pos hd2, h₁, coeff_C]
    by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).2 ⟨hd1, hd2⟩)]
    · rw [if_neg hd1, if_neg (fun h => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).1)]
  · rw [if_neg hd2, map_zero, map_zero, if_neg (fun h => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).2)]

theorem compExpansion_eq_subst_formalGroupLaw (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, compExpansion τ τ f = subst (formalGroupLaw n T ε) (τ f)) (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, compExpansion τ' τ' f = subst (formalGroupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (formalGroupLaw_hasSubst n (i T) ε)).restrictScalars (⊥ : Subfield k)).comp τ'
  have hψ : ∀ f, ψ f = subst (formalGroupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have hagree : ∀ f ∈ Set.range i ∪ Set.range v, φ f = ψ f := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, compExpansion_map_eq_mapCoeffs i τ' τ hi a, hp a, hi, mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst (formalGroupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact formalGroupLaw_map i n T ε j
    · rw [hφ, hψ, hv, compExpansion_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (formalGroupLaw_hasSubst n (i T) ε), AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp
  have key := hPowerSeriesHomExtensionLaws.algHom_ext_of_eq_on_algebraMap (Set.range i ∪ Set.range v) φ ψ hQ2
    (fun c => hagree _ (Or.inl ⟨algebraMap k K c, i.commutes c⟩)) hagree
  intro f
  rw [← hφ, key, hψ]

theorem isGroupLaw_liftPres (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) (hp : p.IsGroupLaw) : (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).IsGroupLaw :=
  compExpansion_eq_subst_formalGroupLaw hSA hPowerSeriesHomExtensionLaws i v hQ.2.2 p.N p.τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ p).τ p.T p.ε hp (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ p)
    (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ p)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

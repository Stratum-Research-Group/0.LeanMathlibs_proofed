import Desingularization.SemistableReduction.SeriesFamilies.PresentationLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def groupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem groupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) : HasSubst (groupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold groupLaw; split_ifs <;> simp)

theorem map_groupLaw (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (groupLaw n T ε j).map (i : K →+* K') = groupLaw n (i T) ε j := by
  unfold groupLaw
  split_ifs <;> simp

theorem coeff_compExpand {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (compExpand τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem compExpand_map_eq_mapCoeffs {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = mapCoeffs i (τ f)) (f : K) : compExpand τ' τ' (i f) = mapCoeffs i (compExpand τ τ f) := by
  ext d
  rw [coeff_compExpand, h, coeff_mapCoeffs, h, coeff_mapCoeffs, coeff_mapCoeffs, coeff_compExpand]

theorem sumFinsupp_eq_zero_iff {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl
    constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := DFunLike.congr_fun h1 x
      simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := DFunLike.congr_fun h2 x
      simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this

theorem compExpand_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[k] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
    (h₁ : τ₁ x = C x) (h₂ : τ₂ x = C x) : compExpand τ₁ τ₂ x = C x := by
  classical
  ext d
  rw [coeff_compExpand, h₂, coeff_C, coeff_C]
  by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [if_pos hd2, h₁, coeff_C]
    by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos hd1, if_pos ((sumFinsupp_eq_zero_iff d).2 ⟨hd1, hd2⟩)]
    · rw [if_neg hd1, if_neg (fun h => hd1 ((sumFinsupp_eq_zero_iff d).1 h).1)]
  · rw [if_neg hd2, map_zero, map_zero, if_neg (fun h => hd2 ((sumFinsupp_eq_zero_iff d).1 h).2)]

theorem compExpand_eq_subst_groupLaw_of_extension (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K') (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[k] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[k] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, compExpand τ τ f = subst (groupLaw n T ε) (τ f)) (hi : ∀ f, τ' (i f) = mapCoeffs i (τ f))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, compExpand τ' τ' f = subst (groupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[k] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (groupLaw_hasSubst n (i T) ε)).restrictScalars k).comp τ'
  have hψ : ∀ f, ψ f = subst (groupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have key := hDeformationExtension.hom_ext (Set.range i ∪ Set.range v) φ ψ hQ2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, compExpand_map_eq_mapCoeffs i τ' τ hi a, hp a, hi, mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst (groupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact map_groupLaw i n T ε j
    · rw [hφ, hψ, hv, compExpand_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (groupLaw_hasSubst n (i T) ε), AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp)
  intro f
  rw [← hφ, key, hψ]

theorem isGroupLaw_liftPresentation (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N)
    (p : LocalPresentation k K) (hp : p.IsGroupLaw) : (liftPresentation hDeformationExtension i v N hQ p).IsGroupLaw :=
  compExpand_eq_subst_groupLaw_of_extension hSA hDeformationExtension i v hQ.2.2 p.N p.τ (liftPresentation hDeformationExtension i v N hQ p).τ p.T p.ε hp (liftPresentation_expand_map hDeformationExtension i v N hQ p)
    (liftPresentation_expand_vars hDeformationExtension i v N hQ p)

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts

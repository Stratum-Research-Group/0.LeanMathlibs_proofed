import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionOfInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def groupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem groupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    HasSubst (groupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold groupLaw; split_ifs <;> simp)

theorem groupLaw_map (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (groupLaw n T ε j).map (i : K →+* K') = groupLaw n (i T) ε j := by
  unfold groupLaw
  split_ifs <;> simp

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
        (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem compExpansion_map {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = (τ f).map (i : K →+* K')) (f : K) :
    compExpansion τ' τ' (i f) = (compExpansion τ τ f).map (i : K →+* K') := by
  ext d
  rw [coeff_compExpansion, h, coeff_map, coeff_map, coeff_compExpansion]
  show coeff _ (τ' (i _)) = _
  rw [h, coeff_map]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧
      (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl
    constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := DFunLike.congr_fun h1 x
      simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := DFunLike.congr_fun h2 x
      simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this

theorem compExpansion_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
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

theorem compExpansion_eq_subst_groupLaw_of_extension (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K')
    (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K)
    (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, compExpansion τ τ f = subst (groupLaw n T ε) (τ f))
    (hi : ∀ f, τ' (i f) = (τ f).map (i : K →+* K'))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, compExpansion τ' τ' f = subst (groupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (groupLaw_hasSubst n (i T) ε)).restrictScalars (⊥ : Subfield k)).comp τ'
  have hψ : ∀ f, ψ f = subst (groupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have key := hPowerSeriesHomExtensionLaws.algHom_ext_of_range_algebraMap_subset (Set.range i ∪ Set.range v) φ ψ hQ2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, compExpansion_map i τ' τ hi a, hp a, hi, map_subst (groupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact groupLaw_map i n T ε j
    · rw [hφ, hψ, hv, compExpansion_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (groupLaw_hasSubst n (i T) ε), AlgHom.commutes,
        MvPowerSeries.algebraMap_apply]
      simp)
  intro f
  rw [← hφ, key, hψ]

theorem exists_isConstantCoeffSection_extension (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {σ : Type}
    (τ : PowerSeriesHom k K σ)
    (hτ : IsConstantCoeffSection τ) : ∃ τ' : PowerSeriesHom k K' σ, IsConstantCoeffSection τ' ∧ (∀ f, τ' (i f) = (τ f).map (i : K →+* K')) ∧
      ∀ a, τ' (v a) = C (v a) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
    { (MvPowerSeries.map (i : K →+* K')).comp τ.toRingHom with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
  have hψ : ∀ f, ψ f = (τ f).map (i : K →+* K') := fun _ => rfl
  obtain ⟨τ', h1, h2, h3⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun a => C (v a)) hV.1 hV.2
    (fun f => by rw [hψ, constantCoeff_map, hτ f]; rfl) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, hψ], h3⟩

theorem exists_isExtensionFixing_and_localPresentation (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) :
    (∀ {σ : Type} (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ → ∃ τ' : PowerSeriesHom k K' σ, IsConstantCoeffSection τ' ∧ IsExtensionFixing i v τ τ') ∧
    ∀ p : LocalPresentation k K, ∃ p' : LocalPresentation k K', InducesFixingVariables i v p p' ∧ (p.IsGroupLaw → p'.IsGroupLaw) := by
  refine ⟨fun τ hτ => ?_, fun p => ?_⟩
  · obtain ⟨τ', h1, h2, h3⟩ := exists_isConstantCoeffSection_extension hPowerSeriesHomExtensionLaws hV τ hτ
    exact ⟨τ', h1, fun f d => by rw [h2, coeff_map]; rfl, h3⟩
  · obtain ⟨N, τ, id0, T, ε, fixT⟩ := p
    obtain ⟨τ', h1, h2, h3⟩ := exists_isConstantCoeffSection_extension hPowerSeriesHomExtensionLaws hV τ id0
    have fixT' : τ' (i T) = C (i T) := by rw [h2, fixT, map_C]; rfl
    refine ⟨⟨N, τ', h1, i T, ε, fixT'⟩,
      ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, h3⟩, ?_⟩
    · show coeff d (τ' (i (f : K))) =
        i (coeff (Finsupp.equivMapDomain (finCongr rfl) d) (τ (f : K)))
      have e : Finsupp.equivMapDomain (finCongr rfl) d = d := by ext x; simp
      rw [h2, coeff_map, e]; rfl
    · intro hg
      exact compExpansion_eq_subst_groupLaw_of_extension hSA hPowerSeriesHomExtensionLaws i v hV.2 N τ τ' T ε hg h2 h3
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

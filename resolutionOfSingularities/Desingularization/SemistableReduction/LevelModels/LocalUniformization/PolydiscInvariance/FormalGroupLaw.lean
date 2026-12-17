import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionOfInvariant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def formalGroupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem formalGroupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) : HasSubst (formalGroupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold formalGroupLaw; split_ifs <;> simp)

theorem formalGroupLaw_map (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (formalGroupLaw n T ε j).map (i : K →+* K') = formalGroupLaw n (i T) ε j := by
  unfold formalGroupLaw
  split_ifs <;> simp

theorem coeff_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (composeExpansions τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem composeExpansions_map {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = (τ f).map (i : K →+* K')) (f : K) :
    composeExpansions τ' τ' (i f) = (composeExpansions τ τ f).map (i : K →+* K') := by
  ext d
  rw [coeff_composeExpansions, h, coeff_map, coeff_map, coeff_composeExpansions]
  show coeff _ (τ' (i _)) = _
  rw [h, coeff_map]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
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

theorem composeExpansions_eq_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[k] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
    (h₁ : τ₁ x = C x) (h₂ : τ₂ x = C x) : composeExpansions τ₁ τ₂ x = C x := by
  classical
  ext d
  rw [coeff_composeExpansions, h₂, coeff_C, coeff_C]
  by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [if_pos hd2, h₁, coeff_C]
    by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp d).2 ⟨hd1, hd2⟩)]
    · rw [if_neg hd1, if_neg (fun h => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp d).1 h).1)]
  · rw [if_neg hd2, map_zero, map_zero, if_neg (fun h => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp d).1 h).2)]

theorem composeExpansions_eq_subst_formalGroupLaw_of_extension (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (i : K →ₐ[k] K') (v : ι → K')
    (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[k] MvPowerSeries (Fin n) K) (τ' : K' →ₐ[k] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, composeExpansions τ τ f = subst (formalGroupLaw n T ε) (τ f))
    (hi : ∀ f, τ' (i f) = (τ f).map (i : K →+* K'))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, composeExpansions τ' τ' f = subst (formalGroupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[k] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (formalGroupLaw_hasSubst n (i T) ε)).restrictScalars k).comp τ'
  have hψ : ∀ f, ψ f = subst (formalGroupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have key := hPowerSeriesExtension.hom_ext (Set.range i ∪ Set.range v) φ ψ hQ2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, composeExpansions_map i τ' τ hi a, hp a, hi, map_subst (formalGroupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact formalGroupLaw_map i n T ε j
    · rw [hφ, hψ, hv, composeExpansions_eq_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (formalGroupLaw_hasSubst n (i T) ε), AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp)
  intro f
  rw [← hφ, key, hψ]

theorem exists_isDeformationMap_fixing_vars (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) {σ : Type} (τ : PowerSeriesHom vk K σ)
    (hτ : IsDeformationMap τ) : ∃ τ' : PowerSeriesHom vk K' σ, IsDeformationMap τ' ∧ (∀ f, τ' (i f) = (τ f).map (i : K →+* K')) ∧
      ∀ a, τ' (v a) = C (v a) := by
  let ψ : K →ₐ[k] MvPowerSeries σ K' :=
    { (MvPowerSeries.map (i : K →+* K')).comp τ.toRingHom with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
  have hψ : ∀ f, ψ f = (τ f).map (i : K →+* K') := fun _ => rfl
  obtain ⟨τ', h1, h2, h3⟩ := hPowerSeriesExtension.ext i v ψ (fun a => C (v a)) hV.1 hV.2
    (fun f => by rw [hψ, constantCoeff_map, hτ f]; rfl) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, hψ], h3⟩

theorem exists_isExtensionFixing_and_extendsPresentationFixingVars [Finite ι] (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (hE : ExtensionMapsFieldOfDefinitionToPowerSeries vk) :
    (∀ {σ : Type} (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → ∃ τ' : PowerSeriesHom vk K' σ, IsDeformationMap τ' ∧ IsExtensionFixing i v τ τ') ∧
    ∀ p : LocalPresentation vk K, ∃ p' : LocalPresentation vk K', ExtendsPresentationFixingVars i v p p' ∧ (p.HasGroupLaw → p'.HasGroupLaw) := by
  refine ⟨fun τ hτ => ?_, fun p => ?_⟩
  · obtain ⟨τ', h1, h2, h3⟩ := exists_isDeformationMap_fixing_vars hPowerSeriesExtension hV τ hτ
    exact ⟨τ', h1, fun f d => by rw [h2, coeff_map]; rfl, h3⟩
  · obtain ⟨N, τ, id0, T, ε, fixT, lev⟩ := p
    obtain ⟨τ', h1, h2, h3⟩ := exists_isDeformationMap_fixing_vars hPowerSeriesExtension hV τ id0
    have fixT' : τ' (i T) = C (i T) := by rw [h2, fixT, map_C]; rfl
    have lev' : MapsFieldOfDefinitionToPowerSeries vk ⇑τ' := by
      obtain ⟨K₀, hK₀, hl⟩ := lev
      let ψ : K →ₐ[k] MvPowerSeries (Fin N) K' :=
        { (MvPowerSeries.map (i : K →+* K')).comp τ.toRingHom with
          commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
      refine hE i v ψ (fun a => C (v a)) τ' hV.1 hV.2 ⟨K₀, hK₀, fun f hf d => ?_, fun a d => ?_⟩ h2 h3
      · show coeff d ((τ f).map (i : K →+* K')) ∈ _
        rw [coeff_map]
        exact Subfield.subset_closure (Or.inl ⟨_, hl f hf d, rfl⟩)
      · classical
        rw [coeff_C]
        split_ifs
        · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
        · exact zero_mem _
    refine ⟨⟨N, τ', h1, i T, ε, fixT', lev'⟩, ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, h3⟩, ?_⟩
    · show coeff d (τ' (i (f : K))) = i (coeff (Finsupp.equivMapDomain (finCongr rfl) d) (τ (f : K)))
      have e : Finsupp.equivMapDomain (finCongr rfl) d = d := by
        ext x
        simp
      rw [h2, coeff_map, e]
      rfl
    · intro hg
      exact composeExpansions_eq_subst_formalGroupLaw_of_extension hSA hPowerSeriesExtension i v hV.2 N τ τ' T ε hg h2 h3
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties

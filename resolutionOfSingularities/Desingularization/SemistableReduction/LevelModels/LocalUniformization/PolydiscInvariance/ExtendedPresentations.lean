import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalizationNormOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {R₀ : Subalgebra vk.integer K}

theorem toFun_le_one_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR' : η'.R = ⊤) (hcen : η.HasCenter R₀) :
    ∀ g ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v), η'.v g ≤ 1 := by
  intro g hg
  obtain ⟨P, hP, rfl⟩ := exists_mvPolynomial_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  refine toFun_eval₂_le hR' i v P 1 zero_le_one fun d => ?_
  rw [← hGE.1.2, hvc]
  exact mul_le_one₀ (hcen.2 _ (hP d)).1 (radiusPow_nonneg (fun a => (hc a).1.le) d)
    (radiusPow_le_one (fun a => (hc a).1.le) (fun a => (hc a).2) d)

theorem exists_mul_mem_adjoin_of_isLocalizationOf {A : Subalgebra vk.integer K} (hA : IsLocalizationOf A R₀) :
    ∀ g ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v), ∃ β ∈ A, IsUnitIn R₀ β ∧
      i β * g ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) := by
  have hiA : ∀ a ∈ A, i a ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) := fun a ha =>
    Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have h1 : IsUnitIn R₀ (1 : K) := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hmul : ∀ {a b : K}, IsUnitIn R₀ a → IsUnitIn R₀ b → IsUnitIn R₀ (a * b) := fun ha hb =>
    ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hA.2 r hr
      refine ⟨b, hb, hbU, ?_⟩
      rw [← map_mul, mul_div_cancel₀ _ hbU.2.1]; exact hiA a ha
    · exact ⟨1, one_mem _, h1, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)⟩
  | algebraMap r => exact ⟨1, one_mem _, h1, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, hβU, hx⟩ := hx
    obtain ⟨γ, hγ, hγU, hy⟩ := hy
    refine ⟨β * γ, mul_mem hβ hγ, hmul hβU hγU, ?_⟩
    have e : i (β * γ) * (x + y) = i γ * (i β * x) + i β * (i γ * y) := by rw [map_mul]; ring
    rw [e]; exact add_mem (mul_mem (hiA γ hγ) hx) (mul_mem (hiA β hβ) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨β, hβ, hβU, hx⟩ := hx
    obtain ⟨γ, hγ, hγU, hy⟩ := hy
    refine ⟨β * γ, mul_mem hβ hγ, hmul hβU hγU, ?_⟩
    have e : i (β * γ) * (x * y) = (i β * x) * (i γ * y) := by rw [map_mul]; ring
    rw [e]; exact mul_mem hx hy

theorem isLocalRingOfFiniteTypeModel_localizationNormOne (hV : IsPurelyTranscendentalBy i v) (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR' : η'.R = ⊤)
    (hcen : η.HasCenter R₀) (hE : IsLocalRingOfFiniteTypeModel R₀) :
    IsLocalRingOfFiniteTypeModel (localizationNormOne η' hR' (Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v))) := by
  obtain ⟨A, hFG, hFr, hsp⟩ := hE
  obtain ⟨-, hA⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hsp
  have hcen' := hasCenter_localizationNormOne (hw := hR') (toFun_le_one_of_mem_adjoin hGE hc hR' hcen)
  set B := Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v) with hB
  set A' := Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) with hA'
  have hA'B : A' ≤ B := Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hA.1))
  have hFG' : A'.FG := by
    have h1 : Algebra.adjoin vk.integer (i '' (A : Set K)) = A.map (i.restrictScalars vk.integer) := by
      have := AlgHom.map_adjoin (i.restrictScalars vk.integer) (A : Set K)
      rw [Algebra.adjoin_eq] at this; exact this.symm
    rw [hA', Algebra.adjoin_union, h1]
    exact (hFG.map _).sup ⟨(Set.finite_range v).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hun : ∀ β, IsUnitIn R₀ β → η'.v (i β) = 1 := fun β hβ => by
    rw [← hGE.1.2]
    exact le_antisymm (hcen.2 β hβ.1).1 (not_lt.1 fun h => (hcen.2 β hβ.1).2.1 h hβ)
  refine ⟨A', hFG', isFractionSubalgebra_adjoin hV hFr, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨isLocalSubalgebra_of_hasCenter hcen' hR', hA'B.trans le_localizationNormOne, ?_⟩⟩
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨β, hβ, hβU, hβg⟩ := exists_mul_mem_adjoin_of_isLocalizationOf hA g hg
  obtain ⟨γ, hγ, hγU, hγh⟩ := exists_mul_mem_adjoin_of_isLocalizationOf hA h hh
  have hiA : ∀ a ∈ A, i a ∈ A' := fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hb : i β * (i γ * h) ∈ A' := mul_mem (hiA β hβ) hγh
  have hb1 : η'.v (i β * (i γ * h)) = 1 := by
    rw [toFun_mul_of_support_eq_top hR', toFun_mul_of_support_eq_top hR', hun β hβU, hun γ hγU, h1, one_mul, one_mul]
  refine ⟨i γ * (i β * g), mul_mem (hiA γ hγ) hβg, i β * (i γ * h), hb, ?_, ?_⟩
  · by_contra hn
    have := (hcen'.2 _ (le_localizationNormOne (hA'B hb))).2.2 hn
    rw [hb1] at this; exact lt_irrefl _ this
  · have hβ0 : i β ≠ 0 := (map_ne_zero i).2 hβU.2.1
    have hγ0 : i γ ≠ 0 := (map_ne_zero i).2 hγU.2.1
    have hh0 : h ≠ 0 := ne_zero_of_toFun_eq_one h1
    field_simp

theorem mapsFieldOfDefinitionToPowerSeries_of_extendsPresentation (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K) (τ' : PowerSeriesHom vk K' (Fin p.N))
    (hE : IsExtensionFixing i v p.τ τ') (p' : LocalPresentation vk K') (hI : CubeTowers.ExtendsPresentationFixingVars i v p p') : MapsFieldOfDefinitionToPowerSeries vk τ' := by
  obtain ⟨N', τ'', id0'', T'', ε'', fixT'', lev''⟩ := p'
  obtain ⟨⟨hN, _, _, hc⟩, hv⟩ := hI
  change N' = p.N at hN
  subst hN
  have hτ : τ'' = τ' := by
    refine algHom_ext_of_isPurelyTranscendentalBy hV τ'' τ' (fun f => ?_) (fun b => ?_)
    · refine MvPowerSeries.ext fun d => ?_
      obtain ⟨hf, e⟩ := hc ⟨f, Algebra.mem_top⟩ d
      have e' : coeff d (τ'' (i f)) = i (coeff d (p.τ f)) := by simpa using e
      rw [e', hE.1 f d]
    · exact (hv b).trans (hE.2 b).symm
  subst hτ
  exact lev''

theorem hasGroupLaw_of_extendsPresentationFixingVars (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K) (τ' : PowerSeriesHom vk K' (Fin p.N)) (hid : ∀ f, constantCoeff (τ' f) = f)
    (hT : τ' (i p.T) = C (i p.T)) (hE : IsExtensionFixing i v p.τ τ') (p' : LocalPresentation vk K') (hI : CubeTowers.ExtendsPresentationFixingVars i v p p') (hg : p'.HasGroupLaw) :
    LocalPresentation.HasGroupLaw (⟨p.N, τ', hid, i p.T, p.ε, hT, mapsFieldOfDefinitionToPowerSeries_of_extendsPresentation hV p τ' hE p' hI⟩ : LocalPresentation vk K') := by
  obtain ⟨N', τ'', id0'', T'', ε'', fixT'', lev''⟩ := p'
  obtain ⟨⟨hN, hε, ⟨hTm, hTe⟩, hc⟩, hv⟩ := hI
  change N' = p.N at hN
  subst hN
  have hε' : ε'' = p.ε := funext fun a => by simpa using hε a
  have hT' : T'' = i p.T := hTe
  have hτ : τ'' = τ' := by
    refine algHom_ext_of_isPurelyTranscendentalBy hV τ'' τ' (fun f => ?_) (fun b => ?_)
    · refine MvPowerSeries.ext fun d => ?_
      obtain ⟨hf, e⟩ := hc ⟨f, Algebra.mem_top⟩ d
      have e' : coeff d (τ'' (i f)) = i (coeff d (p.τ f)) := by simpa using e
      rw [e', hE.1 f d]
    · exact (hv b).trans (hE.2 b).symm
  subst hε' hT' hτ
  exact hg

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationNormOne

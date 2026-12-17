import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalizationAtNormOne
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MoveAlgebraicity
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussBoundRules
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesMapProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesHomExtensionLaws
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {η : SeminormPoint k K} {η' : SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {R₀ : Subalgebra k K}

theorem algHom_ext_of_isPureTranscendentalBy {A : Type u} [CommRing A] [Algebra (⊥ : Subfield k) A] (hV : IsPureTranscendentalBy i v)
    (φ ψ : K' →ₐ[(⊥ : Subfield k)] A) (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : ∀ b, φ (v b) = ψ (v b)) : φ = ψ := by
  let S : Subfield K' :=
    { carrier := {y | φ y = ψ y}
      mul_mem' := fun {a b} (ha : φ a = ψ a) (hb : φ b = ψ b) => show φ (a * b) = ψ (a * b) by
        rw [map_mul, map_mul, ha, hb]
      one_mem' := show φ 1 = ψ 1 by rw [map_one, map_one]
      add_mem' := fun {a b} (ha : φ a = ψ a) (hb : φ b = ψ b) => show φ (a + b) = ψ (a + b) by
        rw [map_add, map_add, ha, hb]
      zero_mem' := show φ 0 = ψ 0 by rw [map_zero, map_zero]
      neg_mem' := fun {a} (ha : φ a = ψ a) => show φ (-a) = ψ (-a) by rw [map_neg, map_neg, ha]
      inv_mem' := fun y (hy' : φ y = ψ y) => by
        show φ y⁻¹ = ψ y⁻¹
        by_cases h0 : y = 0
        · rw [h0, inv_zero, map_zero, map_zero]
        have e1 : φ y * φ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        have e2 : ψ y * ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        calc φ y⁻¹ = φ y⁻¹ * (ψ y * ψ y⁻¹) := by rw [e2, mul_one]
          _ = (φ y * φ y⁻¹) * ψ y⁻¹ := by rw [← hy']; ring
          _ = ψ y⁻¹ := by rw [e1, one_mul] }
  let F : IntermediateField k K' := S.toIntermediateField fun x => by
    show φ (algebraMap k K' x) = ψ (algebraMap k K' x)
    rw [← i.commutes x]; exact h1 _
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact h1 f
    · exact h2 b
  rw [hV.2] at hle
  ext x
  exact hle (IntermediateField.mem_top (x := x))

theorem le_one_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR' : η'.R = ⊤) (hcen : η.HasCenterOn R₀) :
    ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v), η'.v g ≤ 1 := by
  intro g hg
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  refine toFun_eval₂_le hR' i v P 1 zero_le_one fun d => ?_
  rw [← hGE.1.2, hvc]
  exact mul_le_one₀ (hcen.2 _ (hP d)).1 (radiusPow_nonneg (fun a => (hc a).1.le) d)
    (radiusPow_le_one (fun a => (hc a).1.le) (fun a => (hc a).2) d)

theorem exists_le_of_lt_one_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hη : η.R = ⊤) (hR' : η'.R = ⊤)
    (hcen : η.HasCenterOn R₀) (hM : MaximalIdealNormBounded η R₀) : ∃ c' < 1, ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v),
      η'.v g < 1 → η'.v g ≤ c' := by
  classical
  obtain ⟨cR, hcR, hcRb⟩ := hM
  have hm : ∃ m, 0 ≤ m ∧ m < 1 ∧ ∀ a, c a < 1 → c a ≤ m := by
    by_cases hne : (Finset.univ.filter fun a => c a < 1).Nonempty
    · obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image _ c hne
      exact ⟨c a0, (hc a0).1.le, (Finset.mem_filter.1 ha0).2,
        fun a ha => hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun a ha => absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ hne⟩
  obtain ⟨m, hm0, hm1, hm⟩ := hm
  refine ⟨max cR m, max_lt hcR hm1, fun g hg hlt => ?_⟩
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  have h0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  refine toFun_eval₂_le hR' i v P _ (le_max_of_le_right hm0) fun d => ?_
  rw [← hGE.1.2, hvc]
  have hgauss := hGE.2.2.2 P (fun d => mem_support_of_support_eq_top hη _) d
  have hPd1 : η.v (P.coeff d) ≤ 1 := (hcen.2 _ (hP d)).1
  by_cases hex : ∃ a, d a ≠ 0 ∧ c a < 1
  · obtain ⟨a, hda, hca⟩ := hex
    calc η.v (P.coeff d) * radiusPow c d ≤ 1 * c a :=
          mul_le_mul hPd1 (radiusPow_le_of_ne_zero h0 (fun a => (hc a).2) d hda) (radiusPow_nonneg h0 d) zero_le_one
      _ ≤ max cR m := by rw [one_mul]; exact le_max_of_le_right (hm a hca)
  · push Not at hex
    have hrp : radiusPow c d = 1 := radiusPow_eq_one d fun a ha => le_antisymm (hc a).2 (hex a ha)
    rw [hrp, mul_one] at hgauss ⊢
    have hlt' : η.v (P.coeff d) < 1 := lt_of_le_of_lt hgauss hlt
    exact le_max_of_le_left (hcRb _ ⟨hP d, (hcen.2 _ (hP d)).2.1 hlt'⟩)

theorem isGroupLaw_mk_of_inducesFixingVariables (hV : IsPureTranscendentalBy i v) (p : LocalPresentation k K) (τ' : PowerSeriesHom k K' (Fin p.N)) (hid : ∀ f, constantCoeff (τ' f) = f)
    (hT : τ' (i p.T) = C (i p.T)) (hE : IsExtensionFixing i v p.τ τ') (p' : LocalPresentation k K') (hI : BallAppending.InducesFixingVariables i v p p') (hg : p'.IsGroupLaw) :
    LocalPresentation.IsGroupLaw (⟨p.N, τ', hid, i p.T, p.ε, hT⟩ : LocalPresentation k K') := by
  obtain ⟨N', τ'', id0'', T'', ε'', fixT''⟩ := p'
  obtain ⟨⟨hN, hε, ⟨hTm, hTe⟩, hc⟩, hv⟩ := hI
  change N' = p.N at hN
  subst hN
  have hε' : ε'' = p.ε := funext fun a => by simpa using hε a
  have hT' : T'' = i p.T := hTe
  have hτ : τ'' = τ' := by
    refine algHom_ext_of_isPureTranscendentalBy hV τ'' τ' (fun f => ?_) (fun b => ?_)
    · refine MvPowerSeries.ext fun d => ?_
      obtain ⟨hf, e⟩ := hc ⟨f, Algebra.mem_top⟩ d
      have e' : coeff d (τ'' (i f)) = i (coeff d (p.τ f)) := by simpa using e
      rw [e', hE.1 f d]
    · exact (hv b).trans (hE.2 b).symm
  subst hε' hT' hτ
  exact hg

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension
universe u

theorem familyExtendsToGaussExtension_of_moveAlgebraicity (k : Type u) [Field k] (hG : GaussExtensionProperties k) (hAW : MoveAlgebraicity k) : FamilyExtendsToGaussExtension k := by
  intro K K' _ _ _ _ s η η' i v c R₀ S p τ' hV hGE hc hη hloc hcen hM hFam hE
  have hR' : η'.R = ⊤ := ((hG.top hV hGE fun a => (hc a).1).1).2 hη
  have hid : ∀ f, constantCoeff (τ' f) = f := by
    let φ : K' →ₐ[(⊥ : Subfield k)] K' :=
      { (MvPowerSeries.constantCoeff).comp (τ' : K' →+* MvPowerSeries (Fin p.N) K') with
        commutes' := fun r => by
          show constantCoeff (τ' (algebraMap _ K' r)) = algebraMap _ K' r
          rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
    have key : φ = AlgHom.id _ K' := Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension.algHom_ext_of_isPureTranscendentalBy hV φ _ (fun g => by
        show constantCoeff (τ' (i g)) = i g
        rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, p.id0])
      (fun b => by
        show constantCoeff (τ' (v b)) = v b
        rw [hE.2, constantCoeff_C])
    intro f; exact DFunLike.congr_fun key f
  have hT : τ' (i p.T) = C (i p.T) := by
    ext d; rw [hE.1, p.apply_radius, coeff_C, coeff_C]; split_ifs <;> simp
  have hB1 := le_one_of_mem_adjoin hGE hc hR' hcen
  obtain ⟨c', hc'1, hc'b⟩ := exists_le_of_lt_one_of_mem_adjoin hGE hc hη hR' hcen hM
  set B := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) with hBdef
  have hcen' : η'.HasCenterOn (localizationAtNormOne η' hR' B) := hasCenter_localizationAtNormOne hB1
  have hloc' : IsLocalSubalgebra (localizationAtNormOne η' hR' B) := isLocalSubalgebra_of_hasCenter hcen' hR'
  have hiR : i '' (R₀ : Set K) ⊆ localizationAtNormOne η' hR' B := fun x hx => le_localizationAtNormOne (Algebra.subset_adjoin (Or.inl hx))
  have hvR : ∀ a, v a ∈ localizationAtNormOne η' hR' B := fun a => le_localizationAtNormOne (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hDom : Dominates (localizationAtNormOne η' hR' B) (R₀.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR ⟨r, hr, rfl⟩
    · obtain ⟨hx1, hnu⟩ := hx
      obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR ⟨r, hr, rfl⟩, fun hU => ?_⟩
      have hrU : ¬ IsUnitIn R₀ r := fun hu => hnu ⟨hx1, (map_ne_zero i).2 hu.2.1, by
        rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨r⁻¹, hu.2.2, rfl⟩⟩
      have hlt : η.v r < 1 := (hcen.2 r hr).2.2 hrU
      rw [hGE.1.2] at hlt
      exact (hcen'.2 (i r) (hiR ⟨r, hr, rfl⟩)).2.1 hlt hU
  obtain ⟨p', hI, hgrp⟩ := (hG.extM hV).2 p
  refine ⟨hid, hT, localizationAtNormOne η' hR' B, hloc', hcen', maximalIdealNormBounded_localizationAtNormOne hB1 hc'1 hc'b,
    ⟨isGroupLaw_mk_of_inducesFixingVariables hV p τ' hid hT hE p' hI (hgrp hFam.grp), ?_, ?_, isFractionSubalgebra_adjoin hV hFam.frac,
      hAW.car_ext i v p.τ τ' hE hV.2 hloc' hDom hvR hFam.car⟩, hiR, hvR, ?_⟩
  · show η'.v (i p.T) ≤ 1
    rw [← hGE.1.2]; exact hFam.T_le
  · exact (hG.fixesRadius_extension_iff p.τ τ' hV hGE (fun a => (hc a).1.le) (fun _ => zero_le_one) p.id0 hE).2 hFam.isInvariantUnderUnitPolydisc
  · intro R hR hiR' hvR'
    refine localizationAtNormOne_le hR (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨a, rfl⟩)
    · exact hiR' hx
    · exact hvR' a

theorem familyExtendsToGaussExtension (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : FamilyExtendsToGaussExtension k :=
  familyExtendsToGaussExtension_of_moveAlgebraicity k
    (gaussExtensionProperties_of_gaussBoundRules k (gaussBoundRules (k := k)) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.powerSeriesMapProperties k)
      (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.powerSeriesHomExtensionLaws_of_powerSeriesMapProperties (k := k) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.powerSeriesMapProperties k)))
    (moveAlgebraicity_of_subalgebraSpecProperties k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k))

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.EffectiveCartierLocus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LocallyPrincipalIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RankZeroGradingPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraRegularity
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

namespace PrincipalBlowupIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_spanIn_singleton_eq_span_singleton {R : Subalgebra k K} (g : K) :
    (Submodule.span R (spanIn R {g}) : Submodule R K) = Submodule.span R {g} := by
  unfold spanIn; exact Submodule.span_eq _

theorem powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton {R : Subalgebra k K} (I : IdealSheaf k K) {g : K} (h : I R = spanIn R {g}) (n : ℕ) :
    powIdeal I n R = spanIn R {g ^ n} := by
  unfold powIdeal
  rw [h, span_spanIn_singleton_eq_span_singleton, Submodule.span_pow, Set.singleton_pow]
  rfl

theorem spanIn_mul_spanIn_singleton_eq_spanIn_singleton_mul {R : Subalgebra k K} {p q : K} :
    spanIn R {f | ∃ a ∈ spanIn R {p}, ∃ b ∈ spanIn R {q}, f = a * b} = spanIn R {p * q} := by
  show ((Submodule.span R {f | ∃ a ∈ spanIn R {p}, ∃ b ∈ spanIn R {q}, f = a * b} : Submodule R K) : Set K) =
    ((Submodule.span R {p * q} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hb
    refine Submodule.mem_span_singleton.2 ⟨r * r', ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨p, Submodule.subset_span rfl, q, Submodule.subset_span rfl, rfl⟩

theorem mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn_singleton [Desingularization.LogResolution.FFiniteCharPos k] {R : Subalgebra k K} (hN : IsNormal R) (I J : IdealSheaf k K) {g₁ g₂ : K}
    (h₁ : I R = spanIn R {g₁}) (h₂ : J R = spanIn R {g₂}) (s d : ℕ) :
    mulIdeal (powIdeal I s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d)) R = spanIn R {g₁ ^ s * g₂ ^ d} := by
  have hicl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d) R = spanIn R {g₂ ^ d} := by
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (powIdeal J d R) = _
    rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton J h₂ d, (StructuralProperties.integralClosureProperties k).span.2.1, (StructuralProperties.integralClosureProperties k).princ hN]
  show spanIn R {f | ∃ a ∈ powIdeal I s R, ∃ b ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d) R, f = a * b} = _
  rw [hicl, powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton I h₁ s, spanIn_mul_spanIn_singleton_eq_spanIn_singleton_mul]

theorem ideal_span_eq_of_spanIn_image_val_eq {R : Subalgebra k K} (T₁ T₂ : Set R)
    (h : spanIn R (Subtype.val '' T₁) = spanIn R (Subtype.val '' T₂)) : Ideal.span T₁ = Ideal.span T₂ := by
  apply Submodule.map_injective_of_injective (f := Algebra.linearMap R K) Subtype.val_injective
  show Submodule.map _ (Submodule.span R T₁) = Submodule.map _ (Submodule.span R T₂)
  rw [Submodule.map_span, Submodule.map_span]
  exact SetLike.coe_injective h

variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

theorem ideal_span_germ_image_eq_span_singleton_of_spanIn_eq (I : X₀.IdealSheafData) (U : X₀.affineOpens) {x : X₀} (hx : x ∈ (U : X₀.Opens))
    (hη : genericPoint X₀ ∈ (U : X₀.Opens)) {g : K} (hg : g ∈ M₀.stalkSubalgebra x)
    (h : spanIn (M₀.stalkSubalgebra x) (SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I.ideal U : Set Γ(X₀, (U : X₀.Opens)))) =
      spanIn (M₀.stalkSubalgebra x) {g}) :
    Ideal.span ((X₀.presheaf.germ (U : X₀.Opens) x hx).hom '' (I.ideal U : Set Γ(X₀, (U : X₀.Opens)))) =
      Ideal.span {(VarietyCharts.stalkEquiv M₀ x).symm ⟨g, hg⟩} := by
  set e := VarietyCharts.stalkEquiv M₀ x
  have h2 : Ideal.span ((e : X₀.presheaf.stalk x →+* M₀.stalkSubalgebra x) ''
      ((X₀.presheaf.germ (U : X₀.Opens) x hx).hom '' (I.ideal U : Set Γ(X₀, (U : X₀.Opens))))) =
      Ideal.span {(⟨g, hg⟩ : M₀.stalkSubalgebra x)} := by
    refine ideal_span_eq_of_spanIn_image_val_eq _ _ ?_
    rw [Set.image_singleton]
    convert h using 2
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun a _ => ?_
    exact VarietyCharts.stalkToField_germ M₀ (U : X₀.Opens) x hx a
  have h3 := congrArg (Ideal.map (e.symm : M₀.stalkSubalgebra x →+* X₀.presheaf.stalk x)) h2
  rw [Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_singleton] at h3
  simpa using h3

end PrincipalBlowupIdeals

open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.BlowupCenterGenerators Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.PrincipalBlowupIdeals in
theorem exists_regular_blowup_into_normalizedBlowup (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hBlowupChartPtIsNormalized : NormalizedBlowupResolution.BlowupChartPointIsNormalizedBlowupChartPoint k) (hCond : NormalizedBlowupResolution.ConductorContainsPow k)
    (hRed : NormalizedBlowupResolution.BlowupChartOfLocalRingDescendsToAffine k) (hBg : NormalizedBlowupResolution.PowMulIntegralClosurePowEqSpanAt k) (hMap : NormalizedBlowupResolution.IdealOfPushforwardEqSpanOnAffine k) (hIA : NormalizedBlowupResolution.IdealOfSheafEqSpanSectionsOnAffine k) {K : Type u} [Field K]
    [Algebra k K] {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k)
    (I₀ : X₀.IdealSheafData) (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (J : IdealSheaf k K)
    (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) (hJ : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J)
    (hreg : ∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsRegularLocalRing R')
    (hPr : ∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsPrincipalAt (pullback M₀.space (M₀.idealOfSheaf I₀)) R')
    (hone : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ pullback M₀.space (M₀.idealOfSheaf I₀) R → (1 : K) ∈ J R)
    (Gm : Set X₀) (hGm : ∀ x ∈ Gm, IsRegularLocalRing (X₀.presheaf.stalk x) ∧ IsPrincipalAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) ∧
      M₀.stalkSubalgebra x ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (π : W ⟶ X₀),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X₀) ⊆ I₀.support ∧ IsCompatible M₀ M' π ∧
      (∀ w, M'.stalkSubalgebra w ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J) ∧ (∀ w, Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ IsIso (π ∣_ NormalizedBlowupResolution.supportCompl I₀) ∧
      IsIso (π ∣_ effectiveCartierLocus a) ∧ Gm ⊆ effectiveCartierLocus a := by
  have := M₀.qc
  have := M₀.ft
  have hN : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian M₀.s
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace M₀.s
  have hchG := exists_idealBoundedChart_mem M₀ hNF hIA hCond I₀ I₀ hnr hgen subset_rfl J hJ
  have hch : ∀ y : X₀, ∃ ch : AffineCoverChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) := fun y =>
    let ⟨ch, h⟩ := hchG y; ⟨ch.toAffineCoverChart, h⟩
  obtain ⟨s, d, hd0, hu⟩ := exists_uniform_exponentBounds_idealBoundedChart M₀ hchG
  have hJb := isCoherentIdeal_powMulIntegralClosurePowIdeal hV hJ hch s d
  set a := (SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M₀ hNF) hV hJb).map (NormalizationModels.normalizationMap X₀) with ha_def
  have h1 : ∀ y, y ∉ I₀.support → (1 : K) ∈ M₀.idealOfSheaf a (M₀.stalkSubalgebra y) := by
    intro y hy
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hyc]
    exact one_mem_spanIn_blowupCenterGenerators_of_not_mem_support hBg hV hnr hone ch.toAffineCoverChart s d hyc hy
  have hsupp : ∀ y ∈ a.support, y ∈ I₀.support := fun y hy =>
    by_contra fun hn => notMemSupportOfOneMemIdeal k K X₀ M₀ a y (h1 y hn) hy
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  have hprop : IsProper (Desingularization.Blowup.blowup.proj a) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp' : (a.support : Set X₀) ≠ Set.univ := fun h =>
    hgen (hsupp _ (by rw [← SetLike.mem_coe, h]; trivial))
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₀ (Desingularization.Blowup.blowup a) (Desingularization.Blowup.blowup.proj a) a hf hsupp'
  have := hint
  have := hiso
  have hDU := modelPointDominatedUnique k
  have hPL := modelPointIsLocal k
  have hnbl : ∀ w, (BlowupModels.blowupModel M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0).stalkSubalgebra w ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J := by
    intro w
    obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ := BlowupModels.blowupModel_space_subset_blowup M₀ _ U0 hU0 hDU hPL a hf ⟨w, rfl⟩
    obtain ⟨ch, hyc, hs, hd⟩ := hu y
    exact mem_normalizedBlowup_of_mem_spec_adjoin_div hRed hBlowupChartPtIsNormalized hV hPr ch.toAffineCoverChart hs hd hd0 hyc (idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hyc) hj hj0 hT
  have hGm' : Gm ⊆ effectiveCartierLocus a := by
    intro x hx
    obtain ⟨hrx, -, hxn⟩ := hGm x hx
    obtain ⟨ch, hxc, hs, -⟩ := hu x
    have hic : IsIntegrallyClosed (M₀.stalkSubalgebra x) :=
      isIntegrallyClosed_of_regularModelPoint k K X₀ M₀ x ((stalkRegularNormalIffSubalgebra k K X₀ M₀ x).1.mp hrx)
    have hNor : IsNormal (M₀.stalkSubalgebra x) := NormalizationModels.mem_of_isIntegral_of_isIntegrallyClosed (NormalizationModels.isFractionSubalgebra_stalkSubalgebra M₀ x) hic
    have hnorm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (M₀.stalkSubalgebra x) = M₀.stalkSubalgebra x :=
      le_antisymm (normalization_le_of_integrallyClosed le_rfl hNor) (le_normalization _)
    have hloc := modelPointIsLocal k K X₀ M₀ x
    obtain ⟨x', hx'⟩ := NormalizationModels.exists_normalizationModel_stalkSubalgebra_eq M₀ hNF (M₀.stalkSubalgebra x)
      ⟨M₀.stalkSubalgebra x, ⟨x, rfl⟩, by rw [hnorm]; exact hloc, NormalizedBlowupModels.dominates_refl _⟩
    have hfx : NormalizationModels.normalizationMap X₀ x' = x := by
      have h := NormalizationModels.dominates_normalizationModel_stalkSubalgebra M₀ hNF x'
      rw [hx'] at h
      exact (modelPointDominatedUnique k K X₀ M₀ (M₀.stalkSubalgebra x) x _ hloc (NormalizedBlowupModels.dominates_refl _) h).symm
    have hE := powMulIntegralClosurePowIdeal_eq_spanIn hBg hV ch.toAffineCoverChart s d x' (hfx ▸ hxc)
    rw [hx'] at hE
    have hRN : M₀.stalkSubalgebra x ∈ (NormalizationModels.normalizationModel M₀ hNF).space := ⟨x', hx'⟩
    obtain ⟨g₁, hg₁⟩ := hPr _ hxn
    obtain ⟨g₂, hg₂⟩ := ((StructuralProperties.normalizedBlowupProperties k).var hV hJ).2.2.1 _ hxn
    rw [ValuationCenters.pullback_eq_of_mem hV hJ hRN] at hg₂
    have hJp : powMulIntegralClosurePowIdeal M₀ I₀ J s d (M₀.stalkSubalgebra x) = spanIn (M₀.stalkSubalgebra x) {g₁ ^ s * g₂ ^ d} :=
      mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn_singleton hNor _ _ hg₁ hg₂ s d
    have haU := hIA X₀ M₀ a ch.U ch.hη x hxc
    rw [idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hxc, ← hE, hJp] at haU
    set g := g₁ ^ s * g₂ ^ d
    have hgR : g ∈ M₀.stalkSubalgebra x := by
      have hgE : g ∈ spanIn (M₀.stalkSubalgebra x) (ch.toAffineCoverChart.blowupCenterGenerators s d) := by
        rw [← hE, hJp]; exact Submodule.subset_span rfl
      exact NormalizedBlowupModels.spanIn_subset ((blowupCenterGenerators_subset_sectionsSubalgebra ch.toAffineCoverChart hs).trans (SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hxc)) hgE
    have hst := ideal_span_germ_image_eq_span_singleton_of_spanIn_eq M₀ a ch.U hxc ch.hη hgR haU.symm
    obtain ⟨U', hU', f, hfa, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.exists_affineOpen_ideal_eq_span_singleton_of_stalk a x ch.U hxc _ hst
    refine ⟨U', f, hU', ?_, hfa⟩
    have : Nonempty (U' : X₀.Opens) := ⟨⟨x, hU'⟩⟩
    refine mem_nonZeroDivisors_of_ne_zero fun hf0 => ?_
    have hη' : genericPoint X₀ ∈ (U' : X₀.Opens) := SectionSubalgebras.genericPoint_mem_of_mem hU'
    have h1g := h1 (genericPoint X₀) hgen
    rw [hIA X₀ M₀ a U' hη' (genericPoint X₀) hη', hfa, hf0, Ideal.span_singleton_eq_bot.2 rfl] at h1g
    simp [spanIn] at h1g
  refine ⟨a, Desingularization.Blowup.blowup a, hint, BlowupModels.blowupModel M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a,
    hf, fun y hy => hsupp y hy, BlowupModels.isCompatible_blowupModel M₀ _ U0 hU0, hnbl, BlowupModels.dominates_blowupModel_stalkSubalgebra M₀ _ U0 hU0, fun w => ?_, hprop,
    BlowupModels.isIso_restrict_of_one_mem_idealOfSheaf M₀ _ hDU hPL a hf (supportCompl I₀) (fun x hx => h1 x hx), isIso_restrict_effectiveCartierLocus _ a hf, hGm'⟩
  exact (stalkRegularNormalIffSubalgebra k K _ _ w).1.mpr (hreg _ (hnbl w))

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

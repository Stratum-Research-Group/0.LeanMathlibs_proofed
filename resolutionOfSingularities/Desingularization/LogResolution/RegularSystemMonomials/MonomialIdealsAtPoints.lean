import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Desingularization.LogResolution.RegularSystemMonomials.AffinePrincipalOpens
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.EmbeddedResolutionAndPrincipalization
import Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.ParametersOfNormalCrossings
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.LocalGeneratorsOnNormalVarieties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels
universe u

def IsMonomialAt (W : Scheme.{u}) (J : W.IdealSheafData) (w : W) : Prop :=
  ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w) (e : Fin m → ℕ)
    (U : W.affineOpens) (hw : w ∈ U.1) (f : Γ(W, U.1)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
    J.ideal U = Ideal.span {f} ∧
    ∃ c : (W.presheaf.stalk w)ˣ, W.presheaf.germ U.1 w hw f = c * ∏ i, z i ^ e i

private theorem regularSystem_ne_zero {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) (hdim : ringKrullDim R = m) (i : Fin m) :
    z i ≠ 0 := by
  classical
  intro h0
  let T : Finset (Fin m) := Finset.univ.erase i
  have hspan : IsLocalRing.maximalIdeal R = Ideal.span (z '' (T : Set (Fin m))) := by
    rw [← hz]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; rw [h0]; exact zero_mem _
      · exact Ideal.subset_span ⟨j, by simp [T, hj], rfl⟩
    · exact Ideal.span_mono (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
  have h3 : m ≤ Submodule.spanFinrank (IsLocalRing.maximalIdeal R) := by
    have := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [hdim] at this
    exact_mod_cast this
  have h4 : Submodule.spanFinrank (IsLocalRing.maximalIdeal R) ≤ m - 1 := by
    rw [hspan]
    calc Submodule.spanFinrank (Ideal.span (z '' (T : Set (Fin m)))) ≤ (z '' (T : Set (Fin m))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (T.finite_toSet.image z)
      _ ≤ (T : Set (Fin m)).ncard := Set.ncard_image_le T.finite_toSet
      _ = m - 1 := by
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have := i.pos
  omega

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mem_spanIn_image_iff (R : Subalgebra k K) (X : Set R) (t : K) :
    t ∈ _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val '' X) ↔ ∃ y ∈ Ideal.span X, (y : K) = t := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, show (Subtype.val '' X : Set K) = (Algebra.linearMap R K) '' X from rfl,
    Submodule.span_image, Submodule.mem_map]
  exact Iff.rfl

private theorem mem_ideal_span_iff_mem_spanIn (R : Subalgebra k K) (X : Set R) (x : R) :
    x ∈ Ideal.span X ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val '' X) := by
  rw [mem_spanIn_image_iff]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [Subtype.ext hyx] at hy

private theorem mem_radical_span_singleton_iff (R : Subalgebra k K) (a x : R) :
    x ∈ (Ideal.span {a}).radical ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.radical R {(a : K)} := by
  show (∃ n : ℕ, x ^ n ∈ Ideal.span {a}) ↔
    ((x : K) ∈ R ∧ ∃ n : ℕ, (x : K) ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {(a : K)})
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨x.2, n, ?_⟩
    have := (mem_ideal_span_iff_mem_spanIn R {a} (x ^ n)).1 hn
    rwa [Set.image_singleton, SubmonoidClass.coe_pow] at this
  · rintro ⟨-, n, hn⟩
    refine ⟨n, (mem_ideal_span_iff_mem_spanIn R {a} (x ^ n)).2 ?_⟩
    rwa [Set.image_singleton, SubmonoidClass.coe_pow]

private theorem rad_spanIn (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.radical R S := by
  have h : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) =
      _root_.Desingularization.LogRegularModels.spanIn R S := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  unfold _root_.Desingularization.LogRegularModels.radical
  rw [h]

private theorem exists_stalkEquiv {W : Scheme.{u}} [IsIntegral W]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (w : W) :
    ∃ φe : W.presheaf.stalk w ≃+* M.stalkSubalgebra w, ∀ t,
      (φe t : K) = Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M w t := by
  have hmem : ∀ t, Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M w t ∈
      M.stalkSubalgebra w :=
    fun t => (Desingularization.SemistableReduction.SchemeModels.AffineCharts.mem_stalkSubalgebra M).2 ⟨t, rfl⟩
  refine ⟨RingEquiv.ofBijective ((Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField
    M w).codRestrict (M.stalkSubalgebra w) hmem) ⟨?_, ?_⟩, fun t => rfl⟩
  · intro a b h
    exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField_injective M w
      (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    obtain ⟨t, ht⟩ := (Desingularization.SemistableReduction.SchemeModels.AffineCharts.mem_stalkSubalgebra M).1 hy
    exact ⟨t, Subtype.ext ht⟩

theorem isMonomialAt_of_snc_of_principal (hSR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (w : W) (J : W.IdealSheafData) (P : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (M.stalkSubalgebra w))
    (hP : P (M.stalkSubalgebra w) = M.idealOfIdealSheaf J (M.stalkSubalgebra w)) (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings P (M.stalkSubalgebra w)) (hpr : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt P (M.stalkSubalgebra w)) : Desingularization.LogResolution.RegularSystemMonomials.IsMonomialAt W J w := by
  classical
  have hloc : IsLocalRing (M.stalkSubalgebra w) :=
    Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalRing_stalkSubalgebra M w
  obtain ⟨hreg, m, z, S, hz, hdim, hrad⟩ := (hSR K P (M.stalkSubalgebra w) hpt).1 hs
  have := hreg
  obtain ⟨φe, hφe⟩ := exists_stalkEquiv M w
  have : IsDomain (W.presheaf.stalk w) :=
    Function.Injective.isDomain (φe : W.presheaf.stalk w →+* M.stalkSubalgebra w) φe.injective
  obtain ⟨V, hwV, -⟩ := Desingularization.SemistableReduction.SchemeModels.AffineCharts.exists_affineOpen_mem_le
    (S := W) (U := ⊤) (x := w) trivial
  obtain ⟨X, hXdef⟩ : ∃ X : Set (M.stalkSubalgebra w),
      X = (fun a => φe ((W.presheaf.germ V.1 w hwV).hom a)) '' (J.ideal V : Set Γ(W, V.1)) := ⟨_, rfl⟩
  have hPR : P (M.stalkSubalgebra w) =
      _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra w) (Subtype.val '' X) := by
    rw [hP, Desingularization.SemistableReduction.SchemeModels.AffineCharts.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image
      M J V w hwV, hXdef, Set.image_image]
    congr 1
    refine Set.image_congr fun a _ => ?_
    rw [hφe]
    exact (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField_germ M V.1 w hwV a).symm
  obtain ⟨g, hg⟩ := hpr
  have hgmem : g ∈ _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra w) {g} :=
    Submodule.subset_span (Set.mem_singleton g)
  rw [← hg, hPR, mem_spanIn_image_iff] at hgmem
  obtain ⟨g0, -, rfl⟩ := hgmem
  rw [hg, rad_spanIn] at hrad
  have hX : Ideal.span X = Ideal.span {g0} := by
    ext x
    rw [mem_ideal_span_iff_mem_spanIn, mem_ideal_span_iff_mem_spanIn, ← hPR, hg, Set.image_singleton]
  have hrad' : (Ideal.span {g0}).radical = (Ideal.span {∏ i ∈ S, z i}).radical := by
    ext x
    rw [mem_radical_span_singleton_iff, mem_radical_span_singleton_iff, hrad]
  have hg0ne : g0 ≠ 0 := by
    intro h0
    have hmem : (∏ i ∈ S, z i) ∈ (Ideal.span {∏ i ∈ S, z i}).radical :=
      Ideal.le_radical (Ideal.mem_span_singleton_self _)
    rw [← hrad', h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.radical_bot_of_isReduced, Ideal.mem_bot,
      Finset.prod_eq_zero_iff] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    exact regularSystem_ne_zero z hz hdim i hi
  obtain ⟨ex, c, hgc⟩ := exists_eq_unit_mul_prod_pow_of_radical_eq z hz hdim S g0 hg0ne hrad'
  have hspan' : Ideal.span ((W.presheaf.germ V.1 w hwV).hom '' (J.ideal V : Set Γ(W, V.1))) =
      Ideal.span {φe.symm g0} := by
    have h := congrArg (Ideal.map φe.symm) hX
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, hXdef, Set.image_image] at h
    simpa only [RingEquiv.symm_apply_apply] using h
  obtain ⟨U, hU, f, hJU, hfg⟩ := exists_affineOpen_ideal_eq_span_singleton J w V hwV (φe.symm g0) hspan'
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hfg
  have h1 : φe.symm g0 = φe.symm ↑c * ∏ i, φe.symm (z i) ^ ex i := by
    rw [hgc, map_mul, map_prod]
    simp only [map_pow]
  have hunit : IsUnit (φe.symm ↑c * ↑u⁻¹) := (c.isUnit.map φe.symm).mul u⁻¹.isUnit
  have hinv : (↑u : W.presheaf.stalk w) * ↑u⁻¹ = 1 := u.mul_inv
  unfold IsMonomialAt
  refine ⟨IsRegularLocalRing.of_ringEquiv φe.symm, m, fun i => φe.symm (z i), ex, U, hU, f, ?_, ?_, hJU,
    hunit.unit, ?_⟩
  · show Ideal.span (Set.range (φe.symm ∘ z)) = _
    rw [Set.range_comp, ← Ideal.map_span, hz, IsLocalRing.map_ringEquiv_maximalIdeal]
  · exact (ringKrullDim_eq_of_ringEquiv φe).trans hdim
  · rw [IsUnit.unit_spec]
    beta_reduce
    linear_combination (-((W.presheaf.germ U.1 w hU).hom f)) * hinv + (↑u⁻¹ : W.presheaf.stalk w) * hu +
      (↑u⁻¹ : W.presheaf.stalk w) * h1

end Desingularization.LogResolution.RegularSystemMonomials

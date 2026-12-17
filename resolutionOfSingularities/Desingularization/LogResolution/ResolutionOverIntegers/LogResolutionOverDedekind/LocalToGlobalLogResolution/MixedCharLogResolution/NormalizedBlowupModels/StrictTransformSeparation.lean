import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SeparatingBlowupPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLift
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem strictTransform_comp_subset_preimage : StrictTransformCompSubsetPreimage.{u} := by
  intro X X₁ W b c Z D
  have hcl : IsClosed (c.base ⁻¹' (strictTransform b Z D : Set X₁)) :=
    (strictTransform b Z D).2.preimage c.continuous
  refine closure_minimal ?_ hcl
  intro w hw
  exact subset_closure (s := b.base ⁻¹' (D \ Z)) (by simpa using hw)

namespace SeparationSupport

theorem not_mem_basicOpen_of_mem_support_sup_eq_span {W : Scheme.{u}} (K K' : W.IdealSheafData) (U : W.affineOpens) (g r : Γ(W, U.1))
    (hg : (K ⊔ K').ideal U = Ideal.span {g}) (hr : g * r ∈ K.ideal U) (y : W) (hy : y ∈ K.support) (hy' : y ∉ K'.support) :
    y ∉ W.basicOpen r := by
  intro hyr
  have hyU : y ∈ U.1 := W.basicOpen_le r hyr
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, Scheme.mem_zeroLocus_iff] at hy hy'
  push Not at hy'
  obtain ⟨f', hf', hyf'⟩ := hy'
  have h1 : f' ∈ Ideal.span {g} := by
    rw [← hg, Scheme.IdealSheafData.ideal_sup]
    exact Ideal.mem_sup_right hf'
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp h1
  rw [Scheme.basicOpen_mul] at hyf'
  refine hy _ hr ?_
  rw [Scheme.basicOpen_mul]
  exact ⟨hyf'.2, hyr⟩

end SeparationSupport

theorem strictTransforms_disjoint_of_blowup : StrictTransformsDisjointOfBlowup.{u} := by
  intro X W _ _ b Q₀ C C' Z hb hZ
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hw'⟩
  set K := (Scheme.IdealSheafData.vanishingIdeal C).comap b with hK
  set K' := (Scheme.IdealSheafData.vanishingIdeal C').comap b with hK'
  have hec : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K ⊔ K') := by
    have h := hb.1
    rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_sup] at h
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul h
  have hsK : ∀ y : W, y ∈ K.support ↔ b.base y ∈ C := by
    intro y
    rw [hK, Scheme.IdealSheafData.support_comap]
    show b.base y ∈ ((Scheme.IdealSheafData.vanishingIdeal C).support : Set X) ↔ _
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hsK' : ∀ y : W, y ∈ K'.support ↔ b.base y ∈ C' := by
    intro y
    rw [hK', Scheme.IdealSheafData.support_comap]
    show b.base y ∈ ((Scheme.IdealSheafData.vanishingIdeal C').support : Set X) ↔ _
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨U, g, hwU, hgn, hg⟩ := hec w
  have hgm : g ∈ K.ideal U ⊔ K'.ideal U := by
    have : g ∈ (K ⊔ K').ideal U := by rw [hg]; exact Ideal.mem_span_singleton_self g
    simpa [Scheme.IdealSheafData.ideal_sup] using this
  obtain ⟨x, hx, x', hx', hxx⟩ := Submodule.mem_sup.mp hgm
  have hle : K.ideal U ≤ Ideal.span {g} := by
    rw [← hg, Scheme.IdealSheafData.ideal_sup]; exact le_sup_left
  have hle' : K'.ideal U ≤ Ideal.span {g} := by
    rw [← hg, Scheme.IdealSheafData.ideal_sup]; exact le_sup_right
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hle hx)
  obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.mp (hle' hx')
  have h1 : r + r' = 1 := by
    have h2 : (r + r' - 1) * g = 0 := by linear_combination hxx
    have h3 := (mem_nonZeroDivisors_iff_right.mp hgn) _ h2
    linear_combination h3
  have hg' : (K' ⊔ K).ideal U = Ideal.span {g} := by rw [sup_comm]; exact hg
  have hd : Disjoint ((W.basicOpen r : W.Opens) : Set W) (b.base ⁻¹' ((C : Set X) \ Z)) := by
    rw [Set.disjoint_left]
    intro y hyr hy
    refine SeparationSupport.not_mem_basicOpen_of_mem_support_sup_eq_span K K' U g r hg (by rw [mul_comm]; exact hx) y ((hsK y).mpr hy.1) ?_ hyr
    intro hc
    exact hy.2 (hZ ⟨hy.1, (hsK' y).mp hc⟩)
  have hd' : Disjoint ((W.basicOpen r' : W.Opens) : Set W) (b.base ⁻¹' ((C' : Set X) \ Z)) := by
    rw [Set.disjoint_left]
    intro y hyr hy
    refine SeparationSupport.not_mem_basicOpen_of_mem_support_sup_eq_span K' K U g r' hg' (by rw [mul_comm]; exact hx') y ((hsK' y).mpr hy.1) ?_ hyr
    intro hc
    exact hy.2 (hZ ⟨(hsK y).mp hc, hy.1⟩)
  have hn : w ∉ W.basicOpen r := fun h =>
    Set.disjoint_left.mp (hd.closure_right (W.basicOpen r).isOpen) h hw
  have hn' : w ∉ W.basicOpen r' := fun h =>
    Set.disjoint_left.mp (hd'.closure_right (W.basicOpen r').isOpen) h hw'
  rw [W.mem_basicOpen _ w hwU] at hn hn'
  have h4 : (W.presheaf.germ U.1 w hwU).hom r + (W.presheaf.germ U.1 w hwU).hom r' = 1 := by
    rw [← map_add, h1, map_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h4 with h | h
  · exact hn h
  · exact hn' h

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

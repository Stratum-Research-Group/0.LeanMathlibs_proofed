import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace LogRegularFrames
variable {S : Scheme.{u}}

theorem natCast_mem_vanishingIdeal (n : ℕ) (Z : Closeds S) (hZ : (Z : Set S) ⊆ natCastZeroLocus S n)
    (U : S.affineOpens) : (n : Γ(S, U)) ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  by_contra hn
  have hq' : q ∈ PrimeSpectrum.basicOpen (n : Γ(S, U)) := hn
  rw [← U.2.fromSpec_preimage_basicOpen] at hq'
  have h3 : U.2.fromSpec q ∈ S.basicOpen (n : Γ(S, U)) := hq'
  have e : (n : Γ(S, U)) = (S.presheaf.map (homOfLE le_top : (U : S.Opens) ⟶ ⊤).op).hom (n : Γ(S, ⊤)) := by
    rw [map_natCast]
  rw [e, Scheme.basicOpen_res] at h3
  have h1 := hZ hq
  rw [natCastZeroLocus, Scheme.mem_zeroLocus_iff] at h1
  exact h1 _ rfl h3.2

variable [IsIntegral S] {k K : Type u} [CommRing k] [Field K] [Algebra k K] (M : FunctionFieldModel S k K)

theorem functionFieldHom_germ_natCast (n : ℕ) (x : S) (U : S.Opens) (hx : x ∈ U) :
    M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom (n : Γ(S, U)))) = (n : K) := by
  simp only [map_natCast]

theorem exists_affineOpens_mem (x : S) : ∃ U : S.affineOpens, x ∈ (U : S.Opens) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem natCast_mem_closedSubsetIdeal (n : ℕ) (Z : Closeds S) (hZ : (Z : Set S) ⊆ natCastZeroLocus S n) (x : S) :
    (n : K) ∈ M.closedSubsetIdeal Z (M.point x) := by
  obtain ⟨U, hxU⟩ := exists_affineOpens_mem x
  refine ⟨x, rfl, Submodule.subset_span ?_⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨U, hxU, (n : Γ(S, U)), natCast_mem_vanishingIdeal n Z hZ U, functionFieldHom_germ_natCast M n x U hxU⟩

noncomputable def maximalIdealImage (x : S) : Submodule (M.point x) K where
  carrier := IdealSheaves.ValuativeSeparation.stalkToField M x '' (IsLocalRing.maximalIdeal (S.presheaf.stalk x) : Set _)
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  smul_mem' := by
    rintro ⟨r, hr⟩ _ ⟨a, ha, rfl⟩
    have hr' : r ∈ Set.range (IdealSheaves.ValuativeSeparation.stalkToField M x) := by rw [← IdealSheaves.ValuativeSeparation.coe_point_eq_range_stalkToField]; exact hr
    obtain ⟨s, rfl⟩ := hr'
    refine ⟨s * a, Ideal.mul_mem_left _ s ha, ?_⟩
    rw [map_mul]; rfl

theorem not_mem_support_of_one_mem_idealOfSheaf (I : S.IdealSheafData) (x : S) (h1 : (1 : K) ∈ M.idealOfSheaf I (M.point x)) :
    x ∉ I.support := by
  intro hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := IdealSheaves.point_injective M hx'
  have hle : Submodule.span (M.point x') (⋃ U : S.affineOpens, ⋃ h : x' ∈ (U : S.Opens),
      (fun a => M.φ ((stalkToFunctionField x').hom ((S.presheaf.germ (U : S.Opens) x' h).hom a))) '' (I.ideal U : Set Γ(S, U)))
      ≤ maximalIdealImage M x' := by
    rw [Submodule.span_le]
    intro f hf
    simp only [Set.mem_iUnion, Set.mem_image] at hf
    obtain ⟨U, hxU, a, ha, rfl⟩ := hf
    refine ⟨(S.presheaf.germ (U : S.Opens) x' hxU).hom a, ?_, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen]
    exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha
  obtain ⟨m, hm, hm1⟩ := hle h1
  have hm' : m = 1 := IdealSheaves.ValuativeSeparation.stalkToField_injective M x' (hm1.trans (map_one _).symm)
  rw [hm'] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal (S.presheaf.stalk x')).ne_top ((Ideal.eq_top_iff_one _).2 hm)

end LogRegularFrames

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

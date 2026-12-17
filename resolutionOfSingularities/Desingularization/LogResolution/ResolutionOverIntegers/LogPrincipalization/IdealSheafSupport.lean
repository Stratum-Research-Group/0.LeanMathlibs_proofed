import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace RadicalSpan
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def germGenerators (I : S.IdealSheafData) (x : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_germGenerators {I : S.IdealSheafData} {x : S} (U : S.affineOpens) (hxU : x ∈ (U : S.Opens)) {a : Γ(S, U)}
    (ha : a ∈ I.ideal U) : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hxU).hom a)) ∈ germGenerators M I x := by
  simp only [germGenerators, Set.mem_iUnion, Set.mem_image]
  exact ⟨U, hxU, a, ha, rfl⟩

def radicalSpan (R : Subalgebra k K) (T : Set K) : Submodule R K :=
  Submodule.map (Algebra.linearMap R K)
    (Ideal.radical (Submodule.comap (Algebra.linearMap R K) (Submodule.span R T)))

theorem mem_radicalSpan {R : Subalgebra k K} {T : Set K} {f : K} : f ∈ radicalSpan R T ↔ f ∈ radicalIn R T := by
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩
    refine ⟨r.2, n, ?_⟩
    have h2 : (Algebra.linearMap R K) (r ^ n) ∈ Submodule.span R T := hn
    rw [Algebra.linearMap_apply, map_pow] at h2
    show (Algebra.linearMap R K) r ^ n ∈ Submodule.span R T
    rw [Algebra.linearMap_apply]
    exact h2
  · rintro ⟨hf, n, hn⟩
    refine ⟨⟨f, hf⟩, ⟨n, ?_⟩, rfl⟩
    show (Algebra.linearMap R K) (⟨f, hf⟩ ^ n) ∈ Submodule.span R T
    have h3 : f ^ n ∈ Submodule.span R T := hn
    simpa using h3

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {G T : Set K} (h : G ⊆ radicalIn R T) : spanIn R G ⊆ radicalIn R T := by
  intro f hf
  have h' : Submodule.span R G ≤ radicalSpan R T := Submodule.span_le.mpr fun g hg => mem_radicalSpan.mpr (h hg)
  exact mem_radicalSpan.mp (h' hf)

end RadicalSpan
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.RadicalSpan

theorem isCosupportedInOfSupportSubset (k : Type u) [CommRing k] : IsCosupportedInOfSupportSubset k := by
  intro K _ _ S _ M I Z hIZ R hR f hf
  obtain ⟨x, hx, hf⟩ := hf
  subst hx
  refine spanIn_subset_radicalIn ?_ hf
  intro g hg
  simp only [Set.mem_iUnion, Set.mem_image] at hg
  obtain ⟨U, hxU, a, ha, rfl⟩ := hg
  have hle : Scheme.IdealSheafData.vanishingIdeal Z ≤ I.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono (show I.support ≤ Z from hIZ)
  have ha' : a ∈ (I.ideal U).radical := by
    have := (Scheme.IdealSheafData.le_def.mp hle U) ha
    simpa using this
  obtain ⟨n, hn⟩ := ha'
  refine ⟨Algebra.subset_adjoin ⟨_, rfl⟩, n, ?_⟩
  apply Submodule.subset_span
  refine ⟨x, rfl, Submodule.subset_span ?_⟩
  have := mem_germGenerators M U hxU hn
  simp only [map_pow] at this
  exact this

theorem support_subset_of_isCosupportedIn (k : Type u) [CommRing k] : SupportSubsetOfIsCosupportedIn k := by
  intro K _ _ S _ M I Z h x hxI
  by_contra hxZ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V : S.affineOpens := ⟨U, hU⟩
  have hxV : x ∈ (V : S.Opens) := hxU
  have hnot : x ∉ (Scheme.IdealSheafData.vanishingIdeal Z).support := by
    intro hh; apply hxZ
    have : x ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set S) := hh
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hxV, Scheme.mem_zeroLocus_iff] at hnot
  push Not at hnot
  obtain ⟨a, ha, hxa⟩ := hnot
  have hunit : IsUnit ((S.presheaf.germ (V : S.Opens) x hxV).hom a) := (Scheme.mem_basicOpen _ _ _ hxV).mp hxa
  have huU : IsUnit (AffineCharts.stalkEquivPoint M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a)) :=
    (isUnit_map_iff (AffineCharts.stalkEquivPoint M x) _).mpr hunit
  obtain ⟨w, hw⟩ := huU.exists_left_inv
  have huK : ((AffineCharts.stalkEquivPoint M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a) : M.point x) : K) =
      M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom a)) := rfl
  have h1 : ((AffineCharts.stalkEquivPoint M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a) : M.point x) : K) ∈
      pullback M.pointSpace (M.closedSubsetIdeal Z) (M.point x) := by
    apply Submodule.subset_span
    refine ⟨M.point x, ⟨x, rfl⟩, LocalPoints.dominates_refl _, x, rfl, Submodule.subset_span ?_⟩
    rw [huK]; exact mem_germGenerators M V hxV ha
  obtain ⟨-, n, hn⟩ := h (M.point x) ⟨x, rfl⟩ h1
  have hsub : M.idealOfSheaf I (M.point x) ⊆ spanIn (M.point x) (germGenerators M I x) := by
    rintro f ⟨x', hx', hf⟩
    obtain rfl := point_injective M hx'
    exact hf
  have hle : Submodule.span (M.point x) (M.idealOfSheaf I (M.point x)) ≤ Submodule.span (M.point x) (germGenerators M I x) :=
    Submodule.span_le.mpr hsub
  have h2 : (1 : K) ∈ spanIn (M.point x) (germGenerators M I x) := by
    have h3 := Submodule.smul_mem (Submodule.span (M.point x) (germGenerators M I x)) (w ^ n) (hle hn)
    have e2 : (w ^ n * (AffineCharts.stalkEquivPoint M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a)) ^ n : M.point x) = 1 := by
      rw [← mul_pow, hw, one_pow]
    have e : (w ^ n) • (((AffineCharts.stalkEquivPoint M x ((S.presheaf.germ (V : S.Opens) x hxV).hom a) : M.point x) : K) ^ n)
        = 1 := by
      rw [Algebra.smul_def, ← SubmonoidClass.coe_pow]
      have := congrArg (fun z : M.point x => (z : K)) e2
      simpa using this
    rw [e] at h3
    exact h3
  exact notMemSupportOfOneMemIdeal_of_dominatesUniquePoint k (valuationRingDominatesUniquePoint k) K S M I x ⟨x, rfl, h2⟩ hxI
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves

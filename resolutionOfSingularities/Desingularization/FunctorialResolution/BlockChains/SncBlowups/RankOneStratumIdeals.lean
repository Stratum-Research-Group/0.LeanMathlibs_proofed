import Desingularization.SemistableReduction.SncBlowups.RankOneStratumIdeals
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.RankOneStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_closureIdeal_eq_span_monomialBase_of_rank_one (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) {ζ : Subalgebra k A.K}
    (hζ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1) (hRζ : R ≤ ζ) : ∃ i, closureIdeal ζ R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)} := by
  classical
  obtain ⟨hζX, -, Cz, hsncz, hcz, hrz⟩ := hζ
  have hζR : ζ ∈ Desingularization.LogRegularModels.spec R := (hV.gen A.F.var hR).2 ⟨hζX, hRζ⟩
  have hζl : IsLocalSubalgebra ζ := (hB.spec_iff.1 hζR).1
  have hζE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hζX
  have hRE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR
  have hp : (∏ i, (C.e i : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hR hζR C hsnc hζl le_rfl).2 (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.boundaryIdeal_subset_nonUnits hB hV hI hS A hζX Cz hsncz ⟨0, by omega⟩)
  obtain ⟨i, hi⟩ := exists_mem_nonUnits_of_prod_mem _ (fun i => hRζ (monomialBase_mem hS C hRE hsnc i)) hp
  obtain ⟨Z, hZ, hcl, -, -⟩ := exists_face_mem_spec hS C hRE hsnc {i}
  have hclZ : closureIdeal Z R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)} := by rw [hcl]; simp
  have hRZ : R ≤ Z := (hB.spec_iff.1 hZ).2.1
  have hZl : IsLocalSubalgebra Z := (hB.spec_iff.1 hZ).1
  have hζZ : ζ ≤ Z := le_of_forall_mem_nonUnits hB hζR hZ fun x hx hn => by
    have : x ∈ closureIdeal Z R := (mem_closureIdeal_iff hRZ).2 ⟨hx, hn⟩
    rw [hclZ] at this
    exact mem_nonUnits_of_mem_spanIn_singleton hB hζl hRζ this hi
  have heZ : (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits Z := by
    have : (C.e i : A.K) ∈ closureIdeal Z R := by rw [hclZ]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff hRZ).1 this).2
  have hpZ := prod_mem_nonUnits (fun j => (C.e j : A.K)) (fun j => hRZ (monomialBase_mem hS C hRE hsnc j)) i heZ
  have hπZ := (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hR hζR C hsnc hZl hζZ).1 hpZ
  have hpz := (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hζX (hB.self hζl) Cz hsncz hZl hζZ).2 hπZ
  obtain ⟨j, hj⟩ := exists_mem_nonUnits_of_prod_mem _ (fun j => hζZ (monomialBase_mem hS Cz hζE hsncz j)) hpz
  have hdom : Desingularization.LogRegularModels.Dominates Z ζ := by
    refine ⟨hζZ, ?_⟩
    rw [nonUnits_eq_spanIn_of_numFreeParams_eq_zero hS Cz hζE hsncz hcz]
    refine (spanIn_subset_nonUnits_iff hB hZl hζZ).2 ?_
    rintro _ ⟨j', rfl⟩
    have : j' = j := Fin.ext (by omega)
    subst this; exact hj
  have := eq_of_mem_spec_of_dominates hB hζl (hB.mid hZ hRζ hζZ) hdom
  exact ⟨i, by rw [← this]; exact hclZ⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isStable_boundaryIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : A.IsStable A.F.π := by
  refine ⟨⟨A.F.idl, A.F.πinv, fun R hR => ?_⟩, fun m hm R hR p hp f hf => ?_⟩
  · rw [hI.pull_self A.F.var A.F.idl hR]
    intro t ht
    exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.apply_subset_of_isCoherentIdeal hV hI A A.F.idl hR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
  · have := A.c.πst m hm R hR p hp
    rw [hI.pull_self A.F.var A.F.idl hR] at this
    exact this f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.radical_boundaryIdeal_eq_nonUnits_of_rank_one (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {ζ : Subalgebra k A.K} (hζ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1) : Desingularization.LogRegularModels.radical ζ (A.F.π ζ) = Desingularization.LogRegularModels.nonUnits ζ := by
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := hζ
  have hE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hζX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  have i0 : Fin C.r := ⟨0, by omega⟩
  ext f; constructor
  · rintro ⟨hf, n, hn⟩
    exact mem_nonUnits_of_pow_mem hf (spanIn_subset_nonUnits hB hl (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.boundaryIdeal_subset_nonUnits hB hV hI hS A hζX C hsnc i0) hn)
  · intro hf
    rw [(hS.mem C hE hsnc).2.2.2.2]
    rw [nonUnits_eq_spanIn_of_numFreeParams_eq_zero hS C hE hsnc hc] at hf
    have hp : (∏ i, (C.e i : A.K)) = C.e i0 := by
      rw [Finset.prod_eq_single i0]
      · intro b _ hb; exact absurd (Fin.ext (by omega)) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨(spanIn_subset_nonUnits hB hl (by rintro _ ⟨i, rfl⟩; exact (hS.mem C hE hsnc).1 i) hf).1, 1, ?_⟩
    rw [pow_one, hp]
    refine (Submodule.span_mono ?_) hf
    rintro _ ⟨i, rfl⟩
    have : i = i0 := Fin.ext (by omega)
    subst this; rfl

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isStable_closureIdeal_of_rank_one (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {ζ : Subalgebra k A.K} (hζ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1) : A.IsStable (closureIdeal ζ) := by
  obtain ⟨-, s2, -, -, -, -, -, s8, s9, -⟩ := hSt A
  have hζX := hζ.1
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hζX)
  have hsst := s8 ζ hζX (radicalIdeal A.F.π) (s2 _ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isStable_boundaryIdeal hV hI A)).2.2 (fun f hf => hf.1) (by
    show Desingularization.LogRegularModels.radical ζ (Desingularization.LogRegularModels.radical ζ (A.F.π ζ)) = Desingularization.LogRegularModels.nonUnits ζ
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.radical_boundaryIdeal_eq_nonUnits_of_rank_one hB hV hI hS A hζ, radical_nonUnits hB hl])
  refine s9 ζ hζX hsst fun h1 => ?_
  obtain ⟨-, -, C, hsnc, -, hr⟩ := hζ
  exact (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.boundaryIdeal_subset_nonUnits hB hV hI hS A hζX C hsnc ⟨0, by omega⟩ h1).2 (isUnitIn_one ζ)
end
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties

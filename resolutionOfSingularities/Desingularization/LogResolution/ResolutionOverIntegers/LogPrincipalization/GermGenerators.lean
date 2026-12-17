import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominationSpanIn
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace GermGenerators
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def germGenerators (I : S.IdealSheafData) (x : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem germGenerators_subset_point (I : S.IdealSheafData) (x : S) : germGenerators M I x ⊆ M.point x := by
  intro f hf
  simp only [germGenerators, Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hU, a, _, rfl⟩ := hf
  exact Algebra.subset_adjoin ⟨_, rfl⟩

theorem eq_of_point_eq (hPL : PointIsLocal k) (hDU : DominatesUniquePoint k) {x y : S} (h : M.point x = M.point y) : x = y :=
  hDU K S M (M.point x) x y (hPL K S M x) (dominates_refl _) (by rw [← h]; exact dominates_refl _)

theorem idealOfSheaf_point_eq_spanIn_germGenerators (hinj : ∀ x y : S, M.point x = M.point y → x = y) (I : S.IdealSheafData) (x : S) :
    M.idealOfSheaf I (M.point x) = spanIn (M.point x) (germGenerators M I x) := by
  ext f
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := hinj _ _ hy
    exact hf
  · intro hf
    exact ⟨x, rfl, hf⟩

theorem one_mem_idealOfSheaf_of_not_mem_support {I : S.IdealSheafData} {x : S} (hx : x ∉ I.support) :
    (1 : K) ∈ M.idealOfSheaf I (M.point x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hz : x ∉ S.zeroLocus (U := U) (I.ideal ⟨U, hU⟩) := fun h =>
    hx ((I.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU).mpr h)
  rw [Scheme.zeroLocus_def] at hz
  simp only [Set.mem_iInter, not_forall] at hz
  obtain ⟨a, ha, hxa⟩ := hz
  have hu : IsUnit ((S.presheaf.germ U x hxU).hom a) :=
    (S.mem_basicOpen a x hxU).mp (by simpa using hxa)
  refine ⟨x, rfl, ?_⟩
  show (1 : K) ∈ spanIn (M.point x) (germGenerators M I x)
  have hg : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ U x hxU).hom a)) ∈ germGenerators M I x :=
    Set.mem_iUnion.mpr ⟨⟨U, hU⟩, Set.mem_iUnion.mpr ⟨hxU, ⟨a, ha, rfl⟩⟩⟩
  have hinv : M.φ ((stalkToFunctionField x).hom (↑hu.unit⁻¹)) ∈ M.point x := Algebra.subset_adjoin ⟨_, rfl⟩
  have e : (1 : K) = (⟨_, hinv⟩ : M.point x) • M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ U x hxU).hom a)) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    rw [← map_mul, ← map_mul, hu.val_inv_mul, map_one, map_one]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

end GermGenerators
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels

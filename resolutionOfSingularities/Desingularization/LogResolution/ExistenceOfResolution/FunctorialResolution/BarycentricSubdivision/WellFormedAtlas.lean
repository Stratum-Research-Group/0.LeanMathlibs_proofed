import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCones
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.WellFormedAtlas
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

open Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_decomposition_eq (b : Submonoid M → (M →* Multiplicative ℕ)) (hU : ∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p)
    {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (t : ℕ → ℚ) (ht : t ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).dualLattice ∩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).positiveOrthant)
    (hpos : ∀ j ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).support, 0 < t j) : ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u = (s, t) := by
  set g : M → ℚ := fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).support (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m j : ℤ) : ℚ)) t with hg
  have hz : ∀ m, ∃ z : ℤ, g m = z := fun m => ht.1.2 _ (AddSubgroup.subset_closure ⟨m, rfl⟩)
  choose z hz using hz
  have hg0 : ∀ m, 0 ≤ g m := fun m => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by show (0:ℚ) ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m j : ℤ) : ℚ); exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_nonneg b s m j) (ht.2.2 j)
  have hgmul : ∀ m n, g (m * n) = g m + g n := by
    intro m n; simp only [hg]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_add _ _ _ _
  have hg1 : g 1 = 0 := by simp only [hg]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_one]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]
  have hz0 : ∀ m, 0 ≤ z m := fun m => by have := hg0 m; rw [hz m] at this; exact_mod_cast this
  have hzmul : ∀ m n, z (m * n) = z m + z n := fun m n => by
    have := hgmul m n; rw [hz, hz, hz] at this; exact_mod_cast this
  have hz1 : z 1 = 0 := by have := hg1; rw [hz] at this; exact_mod_cast this
  let u : M →* Multiplicative ℕ :=
    { toFun := fun m => Multiplicative.ofAdd (z m).toNat
      map_one' := by simp only [hz1]; rfl
      map_mul' := fun m n => by
        simp only [hzmul, Int.toNat_add (hz0 m) (hz0 n), ofAdd_add] }
  have hval : ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = g m := fun m => by
    show (((z m).toNat : ℕ) : ℚ) = g m
    rw [hz m]; exact_mod_cast Int.toNat_of_nonneg (hz0 m)
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u (s, t) := ⟨hs, ht.2, hpos, fun m => hval m⟩
  exact ⟨u, (hU u).unique (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition b u (hU u).exists) hD⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_well_formed : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasWellFormed.{u} := by
  intro M _ hM b hb hU
  have hFG : Monoid.FG M := hM.2.2.1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains_finite hFG, fun s hs => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_valid hFG b hb hs, rfl⟩, fun s hs s' h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_sub_face hFG b hs h,
    fun s _ m j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_nonneg b s m j, ?_, ?_, ?_, ?_⟩
  · intro s hs j hj
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hj
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_pos hFG (hs.1 F hF).1 (hs.1 F hF).2
  · intro u
    have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition b u (hU u).exists
    exact ⟨hD.1, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficients_mem_lattice b u hD, hD.2.1⟩, hD.2.2.1, hD.2.2.2⟩
  · intro u s t hs ht hpos heq
    exact (hU u).unique (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition b u (hU u).exists) ⟨hs, ht, hpos, heq⟩
  · intro s hs t ht hpos
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_decomposition_eq b hU hs t ht hpos

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.WellFormedAtlas

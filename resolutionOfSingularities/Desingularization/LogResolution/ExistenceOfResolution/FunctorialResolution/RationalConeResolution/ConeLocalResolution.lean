import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Faces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveRescaling
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveVectors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.SubdivisionMeasure
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.ConeLocalResolution
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_compatibleResolution_of_cellularPiecewiseLinear {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} (hc : c.IsAdmissible) {g : (ℕ → ℚ) → ℚ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCellularPiecewiseLinear c g) :
    ∃ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g P := by
  obtain ⟨hnn, F, hF, hg, hcell⟩ := h
  have hκex : ∀ r : ℕ → ℚ, ∃ k : ℕ, r ∈ c.dualLattice → r ∈ c.positiveOrthant → r ≠ 0 → 0 < k ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c (((k : ℚ))⁻¹ • r) := by
    intro r
    by_cases hr : r ∈ c.dualLattice ∧ r ∈ c.positiveOrthant ∧ r ≠ 0
    · obtain ⟨k, hk, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_isPrimitive_inv_smul hc hr.1 hr.2.1 hr.2.2
      exact ⟨k, fun _ _ _ => ⟨hk, hp⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hr⟩
  choose κ hκ using hκex
  choose! Rf hRf using hcell
  have hne0 : ∀ R : Finset (ℕ → ℚ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R → ∀ r ∈ R, r ≠ 0 := fun R hcR r hr =>
    hcR.2.2.ne_zero (⟨r, hr⟩ : R)
  have hk : ∀ l ∈ F, ∀ r ∈ Rf l, 0 < κ r ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ r) := fun l hl r hr =>
    hκ r (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_lattice_of_isCell (hRf l hl).1 r hr) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell (hRf l hl).1 r hr) (hne0 _ (hRf l hl).1 r hr)
  have hinj : ∀ l ∈ F, Set.InjOn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) (Rf l) := fun l hl =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale_injOn (hRf l hl).1.2.2 (fun r hr => (hk l hl r hr).1)
  set Nm : (ℕ → ℚ) → Finset (ℕ → ℚ) := fun l => (Rf l).image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ)
  have hcellN : ∀ l ∈ F, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c (Nm l) := fun l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isLatticeCell_image_primitiveRescale (hRf l hl).1 (hk l hl)
  have hdom : ∀ l ∈ F, ∀ t, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (Nm l) ↔ t ∈ c.positiveOrthant ∧ g t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t := by
    intro l hl t
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_image_primitiveRescale (hinj l hl) (fun r hr => (hk l hl r hr).1), ← (hRf l hl).2.1]
    rfl
  have hprim : ∀ l ∈ F, ∀ x ∈ Nm l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c x := fun l hl x hx => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact (hk l hl r hr).2
  have hgle : ∀ t ∈ c.positiveOrthant, ∀ l ∈ F, g t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t := fun t ht l hl => by
    rw [hg t ht]; exact Finset.inf'_le _ hl
  refine ⟨F.image (fun l => (l, Nm l)), ⟨hF.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    exact hcellN l hl
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.faces_generateLatticePoints_image_primitiveRescale (hRf l hl).1 (hk l hl) (hRf l hl).2.2
  · intro p hp r hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hrP, hgr⟩ := (hdom l hl r).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_self hr)
    rw [← hgr]
    exact hnn r hrP
  · intro t ht
    obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t)
    exact ⟨(l, Nm l), Finset.mem_image_of_mem _ hl, (hdom l hl t).mpr ⟨ht, by rw [hg t ht, heq]⟩⟩
  · intro p hp q hq r hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hrP, hgr⟩ := (hdom l' hl' r).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_self hr)
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l' r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l r := by rw [← hgr]; exact hgle r hrP l hl
    refine ⟨hle, fun heq => ?_⟩
    have hrs : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (Nm l) := (hdom l hl r).mpr ⟨hrP, by rw [hgr, heq]⟩
    obtain ⟨cf, hcf, hsum⟩ := hrs
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_of_mem_face (hprim l hl) (hne0 _ (hcellN l hl)) (hprim l' hl') (hcellN l' hl').2.2 hr
      (hne0 _ (hcellN l' hl') r hr) hcf hsum (fun s hs hpos => ?_)
    obtain ⟨hsP, hgs⟩ := (hdom l hl s).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_self hs)
    have hsle : ∀ x ∈ Nm l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l x ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l' x := fun x hx => by
      obtain ⟨hxP, hgx⟩ := (hdom l hl x).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_self hx)
      rw [← hgx]; exact hgle x hxP l' hl'
    have hnn' : ∀ x ∈ Nm l, 0 ≤ cf x * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l' x - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l x) := fun x hx =>
      mul_nonneg (hcf x hx) (sub_nonneg.mpr (hsle x hx))
    have h0 : ∑ x ∈ Nm l, cf x * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l' x - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l x) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul, ← hsum, heq, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0 s hs
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact (hdom l' hl' s).mpr ⟨hsP, by rw [hgs]; exact (sub_eq_zero.mp h1).symm⟩
  · intro t ht _
    rw [Finset.inf'_image, hg t ht]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.interior_unimodular_refinement : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.InteriorUnimodularRefinement := by
  intro c hc g hg
  obtain ⟨P, G⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_compatibleResolution_of_cellularPiecewiseLinear hc hg
  obtain ⟨P', G', hnb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_compatibleResolution_generatesLatticePoints hc G
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_resolution_of_goodSubdivision G' hnb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.cone_local_resolution : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.local_resolution_of_interior_refinement _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.interior_unimodular_refinement

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.ConeLocalResolution

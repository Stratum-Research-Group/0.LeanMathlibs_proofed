import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.ModelsOverCurve
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
namespace FiniteClosedComplementOfDimLeOne

theorem two_le_ringKrullDim_stalk_of_specializes {B : Scheme.{u}} {x y z : B} (hxy : x ⤳ y) (hyz : y ⤳ z) (h1 : x ≠ y) (h2 : y ≠ z) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (B.presheaf.stalk z) := by
  have hemb := (B.fromSpecStalk z).isEmbedding
  have hx : x ∈ Set.range (B.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]; exact hxy.trans hyz
  have hy : y ∈ Set.range (B.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]; exact hyz
  obtain ⟨x', rfl⟩ := hx
  obtain ⟨y', rfl⟩ := hy
  set z' : Spec (B.presheaf.stalk z) := IsLocalRing.closedPoint _
  have hz' : B.fromSpecStalk z z' = z := Scheme.fromSpecStalk_closedPoint
  have hyz' : B.fromSpecStalk z y' ⤳ B.fromSpecStalk z z' := by rw [hz']; exact hyz
  have h2' : B.fromSpecStalk z y' ≠ B.fromSpecStalk z z' := by rw [hz']; exact h2
  have a1 : @LT.lt (PrimeSpectrum (B.presheaf.stalk z)) _ x' y' := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr
      (hemb.isInducing.specializes_iff.mp hxy)) ?_
    rintro rfl; exact h1 rfl
  have a2 : @LT.lt (PrimeSpectrum (B.presheaf.stalk z)) _ y' z' := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr
      (hemb.isInducing.specializes_iff.mp hyz')) ?_
    rintro rfl; exact h2' rfl
  let p : LTSeries (PrimeSpectrum (B.presheaf.stalk z)) :=
    ((RelSeries.singleton _ x').snoc y' (by exact a1)).snoc z' (by exact a2)
  have hl : p.length = 2 := rfl
  have := Order.LTSeries.length_le_krullDim p
  rw [hl] at this
  exact_mod_cast this

end FiniteClosedComplementOfDimLeOne

theorem finiteClosedComplementOfDimLeOne : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteClosedComplementOfDimLeOne.{u} := by
  intro B _ _ hdim V hV
  have hη : genericPoint B ∈ V := by
    rw [← SetLike.mem_coe, (genericPoint_spec B).mem_open_set_iff V.isOpen]; simpa using hV
  have key : ∀ b : B, b ∉ V → IsClosed ({b} : Set B) := by
    intro b hb
    rw [← closure_subset_iff_isClosed]
    intro b' hb'
    rw [← specializes_iff_mem_closure] at hb'
    by_contra hne
    have h1 : genericPoint B ≠ b := fun e => hb (e ▸ hη)
    have h2 : b ≠ b' := fun e => hne (e ▸ rfl)
    have := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteClosedComplementOfDimLeOne.two_le_ringKrullDim_stalk_of_specializes ((genericPoint_spec B).specializes (Set.mem_univ b)) hb' h1 h2).trans
      (hdim b')
    exact (by norm_num : ¬ ((2 : WithBot ℕ∞) ≤ 1)) this
  refine ⟨?_, key⟩
  have hZ : IsClosed {b : B | b ∉ V} := V.isOpen.isClosed_compl
  obtain ⟨S, hSf, hScl, hSirr, hSeq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  rw [hSeq]
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨g, hg⟩ := QuasiSober.sober (hSirr t ht) (hScl t ht)
  have hgZ : g ∈ {b : B | b ∉ V} := by rw [hSeq]; exact ⟨t, ht, hg.mem⟩
  have e : t = {g} := by
    rw [← (show closure {g} = t from hg), (key g hgZ).closure_eq]
  rw [e]
  exact Set.finite_singleton g

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

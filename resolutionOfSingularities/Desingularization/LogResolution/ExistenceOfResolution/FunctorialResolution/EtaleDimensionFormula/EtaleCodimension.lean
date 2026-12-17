import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.GenericFibreHeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRingHeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.StalkDimensions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.EtaleCodimension
open AlgebraicGeometry CategoryTheory

universe u

section

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero (L : Type u) [Field L] (h : ((p : ℕ) : L) = 0) : Algebra (ZMod p) L :=
  @ZMod.algebra L _ p ((CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.codim_add_trdeg_eq_of_etale (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) [IsOpenImmersion e]
    (F : Scheme.{u}) (a : F ⟶ E.I.subscheme) [Etale a] (ζ : F) (hζ : ∀ y, y ⤳ ζ → y = ζ) :
    (((p : ℕ) : F.residueField ζ) = 0 → ∀ inst : Algebra (ZMod p) (F.residueField ζ),
        (E.c : Cardinal.{u}) + @Algebra.trdeg (ZMod p) _ _ _ inst = R + 2) ∧
    (((p : ℕ) : F.residueField ζ) ≠ 0 → (E.c : Cardinal.{u}) + Algebra.trdeg ℤ (F.residueField ζ) = R + 1) := by
  set y := a ζ
  set x := E.I.subschemeι y
  set w : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing.{u} p R)) := e x
  have hw : w.asIdeal.IsPrime := PrimeSpectrum.isPrime (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing.{u} p R) w
  have s1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_residueField_spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing.{u} p R)) w
  have s2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_of_isIso_residueFieldMap e x
  have s3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_of_stalkMap_surjective E.I.subschemeι y (E.I.subschemeι.stalkMap_surjective y)
  have s4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_of_etale a ζ
  have c1 := s1.natCast_eq_zero_iff p
  have c2 := s2.natCast_eq_zero_iff p
  have c3 := s3.natCast_eq_zero_iff p
  have c4 := s4.natCast_eq_zero_iff p
  have hx : x ∈ (E.I.support : Set E.EE) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
  have hmin : ∀ y' ∈ (E.I.support : Set E.EE), y' ⤳ x → y' = x := by
    intro y' hy' hsp
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy'
    obtain ⟨y'', rfl⟩ := hy'
    have h1 : y'' ⤳ y := (E.I.subschemeι.isClosedEmbedding.isInducing.specializes_iff).1 hsp
    obtain ⟨z', hz', hz'eq⟩ := (Flat.generalizingMap a) h1
    rw [hζ z' hz'] at hz'eq
    rw [← hz'eq]
  have hdim := E.pure x hx hmin
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.krullDim_stalk_eq_of_openImmersion e x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.krullDim_stalk_spec_eq_height _ w] at hdim
  obtain ⟨hP0, hP1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_add_trdeg_nodeRing p R w.asIdeal
  constructor
  · intro h0 inst
    have h4 := c4.2 h0
    have h3 := c3.2 h4
    have h2 := c2.2 h3
    have h1 := c1.2 h2
    obtain ⟨h, d, hh, hd, hs⟩ := hP0 h1
    have hcE : E.c = h := by
      rw [hh] at hdim
      exact_mod_cast hdim.symm
    have t1 := s1.trdeg_zmod_eq_of_any (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h2)
    have t2 := s2.trdeg_zmod_eq_of_any (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h3)
    have t3 := s3.trdeg_zmod_eq_of_any (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h3) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h4)
    have t4 := s4.trdeg_zmod_eq_of_any (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h4) inst
    rw [← t4, ← t3, ← t2, ← t1, hd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.zmodAlgebraOfNatCastEqZero p _ h1), hcE]
    exact_mod_cast hs
  · intro h0
    have h4 : ¬ ((p : ℕ) : E.I.subscheme.residueField y) = 0 := fun h => h0 (c4.1 h)
    have h1 : ((p : ℕ) : w.asIdeal.ResidueField) ≠ 0 := fun h => h4 (c3.1 (c2.1 (c1.1 h)))
    obtain ⟨h, d, hh, hd, hs⟩ := hP1 h1
    have hcE : E.c = h := by
      rw [hh] at hdim
      exact_mod_cast hdim.symm
    have T := s4.trdeg_int_eq.symm.trans (s3.trdeg_int_eq.symm.trans (s2.trdeg_int_eq.symm.trans
      (s1.trdeg_int_eq.symm.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_independent_of_algebra _ _ _).trans hd))))
    rw [T, hcE]
    exact_mod_cast hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.EtaleCodimension

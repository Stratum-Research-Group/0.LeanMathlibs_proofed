import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.FiniteLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isDominant_spec_algebraMap (C K : Type u) [CommRing C] [Field K] [Algebra C K]
    (hinj : Function.Injective (algebraMap C K)) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap C K))) := by
  rw [isDominant_iff]
  intro q
  let pt : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hs : Spec.map (CommRingCat.ofHom (algebraMap C K)) pt ⤳ q := by
    refine (PrimeSpectrum.le_iff_specializes (R := C) _ _).mp ?_
    show Ideal.comap _ (⊥ : Ideal K) ≤ _
    intro a ha
    have ha' : algebraMap C K a = 0 := ha
    rw [hinj.eq_iff' (map_zero _)] at ha'
    rw [ha']
    exact Ideal.zero_mem _
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self pt))
    (specializes_iff_mem_closure.mp hs)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isFractionRing_subalgebra (A : Type u) [CommRing A] [IsDomain A] (C : Subalgebra A (FractionRing A)) :
    IsFractionRing C (FractionRing A) := by
  refine IsFractionRing.of_field (R := C) (K := FractionRing A) fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨algebraMap A C a, algebraMap A C b, by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_good_open (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] :
    ∃ G : W.variety.X.Opens, IsIso ((R.tower W).p j ∣_ G) ∧ Dense (((R.tower W).p j ⁻¹ᵁ G : ((R.tower W).Y j).Opens) : Set ((R.tower W).Y j)) ∧
      IsSeparated ((R.tower W).p j) ∧
      ∀ (f : Spec (CommRingCat.of (FractionRing Γ(W.variety.X, ⊤))) ⟶ W.variety.X),
        f ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))) →
        Set.range ⇑f ⊆ G := by
  obtain ⟨G, hG, -, hall⟩ := R.tower_admissible W
  obtain ⟨-, -, -, hprop, -, hdense, hiso, -⟩ := hall j
  refine ⟨G, hiso, hdense, inferInstance, ?_⟩
  rintro f hf _ ⟨pt, rfl⟩
  rw [hG]
  intro hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨hcl, hnd⟩ := W.admissible.1.1 n
  have huniv : W.boundary n = Set.univ :=
    Set.eq_univ_of_forall fun x => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.generic_point_specializes f hf pt x).mem_closed hcl hn
  have hint : (f pt) ∈ interior (closure (W.boundary n)) := by
    rw [huniv, closure_univ, interior_univ]
    trivial
  rw [hnd] at hint
  exact hint

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras

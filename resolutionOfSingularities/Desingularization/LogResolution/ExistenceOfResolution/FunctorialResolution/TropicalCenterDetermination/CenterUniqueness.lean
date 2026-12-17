import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.CenterUniqueness
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.eq_of_mem_basicOpen_iff {X : Scheme.{u}} (U : X.affineOpens) {x y : X} (hx : x ∈ U.1) (hy : y ∈ U.1)
    (h : ∀ s : Γ(X, U.1), x ∈ X.basicOpen s ↔ y ∈ X.basicOpen s) : x = y := by
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  have key : ∀ a b : X, a ∈ U.1 → (∀ s : Γ(X, U.1), a ∈ X.basicOpen s → b ∈ X.basicOpen s) →
      ∀ O : Set X, IsOpen O → a ∈ O → b ∈ O := by
    intro a b ha hab O hO haO
    obtain ⟨s, hsO, has⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).exists_basicOpen_le (V := ⟨O, hO⟩) ⟨a, haO⟩ ha
    exact hsO (hab s has)
  intro O hO
  exact ⟨key x y hx (fun s => (h s).mp) O hO, key y x hy (fun s => (h s).mpr) O hO⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isDominant_spec_map_of_injective {R : Type u} [CommRing R] [IsDomain R] {K : Type u} [Field K] (f : R →+* K)
    (hf : Function.Injective f) : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
  refine ⟨fun q => ?_⟩
  have hg : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom f)).base := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    show Ideal.comap f ⊥ = ⊥
    exact Ideal.comap_bot_of_injective f hf
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) (specializes_iff_mem_closure.mp hg)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.spec_evaluation_comp_fromSpec {W : Scheme.{u}} (U : W.affineOpens) {w : W} (hwU : w ∈ U.1) :
    Spec.map (W.evaluation U.1 w hwU) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec = W.fromSpecResidueField w := by
  rw [← Scheme.germ_residue, Spec.map_comp, Category.assoc]
  show Spec.map (W.residue w) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpecStalk hwU = _
  rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.center_unique_of_separated {W Z : Scheme.{u}} (σ : W ⟶ Z) [IsSeparated σ] {w c c' : W} (U U' : W.affineOpens)
    (hcU : c ∈ U.1) (hwU : w ∈ U.1) (hcU' : c' ∈ U'.1) (hwU' : w ∈ U'.1) (O : ValuationSubring (W.residueField w))
    (hZ : ∀ f g : Spec (CommRingCat.of O) ⟶ Z, f = g)
    (hm : ∀ s : Γ(W, U.1), ∃ h : W.evaluation U.1 w hwU s ∈ O, (IsUnit (⟨_, h⟩ : O) ↔ c ∈ W.basicOpen s))
    (hm' : ∀ s : Γ(W, U'.1), ∃ h : W.evaluation U'.1 w hwU' s ∈ O, (IsUnit (⟨_, h⟩ : O) ↔ c' ∈ W.basicOpen s)) :
    c = c' := by
  have build : ∀ (U : W.affineOpens) (hwU : w ∈ U.1) (c : W), c ∈ U.1 →
      (∀ s : Γ(W, U.1), ∃ h : W.evaluation U.1 w hwU s ∈ O, (IsUnit (⟨_, h⟩ : O) ↔ c ∈ W.basicOpen s)) →
      ∃ f : Spec (CommRingCat.of O) ⟶ W,
        Spec.map (CommRingCat.ofHom O.subtype) ≫ f = W.fromSpecResidueField w ∧
          f.base (IsLocalRing.closedPoint O) = c := by
    intro U hwU c hcU hm
    let psi : Γ(W, U.1) →+* O := RingHom.codRestrict (W.evaluation U.1 w hwU).hom O (fun s => (hm s).1)
    refine ⟨Spec.map (CommRingCat.ofHom psi) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec, ?_, ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      have e1 : CommRingCat.ofHom psi ≫ CommRingCat.ofHom O.subtype = W.evaluation U.1 w hwU := by
        ext s; rfl
      rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.spec_evaluation_comp_fromSpec]
    · let P : PrimeSpectrum Γ(W, U.1) := PrimeSpectrum.comap psi (IsLocalRing.closedPoint O)
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec.base P = c
      have hPU : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec.base P ∈ U.1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).range_fromSpec.subset (Set.mem_range_self _)
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.eq_of_mem_basicOpen_iff U hPU hcU fun s => ?_
      have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec.base P ∈ W.basicOpen s ↔ s ∉ P.asIdeal := by
        have : P ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec ⁻¹ᵁ W.basicOpen s ↔ P ∈ PrimeSpectrum.basicOpen s :=
          Iff.of_eq (congrArg (fun O => P ∈ O) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen U).fromSpec_preimage_basicOpen (f := s)))
        exact this
      rw [e2, ← (hm s).2]
      show ¬ psi s ∈ IsLocalRing.maximalIdeal O ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      rfl
  obtain ⟨f, hf1, hf2⟩ := build U hwU c hcU hm
  obtain ⟨g, hg1, hg2⟩ := build U' hwU' c' hcU' hm'
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have : IsDominant (Spec.map (CommRingCat.ofHom O.subtype)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isDominant_spec_map_of_injective _ hinj
  have hfg : f = g := ext_of_isDominant_of_isSeparated σ (hZ _ _) (Spec.map (CommRingCat.ofHom O.subtype))
    (hf1.trans hg1.symm)
  rw [← hf2, ← hg2, hfg]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.CenterUniqueness

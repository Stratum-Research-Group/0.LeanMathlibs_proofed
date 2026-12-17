import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.MonomialSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.CenterIdealGeneration
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (f : Γ(V, ⊤)) {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {U : V.affineOpens} (ε : Γ(V, U.1) ≃+* A)

include hT in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.centerIdeal_locally_generated_on_chart (hAff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) (hR : R.IsAdmissible)
    (hTor : (∀ z : V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f)) (f' : K) (hf'A : f' ∈ A)
    (hrad : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α})
    (hε : ((ε (V.presheaf.map (homOfLE le_top).op f) : A) : K) = f') (x : V) (hx : x ∈ U.1) :
    ∃ (U' : V.affineOpens) (_ : x ∈ U'.1) (s : Finset Γ(V, U'.1)),
      ∀ (y : V) (hy : y ∈ U'.1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f y = Ideal.span ((V.presheaf.germ U'.1 y hy).hom '' ↑s) := by
  classical
  have Dx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorMonoidPresentation_at_stalk f hT ε hAff hM f' hf'A hrad hε x hx
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.1 hT.toric.1
  have hGQ : ∀ g ∈ G, g ∈ Q := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  let Gx : Finset Q :=
    (G.attach.image fun g => (⟨g.1, hGQ g.1 g.2⟩ : Q)).filter fun c => IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialGerm hT ε x hx c)
  let t : Γ(V, U.1) := ∏ c ∈ Gx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection hT ε c
  let U' : V.affineOpens := ⟨V.basicOpen t, U.2.basicOpen t⟩
  have hxU' : x ∈ U'.1 := by
    show x ∈ V.basicOpen t
    rw [V.mem_basicOpen t x hx, map_prod]
    exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun c hc => (Finset.mem_filter.1 hc).2)
  have hU : ∀ (y : V) (hy : y ∈ U'.1), ∀ c : Q,
      IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialGerm hT ε x hx c) → IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialGerm hT ε y (V.basicOpen_le t hy) c) := by
    intro y hy
    have hyU : y ∈ U.1 := V.basicOpen_le t hy
    have ht : IsUnit (V.presheaf.germ U.1 y hyU t) := (V.mem_basicOpen t y hyU).1 hy
    rw [map_prod] at ht
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.isUnit_of_isUnit_generators Dx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorMonoidPresentation_at_stalk f hT ε hAff hM f' hf'A hrad hε y hyU) G hG ?_
    intro c hcG hc
    have hmem : c ∈ Gx :=
      Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨⟨c.1, hcG⟩, Finset.mem_attach _ _, rfl⟩, hc⟩
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ hmem) ht
  have hTx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) := ⟨hTor.1 x, x, ⟨MulEquiv.refl _⟩⟩
  obtain ⟨s, hsK, hsgen⟩ := hR.2.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) hTor.2 (hTor.1 x) hTx
  let κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x → Q := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective Dx i).choose
  have hκ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass Dx (κ i) = i := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass_surjective Dx i).choose_spec
  let res : Γ(V, U.1) → Γ(V, U'.1) := fun a => V.presheaf.map (homOfLE (V.basicOpen_le t)).op a
  refine ⟨U', hxU', s.image (fun i => res (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection hT ε (κ i))), fun y hy => ?_⟩
  have hyU : y ∈ U.1 := V.basicOpen_le t hy
  have Dy := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorMonoidPresentation_at_stalk f hT ε hAff hM f' hf'A hrad hε y hyU
  have hTy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y) := ⟨hTor.1 y, y, ⟨MulEquiv.refl _⟩⟩
  have hface := hR.2.2.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y) hTor.2 (hTor.1 x) (hTor.1 y) hTx hTy
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom Dx Dy (hU y hy)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_isFaceQuotient Dx Dy (hU y hy))
  have hgerm : ∀ i, (V.presheaf.germ U'.1 y hy).hom (res (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection hT ε (κ i))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialGerm hT ε y hyU (κ i) := by
    intro i
    show V.presheaf.germ U'.1 y hy (V.presheaf.map (homOfLE (V.basicOpen_le t)).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection hT ε (κ i))) = _
    rw [TopCat.Presheaf.germ_res_apply]
    rfl
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal
  rw [Finset.coe_image, ← Set.image_comp]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.span_divisor_classes_eq_span
  · rintro b ⟨i, hi, rfl⟩
    rw [Function.comp_apply, hgerm]
    refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass Dy (κ i)).2, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass Dy (κ i) ∈ R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y)
    rw [hface]
    exact ⟨i, hsK hi, by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass Dx Dy (hU y hy), hκ]⟩
  · intro t' ht
    rw [hface] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    obtain ⟨i, hi, p', rfl⟩ := hsgen k hk
    refine ⟨_, ⟨i, Finset.mem_coe.2 hi, rfl⟩, ?_⟩
    rw [Function.comp_apply, hgerm]
    refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass Dy (κ i)).2, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClass Dy (κ i) ∣ _
    rw [map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorClassHom_divisorClass Dx Dy (hU y hy), hκ]
    exact Dvd.intro _ rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.centerIdeal_locally_generated_of_components (p : ℕ) [Fact p.Prime] (hAff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p)
    (hTor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricBoundaryMonoids.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleLocallyGenerated.{u} p := by
  intro R hR V _ f hV x
  by_cases hu : IsUnit (V.presheaf.germ ⊤ x trivial f)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.centerIdeal_locally_generated_of_isUnit R hR V f x hu
  · obtain ⟨K, _, _, _, A, r, Q, e, α, hT, f', -, hrad, U, hxU, ε, hε⟩ := hV.2 x hu
    have hf'A : f' ∈ A := hε ▸ (ε _).2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.centerIdeal_locally_generated_on_chart f hT ε hAff hM R hR (hTor V f hV) f' hf'A hrad hε x hxU

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.CenterIdealGeneration

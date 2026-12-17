import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.ChartMonoidSurjection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FaceQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FiniteRepresentatives
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.UnitExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.LocallyFiniteTypes
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.divisor_monoids_locally_finite_types {p : ℕ} [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) (V : Scheme.{u})
    (f : Γ(V, ⊤)) (x : V) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalNear p V f x) :
    ∃ W : V.Opens, x ∈ W ∧ (∀ y ∈ W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y)) ∧
      ∃ s : Finset V, ∀ y ∈ W, ∃ z ∈ s, Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z) := by
  obtain ⟨K, _, _, _, A, r, Q, e, α, hT, f', _hIC, hrad, U, hxU, ε, hε⟩ := hx
  have hfA : f' ∈ A := hε ▸ (ε _).2
  have hdata : ∀ y : V, y ∈ U.1 → ∃ P : Ideal A, P.IsPrime ∧ ∃ e' : V.presheaf.stalk y ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P,
      ((e' (V.presheaf.germ ⊤ y trivial f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K) = f' := by
    intro y hy
    obtain ⟨P, hP, e', he'⟩ := hA (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K V U A ε y hy
    refine ⟨P, hP, e', ?_⟩
    have hg : V.presheaf.germ ⊤ y trivial f =
        V.presheaf.germ U.1 y hy (V.presheaf.map (homOfLE le_top).op f) :=
      (TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE le_top) y hy f).symm
    rw [hg, he', hε]
  choose Pf hPf ef hef using hdata
  have hphi := fun y (hy : y ∈ U.1) =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.exists_surjection_from_chart_monoid hC V f A Q e α f' hT hfA hrad y (Pf y hy) (hPf y hy) (ef y hy) (hef y hy)
  refine ⟨U.1, hxU, ?_, ?_⟩
  · intro y hy
    obtain ⟨hmem, φ, hsurj, hker⟩ := hphi y hy
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isToric_of_face_quotient Q hT.toric.2.1 hT.toric.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (Pf y hy)) Q e)
      ⟨Q.zero_mem, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_one _⟩ (fun c hc => hc.1) ?_ φ hsurj hker
    intro a ha b hb hab
    refine ⟨ha, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_mul_iff _ (hmem a ha) (hmem b hb)).1 ?_).1⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_add]; exact hab.2
  · obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.1 hT.toric.1
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.exists_finset_reps_of_generator_iff V f (U.1 : Set V) G (fun y g => ∃ hy : y ∈ U.1, g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (Pf y hy)) Q e) ?_
    intro y hy z hz hyz
    obtain ⟨hm1, φ1, hs1, hk1⟩ := hphi y hy
    obtain ⟨hm2, φ2, hs2, hk2⟩ := hphi z hz
    have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (Pf y hy)) Q e = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (Pf z hz)) Q e := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.faceSet_eq_of_closure_generators Q e G hG _ _ hm1 hm2 ?_
      intro g hg
      constructor
      · intro h1; obtain ⟨_, h2⟩ := (hyz g hg).1 ⟨hy, h1⟩; exact h2
      · intro h1; obtain ⟨_, h2⟩ := (hyz g hg).2 ⟨hz, h1⟩; exact h2
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.nonempty_mulEquiv_of_same_fibers φ1 φ2 hs1 hs2 ?_
    intro a b
    rw [hk1, hk2, hF]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.exists_finite_representatives_nearby {p : ℕ} [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) (V : Scheme.{u})
    (f : Γ(V, ⊤)) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f) (x : V) :
    ∃ W : Set V, IsOpen W ∧ x ∈ W ∧
      ∃ s : Finset V, ∀ y ∈ W, ∃ z ∈ s, Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z) := by
  by_cases hu : IsUnit (V.presheaf.germ ⊤ x trivial f)
  · refine ⟨(V.basicOpen f : Set V), (V.basicOpen f).2, (V.mem_basicOpen_top f x).2 hu, {x}, ?_⟩
    intro y hy
    exact ⟨x, Finset.mem_singleton_self x, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.mulEquivOfForallEqOne
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.powerDivisor_eq_one_of_isUnit ((V.mem_basicOpen_top f y).1 hy)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.powerDivisor_eq_one_of_isUnit hu)⟩⟩
  · obtain ⟨W, hxW, _, s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.divisor_monoids_locally_finite_types hA hC V f x (hg.2 x hu)
    exact ⟨(W : Set V), W.2, hxW, s, hs⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.toric_divisor_monoids {p : ℕ} [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricBoundaryMonoids.{u} p := by
  intro V _ f hg
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hu : IsUnit (V.presheaf.germ ⊤ x trivial f)
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isToric_of_forall_eq_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.powerDivisor_eq_one_of_isUnit hu)
    · obtain ⟨W, hxW, hW, _⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.divisor_monoids_locally_finite_types hA hC V f x (hg.2 x hu)
      exact hW x hxW
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.finite_types_of_finset_reps
    choose W hWo hxW s hs using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.exists_finite_representatives_nearby hA hC V f hg
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo (fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩)
    classical
    refine ⟨t.biUnion s, fun y => ?_⟩
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    obtain ⟨z, hz, hiso⟩ := hs x y hyx
    exact ⟨z, Finset.mem_biUnion.2 ⟨x, hxt, hz⟩, hiso⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.LocallyFiniteTypes

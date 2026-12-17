import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.ChartMonoidSurjection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.UnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FiniteRepresentatives
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.faceSet_eq_of_closure_generators {k K : Type u} [CommRing k] [Field K] [Algebra k K] {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (G : Finset (Fin r → ℤ))
    (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) (R1 R2 : Subalgebra k K)
    (hm1 : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R1) (hm2 : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R2)
    (h : ∀ g ∈ G, (g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents R1 Q e ↔ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents R2 Q e)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents R1 Q e = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents R2 Q e := by
  have key : ∀ c ∈ AddSubmonoid.closure (G : Set (Fin r → ℤ)),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c)) := by
    intro c hc
    induction hc using AddSubmonoid.closure_induction with
    | mem g hg =>
        have hgQ : g ∈ Q := hG ▸ AddSubmonoid.subset_closure hg
        have hh := h g hg
        exact ⟨fun h1 => (hh.1 ⟨hgQ, h1⟩).2, fun h2 => (hh.2 ⟨hgQ, h2⟩).2⟩
    | zero => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_zero]; exact ⟨fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_one _, fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_one _⟩
    | add a b ha hb iha ihb =>
        have haQ : a ∈ Q := hG ▸ ha
        have hbQ : b ∈ Q := hG ▸ hb
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_mul_iff _ (hm1 a haQ) (hm1 b hbQ),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_mul_iff _ (hm2 a haQ) (hm2 b hbQ), iha, ihb]
  ext c
  constructor
  · rintro ⟨hc, hu⟩
    exact ⟨hc, (key c (hG ▸ hc)).1 hu⟩
  · rintro ⟨hc, hu⟩
    exact ⟨hc, (key c (hG ▸ hc)).2 hu⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.exists_finset_reps_of_generator_iff (V : Scheme.{u}) (f : Γ(V, ⊤)) (W : Set V) {ι : Type*} (G : Finset ι)
    (Fy : V → ι → Prop)
    (hiso : ∀ y ∈ W, ∀ z ∈ W, (∀ g ∈ G, (Fy y g ↔ Fy z g)) → Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z)) :
    ∃ s : Finset V, ∀ y ∈ W, ∃ z ∈ s, Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f z) := by
  classical
  let key : V → Finset ι := fun y => G.filter (Fy y)
  have hfin : (key '' W).Finite := by
    refine (G.powerset.finite_toSet).subset ?_
    rintro _ ⟨y, _, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  let g : key '' W → V := fun T => T.2.choose
  have := hfin.fintype
  refine ⟨Finset.univ.image g, ?_⟩
  intro y hy
  let T : key '' W := ⟨key y, y, hy, rfl⟩
  have hT : T.2.choose ∈ W ∧ key T.2.choose = key y := T.2.choose_spec
  refine ⟨g T, Finset.mem_image_of_mem _ (Finset.mem_univ _), hiso y hy _ hT.1 ?_⟩
  intro i hi
  have h2 : i ∈ key T.2.choose ↔ i ∈ key y := by rw [hT.2]
  simp only [key, Finset.mem_filter, hi, true_and] at h2
  exact h2.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FiniteRepresentatives

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.Presentations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.MonomialSections
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomial_mem_of_toric_chart {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ A := by
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ Set.range hT.σ := ⟨_, hT.σmono q⟩
  rwa [hT.range] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.centerIdeal_locally_generated_of_isUnit (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) (hR : R.IsAdmissible) (V : Scheme.{u}) (f : Γ(V, ⊤)) (x : V)
    (hu : IsUnit (V.presheaf.germ ⊤ x trivial f)) :
    ∃ (U : V.affineOpens) (_ : x ∈ U.1) (s : Finset Γ(V, U.1)),
      ∀ (y : V) (hy : y ∈ U.1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f y = Ideal.span ((V.presheaf.germ U.1 y hy).hom '' ↑s) := by
  obtain ⟨_, ⟨W0, hW0, rfl⟩, hxW, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : V.affineOpens := ⟨W0, hW0⟩
  change x ∈ W.1 at hxW
  have hxb : x ∈ V.basicOpen (V.presheaf.map (homOfLE le_top).op f : Γ(V, W.1)) := by
    rw [V.mem_basicOpen _ x hxW, TopCat.Presheaf.germ_res_apply]; exact hu
  refine ⟨⟨_, W.2.basicOpen (V.presheaf.map (homOfLE le_top).op f)⟩, hxb, {1}, fun y hy => ?_⟩
  have hyW : y ∈ W.1 := V.basicOpen_le _ hy
  have huy : IsUnit (V.presheaf.germ ⊤ y trivial f) := by
    have := (V.mem_basicOpen _ y hyW).1 hy
    rwa [TopCat.Presheaf.germ_res_apply] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal_eq_top_of_isUnit R hR V f y huy]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.isUnit_of_isUnit_generators {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S S' : Type u} [CommRing S] [CommRing S'] {g : S}
    {g' : S'} {m : Q → S} {m' : Q → S'} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g' m') (G : Finset (Fin r → ℤ))
    (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q)
    (hgen : ∀ c : Q, (c : Fin r → ℤ) ∈ G → IsUnit (m c) → IsUnit (m' c)) :
    ∀ c : Q, IsUnit (m c) → IsUnit (m' c) := by
  have key : ∀ c ∈ AddSubmonoid.closure (G : Set (Fin r → ℤ)), ∀ hc : c ∈ Q,
      IsUnit (m ⟨c, hc⟩) → IsUnit (m' ⟨c, hc⟩) := by
    intro c hc
    induction hc using AddSubmonoid.closure_induction with
    | mem c hcG => intro hc h; exact hgen ⟨c, hc⟩ hcG h
    | zero => intro hc _; rw [show (⟨0, hc⟩ : Q) = 0 from rfl, D'.map_zero_eq_one]; exact isUnit_one
    | add a b ha hb iha ihb =>
      intro hab h
      have haQ : a ∈ Q := hG ▸ ha
      have hbQ : b ∈ Q := hG ▸ hb
      have e1 : (⟨a + b, hab⟩ : Q) = ⟨a, haQ⟩ + ⟨b, hbQ⟩ := rfl
      rw [e1, D.map_add_eq_mul, IsUnit.mul_iff] at h
      rw [e1, D'.map_add_eq_mul]
      exact (iha haQ h.1).mul (ihb hbQ h.2)
  rintro ⟨c, hc⟩ h
  exact key c (hG ▸ hc) hc h

section

variable {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (f : Γ(V, ⊤)) {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {U : V.affineOpens} (ε : Γ(V, U.1) ≃+* A)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection (q : Q) : Γ(V, U.1) := ε.symm ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomial_mem_of_toric_chart hT q⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialGerm (y : V) (hy : y ∈ U.1) (q : Q) : V.presheaf.stalk y :=
  V.presheaf.germ U.1 y hy (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection hT ε q)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorMonoidPresentation_at_stalk (hAff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) (f' : K) (hf'A : f' ∈ A)
    (hrad : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α})
    (hε : ((ε (V.presheaf.map (homOfLE le_top).op f) : A) : K) = f') (y : V) (hy : y ∈ U.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q (V.presheaf.germ ⊤ y trivial f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialGerm hT ε y hy) := by
  obtain ⟨P, hP, ι, hι⟩ := hAff (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K V U A ε y hy
  obtain ⟨c1, c2, c3⟩ := hM K A Q e α f' hT hf'A hrad (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ⟨P, hP, rfl⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorMonoidPresentation_of_chart (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ι e f' _ ?_ _ ?_ c1 c2 c3
  · have h := hι (V.presheaf.map (homOfLE le_top).op f)
    rw [TopCat.Presheaf.germ_res_apply] at h
    exact h.trans hε
  · intro q
    exact (hι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection hT ε q)).trans (by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomialSection])

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.MonomialSections

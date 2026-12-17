import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsAsGeneratorNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_eq_generatorNorms {p : ℕ} [Fact p.Prime] (hLe : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsLeGeneratorNorms.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsEqGeneratorNorms.{u} p := by
  intro V I T N h m hN hh O _ _ _ Vp hA hS χ j M Jg Tl g rr ss hc hUU hGG hTl had hg hdec hgen
  obtain ⟨l1, l2⟩ := hLe V I T N h m hN hh O Vp hA hS χ j M Jg Tl g rr ss hc hUU hGG hTl had hg hdec hgen
  have hdec' : ∀ f : Fin (m + 1) → Fin M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetDecomposition χ j I T N m Jg Tl (g ∘ f) (rr ∘ f) (ss ∘ f) :=
    fun f => ⟨hGG, hTl, had, fun a => hg (f a), fun a => hdec (f a)⟩
  have g1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm Vp χ j Jg g ss m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm
    refine csSup_le' ?_
    rintro r ⟨f, k, -, hk, rfl⟩
    refine le_csSup ⟨1, ?_⟩ ⟨Jg, Tl, g ∘ f, rr ∘ f, ss ∘ f, k, hdec' f, hk, rfl⟩
    rintro r ⟨-, -, -, -, -, -, -, -, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _
  have g2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm Vp χ j Jg Tl g rr ss N m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j I T N m := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm
    refine csSup_le' ?_
    rintro r ⟨f, k, -, hk, rfl⟩
    refine le_csSup ⟨1, ?_⟩ ⟨Jg, Tl, g ∘ f, rr ∘ f, ss ∘ f, k, hdec' f, hk, rfl⟩
    rintro r ⟨-, -, -, -, -, -, -, -, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm Vp χ j Jg g ss m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (h + 1)) :=
    le_antisymm (max_le l1 (le_max_right _ _))
      (max_le (g1.trans (le_max_left _ _)) (le_max_right _ _))
  refine ⟨e1, ?_⟩
  exact le_antisymm (max_le l2 (le_max_right _ _))
    (max_le (g2.trans (le_max_left _ _)) (le_max_right _ _))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsAsGeneratorNorms

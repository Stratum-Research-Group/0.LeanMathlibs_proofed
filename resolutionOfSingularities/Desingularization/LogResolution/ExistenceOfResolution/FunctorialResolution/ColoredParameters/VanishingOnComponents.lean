import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkPrimeGeneralization.StalkPrimeGeneralization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentClass
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.VanishingOnComponents
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.mem_span_of_vanishingOnComponent {V : Scheme.{u}} {ι : Type} (B : ι → Set V) (x : V)
    (hreg : IsRegularLocalRing (V.presheaf.stalk x)) {m : ℕ} (z : Fin m → V.presheaf.stalk x)
    (hmax : Ideal.span (Set.range z) = maximalIdeal _) (hdim : ringKrullDim (V.presheaf.stalk x) = m) (i : Fin m)
    (n : ι) (hcol : ∀ (x' : V) (h : x' ⤳ x), x' ∈ B n ↔ ¬ IsUnit (V.presheaf.stalkSpecializes h (z i)))
    (a : V.presheaf.stalk x) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x n a) : a ∈ Ideal.span {z i} := by
  have := hreg
  obtain ⟨_, hx, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.isRegularLocalRing_of_span_eq_maximalIdeal z hmax hdim
  have h0 : (maximalIdeal _).toCotangent ⟨z i, hx i⟩ ≠ 0 := hli.ne_zero i
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.isPrime_span_singleton_of_toCotangent_ne_zero (z i) (hx i) h0
  obtain ⟨x', h, hiff⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkPrimeGeneralization.exists_specializes_of_isPrime_stalk x (Ideal.span {z i}) hP
  have hxB : x' ∈ B n := (hcol x' h).2 ((hiff _).2 (Ideal.subset_span (Set.mem_singleton _)))
  exact (hiff a).1 (ha x' h hxB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.exists_coloredParameters_of_vanishing {V : Scheme.{u}} {ι : Type} (B : ι → Set V) (I : V.IdealSheafData) (x : V) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V B I x)
    (n : ι) (hxn : x ∈ B n) (a : V.presheaf.stalk x) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x n a) :
    ∃ (m : ℕ) (z : Fin m → V.presheaf.stalk x) (σ : {n : ι // x ∈ B n} → Fin m),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsCoordinateSystemAt V B x z σ ∧ a ∈ Ideal.span {z (σ ⟨n, hxn⟩)} := by
  obtain ⟨hreg, m, z, hmax, hdim, ⟨σ, hσ, hcol⟩, -, -⟩ := hg
  exact ⟨m, z, σ, ⟨hmax, hdim, hσ, hcol⟩,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.mem_span_of_vanishingOnComponent B x hreg z hmax hdim (σ ⟨n, hxn⟩) n (fun x' h => hcol ⟨n, hxn⟩ x' h) a ha⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredParameters.VanishingOnComponents

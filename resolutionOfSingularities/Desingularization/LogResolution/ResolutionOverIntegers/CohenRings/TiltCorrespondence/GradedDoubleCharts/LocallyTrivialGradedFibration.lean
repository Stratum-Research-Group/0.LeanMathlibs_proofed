import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalProductOfLocalTriviality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GenericFibers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryTowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.LocallyTrivialGradedFibration
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
universe u

variable {p : ℕ} [Fact p.Prime]

theorem isLocallyProductWithGenericFibers_of_locallyTrivialOverEveryChart (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) (hLocTrivial : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.LocallyTrivialOverEveryChartOfHomogeneous Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsLocallyMixedLaurentWithGenericFibersOfTowers (p := p) Λ t := by
  intro K K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι X₃ hTow hιeq hX₃ i13 t13 h13
  refine ⟨?_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.hasGenericFibers (p := p) Λ t K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι X₃ hTow hιeq hX₃ i13 t13 h13⟩
  obtain ⟨-, ⟨hchA, hX1, hon1, hlt1, -, -, hgr1, -⟩, ⟨hch, hX2, hon2, hlt2, -, -, -, -, -, -, hgr2, -⟩,
    ⟨-, -, hon3, hlt3, -, -, hgr3, -⟩⟩ := hTow
  have hLT2 := hLocTrivial K₁ K₂ jj (jj + r) F₁.G F₂.G F₁.X F₂.X F₁.var F₂.var hlt2
  have hLT3 := hLocTrivial K₂ K₃ (jj + r) (jj + r) F₂.G F₃.G F₂.X F₃.X F₂.var F₃.var hlt3
  intro R₃ hR₃
  obtain ⟨R₂, hR₂, hd₃⟩ := hon3.1 R₃ hR₃
  obtain ⟨R₁, hR₁, hd₂⟩ := hon2.1 R₂ hR₂
  have H₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct.isLocalHomogeneousProductAt_of_isLocallyProductAffine hlt1 hR₁
  have H₂ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct.isLocalHomogeneousProductAt_comp (G := F.G) (ι := IsScalarTower.toAlgHom Λ K K₁) id (extendWeight jj r) (fun l x hx => hgr1 l x hx)
    (fun l x hx => hgr2 l x hx) hchA hX1 hLT2 hR₂ hd₂ H₁
  have H₃ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct.isLocalHomogeneousProductAt_comp (G := F.G) (extendWeight jj r) id (fun l x hx => hgr2 _ _ (hgr1 l x hx))
    (fun l x hx => hgr3 l x hx) hch hX2 hLT3 hR₃ hd₃ H₂
  obtain ⟨Ach, e₁, e₂, z, h, hAch, -, hAX, hind, -, hhB, hh0, -, hR₃E, hEX⟩ := H₃
  have hι3 : IsScalarTower.toAlgHom Λ K K₃ = (IsScalarTower.toAlgHom Λ K₂ K₃).comp
      ((IsScalarTower.toAlgHom Λ K₁ K₂).comp (IsScalarTower.toAlgHom Λ K K₁)) :=
    AlgHom.ext fun x => (h13 x).trans (hιeq x)
  have hup : mapToExtensionField (K' := K₃) Ach = Ach.map ((IsScalarTower.toAlgHom Λ K₂ K₃).comp
      ((IsScalarTower.toAlgHom Λ K₁ K₂).comp (IsScalarTower.toAlgHom Λ K K₁))) := by rw [mapToExtensionField, hι3]
  refine ⟨Ach, e₁, e₂, z, h, hAch, hAX, ?_, ?_, hh0, ?_, ?_⟩
  · rw [algebraicIndependent_iff]
    intro P hP
    refine hind P ?_
    rw [MvPolynomial.aeval_def] at hP
    have hr : (algebraMap K K₃) = ((IsScalarTower.toAlgHom Λ K₂ K₃).comp
        ((IsScalarTower.toAlgHom Λ K₁ K₂).comp (IsScalarTower.toAlgHom Λ K K₁))).toRingHom :=
      RingHom.ext fun x => (h13 x).trans (hιeq x)
    rw [← hr]; exact hP
  · rw [hup]; exact hhB
  · rw [hup]; exact hR₃E
  · rw [hup]; exact hEX

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.LocallyTrivialGradedFibration

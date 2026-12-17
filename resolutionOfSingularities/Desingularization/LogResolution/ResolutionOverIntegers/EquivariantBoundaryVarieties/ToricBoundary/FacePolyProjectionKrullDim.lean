import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimQuotientSurjective
import Desingularization.LogResolution.LogChartAlgebra.DimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem ringKrullDim_quotient_map_facePolyProjection (hMD : MonoidPolyDomainKrullDim.{u}) (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (p : k) (hmax : (Ideal.span {p}).IsMaximal) (c : ℕ) (G : AddSubmonoid (Fin r → ℤ)) (hG : IsFace Q G)
    (hGfg : G.FG) (w : Ideal (ToricPolynomialRing k Q c)) [w.IsPrime]
    (hw : primeMonomialIdeal k Q p (ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ G) ≤ w) :
    haveI : (w.map (facePolyProjection k Q p G c hG)).IsPrime := Ideal.map_isPrime_of_surjective (facePolyProjection_surjective k Q p G c hG)
      (by rw [ker_facePolyProjection]; exact hw)
    ((w.map (facePolyProjection k Q p G c hG)).height : WithBot ℕ∞) + ringKrullDim (ToricPolynomialRing k Q c ⧸ w) =
      ((Module.finrank ℤ (Submodule.span ℤ (G : Set (Fin r → ℤ))) + c : ℕ) : WithBot ℕ∞) := by
  have hW : (w.map (facePolyProjection k Q p G c hG)).IsPrime := Ideal.map_isPrime_of_surjective (facePolyProjection_surjective k Q p G c hG)
      (by rw [ker_facePolyProjection]; exact hw)
  let _ : Field (k ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  obtain ⟨hdom, hdim⟩ := hMD (k ⧸ Ideal.span {p}) G c hGfg
  have : AddMonoid.FG G := (AddMonoid.fg_iff_addSubmonoid_fg G).2 hGfg
  have : Algebra.FiniteType (k ⧸ Ideal.span {p})
      (MvPolynomial (Fin c) (AddMonoidAlgebra (k ⧸ Ideal.span {p}) G)) := inferInstance
  have key := Desingularization.LogResolution.BirationalAlgebra.LogCharts.DimensionFormula.height_add_ringKrullDim_quotient (k ⧸ Ideal.span {p}) _
    (MvPolynomial (Fin c) (AddMonoidAlgebra (k ⧸ Ideal.span {p}) G)) hdim (w.map (facePolyProjection k Q p G c hG))
  rw [ringKrullDim_quotient_map_eq_of_surjective _ (facePolyProjection_surjective k Q p G c hG) w (by rw [ker_facePolyProjection]; exact hw)] at key
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim

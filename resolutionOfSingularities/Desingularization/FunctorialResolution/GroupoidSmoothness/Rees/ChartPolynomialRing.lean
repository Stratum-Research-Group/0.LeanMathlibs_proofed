import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

abbrev ChartPolynomialRing (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (q r : ℕ) : Type u :=
  MvPolynomial (Option (Fin r)) (powerSubalgebra k IS q)

noncomputable def chartPolynomialEval (Q : BigradedData A K) {q r : ℕ} (σ : powerSubalgebra k Q.baseIdeal q →+* A) (w : Fin r → K)
    (deg : Fin r → ℕ × ℕ) (hw : ∀ l, w l ∈ Q.piece (deg l)) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ChartPolynomialRing k Q.baseIdeal q r →+* Q.Chart h₁ h₂ :=
  MvPolynomial.eval₂Hom ((algebraMap A (Q.Chart h₁ h₂)).comp σ)
    (fun o => match o with
      | none => Q.chartParameter h₁ h₂
      | some l => algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (hw l)))

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

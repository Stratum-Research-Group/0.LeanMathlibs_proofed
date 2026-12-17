import Desingularization.LogResolution.ResolutionProblems.LogResolutionExistence.StrictLogResolutionWithCharts.Defs
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions

noncomputable abbrev blowupChartSubalgebra {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (i : Fin m) :
    Subalgebra R (Localization.Away (g i)) :=
  Algebra.adjoin R (Set.range fun k => IsLocalization.mk' (Localization.Away (g i)) (g k)
    (⟨g i, Submonoid.mem_powers _⟩ : Submonoid.powers (g i)))

def HasBlowupChartsOverAffineOpens {X W : Scheme.{u}} (π : W ⟶ X) (J : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, ∃ (m : ℕ) (g : Fin m → Γ(X, U.1)),
    Ideal.span (Set.range g) = J.ideal U ∧
    ∃ V : Fin m → W.Opens, (⨆ i, V i) = π ⁻¹ᵁ U.1 ∧
      ∀ i, ∃ e : (V i).toScheme ≅ Spec (CommRingCat.of (blowupChartSubalgebra g i)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (blowupChartSubalgebra g i))) ≫ U.2.fromSpec =
          (V i).ι ≫ π

def HasStrictLogResolutionWithCharts (X : Scheme.{u}) (B : TopologicalSpace.Closeds X) : Prop :=
  ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), (J.support : Set X) ⊆ B ∧ IsBlowupByUniversalProperty π J ∧
    (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧
    IsStrictNormalCrossingsIdeal (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩) ∧
    (∀ x : X, IsStrictNormalCrossingsIdealAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), stalkIdeal J x = Ideal.span {f}) ∧
    (∃ U : X.Opens, (U : Set X) = {x : X | IsStrictNormalCrossingsIdealAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧
      IsIso (π ∣_ U)) ∧
    IsSeparated π ∧ LocallyOfFiniteType π ∧ HasBlowupChartsOverAffineOpens π J

def ExistsStrictLogResolutionWithCharts : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsLocallyQuasiExcellent X → IsReduced X → ResidueFieldsFFinite X →
    ∀ B : TopologicalSpace.Closeds X, nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ → HasStrictLogResolutionWithCharts X B

end Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions

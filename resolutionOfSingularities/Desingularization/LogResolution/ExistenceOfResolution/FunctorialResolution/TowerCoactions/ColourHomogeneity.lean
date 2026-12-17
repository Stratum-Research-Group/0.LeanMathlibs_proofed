import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColourHomogeneity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColourMeetsMinimalPrimes (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (m : Fin s) (U : X.V.affineOpens) (x : PrimeSpectrum Γ(X.V, U.1)),
    U.2.fromSpec.base x ∈ X.B m → ∃ P ∈ (X.π.ideal U).minimalPrimes, ∃ hP : P.IsPrime, P ≤ x.asIdeal ∧
      U.2.fromSpec.base ⟨P, hP⟩ ∈ X.B m

@[reducible] noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.gradedRingOfCoaction {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (U : X.affineOpens) (hU : U ∈ c.charts) :
    GradedRing (c.weight U) :=
  { c.weight_gradedMonoid U, (c.weight_isInternal hc U hU).chooseDecomposition with }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.minimalPrime_homogeneous {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (U : X.affineOpens) (hU : U ∈ c.charts)
    (J : Ideal Γ(X, U.1)) (hJ : ∀ g ∈ J, ∀ l : ℤ, (c.coaction U g).coeff l ∈ J) (P : Ideal Γ(X, U.1))
    (hP : P ∈ J.minimalPrimes) : ∀ g ∈ P, ∀ l : ℤ, (c.coaction U g).coeff l ∈ P := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.gradedRingOfCoaction c hc U hU
  have hdec : ∀ (f : Γ(X, U.1)) (l : ℤ),
      ((DirectSum.decompose (c.weight U) f l : c.weight U l) : Γ(X, U.1)) = (c.coaction U f).coeff l := by
    intro f l
    have h := c.weightProjection_coe U l (DirectSum.decompose (c.weight U) f)
    have e : DirectSum.coeAddMonoidHom (c.weight U) (DirectSum.decompose (c.weight U) f) = f :=
      (DirectSum.decompose (c.weight U)).symm_apply_apply f
    rw [e] at h
    exact h.symm
  have hJh : J.IsHomogeneous (c.weight U) := fun i r hr => by rw [hdec]; exact hJ r hr i
  have hPp : P.IsPrime := hP.1.1
  have hcore := hPp.homogeneousCore (𝒜 := c.weight U)
  have hle : J ≤ (P.homogeneousCore (c.weight U)).toIdeal := by
    rw [← hJh.toIdeal_homogeneousCore_eq_self]; exact Ideal.homogeneousCore_mono _ hP.1.2
  have heq : (P.homogeneousCore (c.weight U)).toIdeal = P :=
    le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _) (hP.2 ⟨hcore, hle⟩ (Ideal.toIdeal_homogeneousCore_le _ _))
  have hPh : P.IsHomogeneous (c.weight U) := heq ▸ (P.homogeneousCore (c.weight U)).isHomogeneous
  intro g hg l
  rw [← hdec]; exact hPh l hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.colours_homogeneous_of_minimal_primes {p : ℕ} [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColourMeetsMinimalPrimes.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColoursAreHomogeneous.{u} p := by
  intro s X c hc hπ m
  have hcl : IsClosed (X.B m) := X.crs.2.2.2.2.2.2.2.2.1 m
  refine ⟨Scheme.IdealSheafData.vanishingIdeal ⟨X.B m, hcl⟩, ?_, ?_⟩
  · intro V hV g hg l
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal] at hg ⊢
    intro x hx
    obtain ⟨P, hPmin, hPp, hPx, hPB⟩ := hM X m V x hx
    have hgP : g ∈ P := hg ⟨P, hPp⟩ hPB
    exact hPx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.minimalPrime_homogeneous c hc V hV _ (hπ V hV) P hPmin g hgP l)
  · rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColourHomogeneity

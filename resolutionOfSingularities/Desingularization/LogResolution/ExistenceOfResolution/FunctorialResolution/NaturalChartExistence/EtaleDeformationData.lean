import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.ChartPairs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.EtaleNeighborhood
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedUnits.GradedUnits
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.NaturalPolydiscAlgebra
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.BoundaryQuotientEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.BoundaryQuotientEquivSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartEquationLift
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.ChartEquationLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedTensorProduct
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedTensorProductSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {S : Type*} [CommRing S]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.trivialGradedMonoid : SetLike.GradedMonoid (fun _ : Fin 0 → ℤ => (⊤ : AddSubgroup S)) where
  one_mem := trivial
  mul_mem := fun _ _ _ _ _ _ => trivial

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.trivialGradedRing : GradedRing (fun _ : Fin 0 → ℤ => (⊤ : AddSubgroup S)) where
  decompose' s := DirectSum.of (fun _ : Fin 0 → ℤ => (⊤ : AddSubgroup S)) 0 ⟨s, trivial⟩
  left_inv s := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      exact map_zero (DirectSum.of (fun _ : Fin 0 → ℤ => ↥(⊤ : AddSubgroup S)) _)
    | of i y =>
      obtain rfl := Subsingleton.elim i 0
      simp [DirectSum.coeAddMonoidHom_of]
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [map_add]
      exact map_add (DirectSum.of (fun _ : Fin 0 → ℤ => ↥(⊤ : AddSubgroup S)) 0) ⟨_, trivial⟩ ⟨_, trivial⟩

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_etaleDeformationData {n nB : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB}
    (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB 0 C) (N : ℕ) :
    ∃ (S₁ : Type u) (_ : CommRing S₁), Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) := by
  obtain ⟨S₁, i, G, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.exists_naturalPolydiscAlgebra_gradedModPowers _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.existsEtaleNeighborhood.{u, 0} _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.exists_graded_tensorProduct_etale
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.existsDegreeZeroUnitFactor _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.chartEquation_lift B N (fun _ : Fin 0 → ℤ => (⊤ : AddSubgroup S))
    (fun _ => trivial) trivial
  exact ⟨S₁, i, ⟨G⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.deformationData_of {n nB : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB}
    {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB 0 C} {N : ℕ} (hN : 1 ≤ N) {S₁ : Type u} [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁)
    (g : S₁) (tS : S →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
    (uu : Fin n → Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
    (hge : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g = 1) (htFF : tS (C.equation p) = 0)
    (htΦ : ∀ sB, tS (B.L.Φ sB) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB)))
    (hu : ∀ i ∈ C.xs, IsUnit (uu i) ∧
      tS (C.coord i) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (C.coord i))) * uu i)
    (hts : ∀ s, ∃ (z : S₁) (m : ℕ), tS s * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ z = Ideal.Quotient.mk _ s)
    (hus : ∀ i ∈ C.xs, ∃ (z : S₁) (m : ℕ), uu i * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ z = 1) :
    Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) := by
  have e_g : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hge (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)) = 1 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, hge]
  exact ⟨{
      toEtaleDeformationData := G₀, g := g, tS := tS, liftHom_equation := htFF, htΦ := htΦ, htv := fun a => Fin.elim0 a,
      u := uu,
      hu := hu,
      «e» := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hge,
      he_s := fun s => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap],
      he_b := fun i => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_var],
      he_t := fun s => by
        obtain ⟨z, m, hz, hez⟩ := hts s
        have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hge) hz
        rwa [map_mul, map_pow, e_g, one_pow, mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, hez] at this,
      he_u := fun i hi => by
        obtain ⟨z, m, hz, hez⟩ := hus i hi
        have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g hge) hz
        rwa [map_mul, map_pow, e_g, one_pow, mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, hez] at this,
      h₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.toSpecialFiberPolynomial G₀ hN g,
      h₀0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.constantCoeff_φ_of_zeroSection_eq_one G₀ hN g hge,
      modπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.boundaryQuotientEquiv G₀ hN g,
      hmod_s := fun s => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.boundaryQuotientEquiv_toBoundaryQuotient G₀ hN g (G₀.ι₁ s)).trans (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.toSpecialFiberPolynomial_base]),
      hmod_b := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.boundaryQuotientEquiv_toBoundaryQuotient G₀ hN g (G₀.bv i)).trans (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.toSpecialFiberPolynomial_fiberCoord]) }⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData

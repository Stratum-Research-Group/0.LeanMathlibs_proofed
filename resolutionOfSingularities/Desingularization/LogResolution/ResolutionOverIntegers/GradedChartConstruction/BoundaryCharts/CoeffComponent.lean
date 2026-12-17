import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.BoundaryQuotientEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas DirectSum

universe w

variable {nB : ℕ} {S : Type w} [CommRing S] {S₁ : Type w} [CommRing S₁]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι]

theorem decompose_map_of_mem_grading (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜] (𝒜₁ : ι → AddSubgroup S₁)
    [GradedRing 𝒜₁] (f : S →+* S₁) (hf : ∀ w s, s ∈ 𝒜 w → f s ∈ 𝒜₁ w) (i : ι) (c : S) :
    (decompose 𝒜₁ (f c) i : S₁) = f (decompose 𝒜 c i) := by
  induction c using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j c =>
    by_cases hji : j = i
    · subst hji
      rw [decompose_of_mem_same 𝒜₁ (hf _ _ c.2), decompose_of_mem_same 𝒜 c.2]
    · rw [decompose_of_mem_ne 𝒜₁ (hf _ _ c.2) hji, decompose_of_mem_ne 𝒜 c.2 hji, map_zero]
  | add a b ha hb =>
    simp only [map_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, ha, hb]

noncomputable def coeffComponent (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜] (i : ι) (y : MvPolynomial (Fin nB) S) :
    MvPolynomial (Fin nB) S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun c => (decompose 𝒜 c i : S)) (by simp) (AddMonoidAlgebra.coeff y))

theorem coeff_coeffComponent (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜] (i : ι) (y : MvPolynomial (Fin nB) S)
    (d : Fin nB →₀ ℕ) : (coeffComponent 𝒜 i y).coeff d = (decompose 𝒜 (y.coeff d) i : S) :=
  rfl

theorem coeffComponent_add (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜] (i : ι) (a b : MvPolynomial (Fin nB) S) :
    coeffComponent 𝒜 i (a + b) = coeffComponent 𝒜 i a + coeffComponent 𝒜 i b := by
  ext d
  simp only [MvPolynomial.coeff_add_apply, coeff_coeffComponent, decompose_add, DirectSum.add_apply, AddMemClass.coe_add]

theorem coeffComponent_monomial (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜] (i : ι) (d : Fin nB →₀ ℕ) (c : S) :
    coeffComponent 𝒜 i (MvPolynomial.monomial d c) = MvPolynomial.monomial d (decompose 𝒜 c i : S) := by
  ext d'
  rw [coeff_coeffComponent, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction

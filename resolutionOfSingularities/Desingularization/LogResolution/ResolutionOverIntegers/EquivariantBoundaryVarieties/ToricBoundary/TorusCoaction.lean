import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentExtension
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

instance instFaithfulSMulRationalFunctionField : FaithfulSMul k (RationalFunctionField K j) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (RationalFunctionField K j)]
  exact (algebraMap K (RationalFunctionField K j)).injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem algebraMap_apply_eq_algebraMap_C (x : K) : algebraMap K (RationalFunctionField K j) x = algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j) (C x) := rfl

noncomputable def inclusionAlgHom : K →ₐ[k] RationalFunctionField K j := IsScalarTower.toAlgHom k K (RationalFunctionField K j)

theorem inclusionAlgHom_apply (x : K) : inclusionAlgHom (k := k) (j := j) x = algebraMap K (RationalFunctionField K j) x := rfl

variable (G : TorusGrading k K j)

theorem coaction_homogeneousDirectSum_injective : Function.Injective (coaction G) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, h1, h2, -⟩ := exists_polynomial_coaction_eq G r (negDegreeBound G r) (fun l hl i => neg_negDegreeBound_le G r hl i)
  have hp : p = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [h1, hr, mul_zero, map_zero]
  refine DFinsupp.ext fun l => ?_
  by_cases hl : l ∈ r.support
  · have hn : ∀ i, 0 ≤ (l + (constDegree (negDegreeBound G r) : Fin j → ℤ)) i := fun i => by
      have := neg_negDegreeBound_le G r hl i; simp only [Pi.add_apply, constDegree]; omega
    have := h2 (degreeToExp (l + constDegree (negDegreeBound G r)))
    rw [hp, MvPolynomial.coeff_zero_apply, expToDegree_degreeToExp hn, add_sub_cancel_right] at this
    exact Subtype.ext this.symm
  · rw [DFinsupp.notMem_support_iff] at hl; rw [hl]; rfl

noncomputable def coaction : K →+* RationalFunctionField K j := IsFractionRing.lift (A := HomogeneousDirectSum G) (K := K) (g := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.coaction G) (coaction_homogeneousDirectSum_injective G)

theorem coaction_coeRingHom (r : HomogeneousDirectSum G) : coaction G (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom G r) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.coaction G r :=
  IsFractionRing.lift_algebraMap (A := HomogeneousDirectSum G) (K := K) _ r

theorem coaction_of_mem_piece {l : Fin j → ℤ} {y : K} (hy : y ∈ G.pc l) : coaction G y = algebraMap K (RationalFunctionField K j) y * laurentMonomial l := by
  have := coaction_coeRingHom G (of (fun l => G.pc l) l ⟨y, hy⟩)
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom_of, coaction_of] at this
  rw [this]; rfl

theorem coaction_algebraMap (c : k) : coaction G (algebraMap k K c) = algebraMap k (RationalFunctionField K j) c := by
  have h0 : algebraMap k K c ∈ G.pc 0 := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
  rw [coaction_of_mem_piece G h0, laurentMonomial_zero, mul_one, ← IsScalarTower.algebraMap_apply]

noncomputable def coactionAlgHom : K →ₐ[k] RationalFunctionField K j := { coaction G with commutes' := coaction_algebraMap G }

theorem coactionAlgHom_apply (x : K) : coactionAlgHom G x = coaction G x := rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction

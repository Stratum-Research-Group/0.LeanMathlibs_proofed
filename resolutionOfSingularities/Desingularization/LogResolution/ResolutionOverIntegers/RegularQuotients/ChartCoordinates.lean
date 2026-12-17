import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.LaurentChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.UnitsInLocalEquationChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc AddMonoidAlgebra
universe u

section
variable {r : ℕ}

theorem mapRingHom_injective {S T : Type u} [CommRing S] [CommRing T] (f : S →+* T) (hf : Function.Injective f) :
    Function.Injective (mapRingHom (Fin r → ℤ) f) := by
  intro g g' h
  refine coeff_injective (Finsupp.ext fun k => hf ?_)
  have := congrArg (fun q => q.coeff k) h
  simpa only [coeff_mapRingHom] using this

theorem mapRingHom_comp {S T W : Type u} [CommRing S] [CommRing T] [CommRing W] (f : T →+* W) (g : S →+* T)
    (q : AddMonoidAlgebra S (Fin r → ℤ)) :
    mapRingHom _ f (mapRingHom _ g q) = mapRingHom _ (f.comp g) q := by
  refine coeff_injective (Finsupp.ext fun k => ?_)
  simp only [coeff_mapRingHom, RingHom.comp_apply]

theorem exists_ringHom_residueField_laurent_of_injective {A S K₂ : Type u} [CommRing A] [CommRing S] [IsLocalRing S] [Field K₂]
    (Ψ : AddMonoidAlgebra S (Fin r → ℤ) →+* K₂) (hinj : Function.Injective Ψ) (j : A →+* K₂)
    (hj : ∀ a, j a ∈ Ψ.range) :
    ∃ ψ : A →+* AddMonoidAlgebra (IsLocalRing.ResidueField S) (Fin r → ℤ),
      ∀ a g, Ψ g = j a → ψ a = mapRingHom _ (IsLocalRing.residue S) g := by
  let eqv := RingEquiv.ofBijective Ψ.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), Ψ.rangeRestrict_surjective⟩
  refine ⟨(mapRingHom _ (IsLocalRing.residue S)).comp (eqv.symm.toRingHom.comp (j.codRestrict Ψ.range hj)),
    fun a g hg => ?_⟩
  have key : eqv.symm (j.codRestrict Ψ.range hj a) = g := by
    rw [RingEquiv.symm_apply_eq]; exact Subtype.ext hg.symm
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, key]

theorem laurentMonomial_div {F : Type u} [Field F] (u v : Fin r → F) (k : Fin r → ℤ) :
    laurentMonomial u k / laurentMonomial v k = laurentMonomial (fun j => u j / v j) k := by
  simp only [laurentMonomial, div_zpow, Finset.prod_div_distrib]
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem residue_eq_zero_iff_not_isUnitIn (hb : ChartAxioms Λ) (R : Subalgebra Λ K) [IsLocalRing R] (c : R) :
    IsLocalRing.residue R c = 0 ↔ ¬ IsUnitIn R (c : K) := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hb.isU_iff]
end

section
variable {K₁ K₂ : Type u} [Field K₁] [Field K₂] [Algebra K₁ K₂] {r : ℕ}

abbrev chartCoordinates (x : Fin r → K₁) (lam : Fin r → K₂) : Fin r → K₂ := fun j => algebraMap K₁ K₂ (x j)⁻¹ * lam j

theorem torusFiberCoords_eq_chartCoordinates (x : Fin r → K₁) (lam : Fin r → K₂) : torusFiberCoords x lam = chartCoordinates x lam :=
  funext fun j => by simp only [torusFiberCoords, chartCoordinates, map_inv₀, div_eq_inv_mul]
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes

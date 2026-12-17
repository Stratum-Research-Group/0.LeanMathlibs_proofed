import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsUnitJacobianMinor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FrobeniusMinor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FieldFormallySmooth
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PuncturedSpectrumJacobson
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BaseModPPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UnitJacobianMinorCases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusOpenness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitJacobianMinor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong projectiveClosure)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (evalAffineChart dehomogenize)
universe u

theorem jacobianMinor_natAdd {Λ : Type u} [CommRing Λ] {e m N c : ℕ} (D : Fin (e + m) → Derivation ℤ Λ Λ)
    (G : Fin c → MvPolynomial (Fin N) Λ) (sel : Fin c → Fin (m + N)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor (fun i : Fin m => D (Fin.natAdd e i)) G sel =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D G (fun a => Fin.cast (Nat.add_assoc e m N).symm (Fin.natAdd e (sel a))) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor
  congr 1
  ext a k
  simp only [Matrix.of_apply]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.derivativeRow
  generalize sel a = x
  induction x using Fin.addCases with
  | left i =>
    have h : Fin.cast (Nat.add_assoc e m N).symm (Fin.natAdd e (Fin.castAdd N i)) =
        Fin.castAdd N (Fin.natAdd e i) :=
      Fin.ext (by simp)
    rw [h, Fin.append_left, Fin.append_left]
  | right j =>
    have h : Fin.cast (Nat.add_assoc e m N).symm (Fin.natAdd e (Fin.natAdd m j)) =
        Fin.natAdd (e + m) j :=
      Fin.ext (by simp; omega)
    rw [h, Fin.append_right, Fin.append_right]

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsUnitJacobianMinor_of_existsMinorNotMem (h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ExistsJacobianMinorNotMemOfPNotMem.{u} p) (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ExistsFrobeniusMinorNotMemOfPMem.{u} p) :
    ExistsUnitJacobianMinor Λ p κ red s t φ := by
  intro hB D hD S c fd a ha
  have hRY : S.wY.R ∈ S.FY.X := (S.near.1 (Set.mem_singleton _)).1.1
  have hRP : S.wY.R ∈ projectiveClosure (k := Λ) S.s := S.isOpenInProjectiveSpace.2.1.1 hRY
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hRP
  obtain ⟨P, hPp, hRe⟩ := hb
  have : IsLocalRing S.wY.R := hRe ▸ AdjoinInverseChart.isLocalRing_localizationAt hPp
  have hsa : S.s a ≠ 0 := S.isOpenInProjectiveSpace.1 a
  let ψ : MvPolynomial (Fin S.N) Λ →ₐ[Λ] S.wY.R :=
    MvPolynomial.aeval (fun i => (⟨S.s (a.succAbove i) / S.s a, ha _⟩ : S.wY.R))
  have hψ : ∀ f, ((ψ f : S.wY.R) : S.KY) = evalAffineChart S.s a f := by
    intro f
    show S.wY.R.val (ψ f) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  let Q : Ideal (MvPolynomial (Fin S.N) Λ) := Ideal.comap ψ (IsLocalRing.maximalIdeal S.wY.R)
  have hQ : Q.IsPrime := by
    have := (IsLocalRing.maximalIdeal.isMaximal S.wY.R).isPrime
    exact Ideal.comap_isPrime ψ _
  have memQ : ∀ f, f ∈ Q ↔ ¬ IsUnitIn S.wY.R (evalAffineChart S.s a f) := by
    intro f
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hψ, AdjoinInverseChart.isUnitIn_coe_iff]
  let G : Fin c → MvPolynomial (Fin S.N) Λ := fun k => dehomogenize a (fd.P k)
  have hG : ∀ k, evalAffineChart S.s a (G k) = MvPolynomial.aeval S.s (fd.P k) / S.s a ^ fd.d := by
    intro k
    rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MinorsAndDehomogenization.evalAffineChart_dehomogenize S.s a hsa, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MinorsAndDehomogenization.aeval_div_eq_div_pow_of_isHomogeneous _ (fd.hom k)]
  obtain ⟨hle, -, -⟩ := S.hover
  have hGQ : ∀ k, G k ∈ Q := by
    intro k
    rw [memQ, hG]
    intro hu
    have hmem : MvPolynomial.aeval S.s (fd.P k) / S.s a ^ fd.d ∈ formIdeal S.s fd.d (fd.P k) S.wY.R :=
      Submodule.subset_span ⟨a, ha, rfl⟩
    have hmem' : MvPolynomial.aeval S.s (fd.P k) / S.s a ^ fd.d ∈
        spanIn S.wY.R (⋃ i, formIdeal S.s fd.d (fd.P i) S.wY.R) :=
      Submodule.subset_span (Set.mem_iUnion.2 ⟨k, hmem⟩)
    rw [fd.gen] at hmem'
    exact hmem'.2 ⟨hle hu.1, hu.2.1, hle hu.2.2⟩
  have hInd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.IsIndependentAt Q G := by
    intro l h hh hs k
    have hsq : ψ (h * ∑ k, l k * G k) ∈ (IsLocalRing.maximalIdeal S.wY.R) ^ 2 :=
      Ideal.le_comap_pow ψ 2 hs
    have hspan := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MinorsAndDehomogenization.coe_mem_spanIn_mul_nonUnitsIn_of_mem_maximalIdeal_sq hsq
    rw [hψ] at hspan
    have key := fd.indep a ha (fun k => evalAffineChart S.s a (h * l k)) (fun k => by rw [← hψ]; exact (ψ _).2) (by
      convert hspan using 1
      simp only [map_mul, map_sum, Finset.mul_sum, hG, G, mul_assoc]) k
    rw [memQ]
    intro hu
    have hhU : IsUnitIn S.wY.R (evalAffineChart S.s a h) := not_not.1 (mt (memQ h).2 hh)
    apply key.2
    rw [map_mul]
    exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MinorsAndDehomogenization.isUnitIn_mul hhU hu
  refine ⟨fun hpU => ?_, fun hpU dF hdF => ?_⟩
  · obtain ⟨sel, hsel⟩ := h0 Λ κ red e m s t φ hB D hD S.N c Q hQ
      (by rw [memQ, map_natCast]; exact not_not.2 hpU) G hGQ hInd
    refine ⟨fun a => Fin.cast (Nat.add_assoc e m S.N).symm (Fin.natAdd e (sel a)), ?_⟩
    have h := not_not.1 (mt (memQ _).2 hsel)
    rw [jacobianMinor_natAdd D G sel] at h
    exact h
  · obtain ⟨sel, hsel⟩ := hP Λ κ red e m s t φ hB D hD S.N c Q hQ
      (by rw [memQ, map_natCast]; exact hpU) G hGQ hInd dF hdF
    exact ⟨sel, not_not.1 (mt (memQ _).2 hsel)⟩

theorem existsUnitJacobianMinor_of_regularLocusOpenOfBase (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.RegularLocusOpenOfBase.{u} p) : ExistsUnitJacobianMinor Λ p κ red s t φ :=
  existsUnitJacobianMinor_of_existsMinorNotMem Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.existsJacobianMinorNotMemOfPNotMem_of_regularLocusOpenOfBase p hR)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.existsFrobeniusMinorNotMemOfPMem_of_fieldFormallySmoothOverZMod p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.fieldFormallySmoothOverZMod p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.baseModPHasPBasis p))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitJacobianMinor

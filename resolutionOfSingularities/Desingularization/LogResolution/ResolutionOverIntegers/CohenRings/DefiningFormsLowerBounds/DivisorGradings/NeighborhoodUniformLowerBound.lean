import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartOpenness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsUnitJacobianMinor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.GaussPoints.FrobeniusLiftExpansion.FermatQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.UniformLowerBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift (IsDualToCoordinates)

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_p_mul_eq_expand_map_sub_pow (hB : FrobeniusLiftBase Λ p κ red s t φ) {N : ℕ} (g : MvPolynomial (Fin N) Λ) :
    ∃ d : MvPolynomial (Fin N) Λ,
      (p : MvPolynomial (Fin N) Λ) * d = MvPolynomial.expand p (MvPolynomial.map φ g) - g ^ p := by
  haveI := hB.isDomain
  haveI := hB.charZero
  have hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x := fun x => dvd_sub_comm.1 (hB.frob_lift x)
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors.FermatQuotient.dvd_expandMap_sub_pow (N := N) hF g
  exact ⟨d, by rw [← hd, Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors.FermatQuotient.expandMap_apply]⟩

theorem exists_isOpen_existsMinorValuationGt (hCF : FormIdealNormContinuous Λ p κ red s t φ) (hCG : ExistsUnitJacobianMinor Λ p κ red s t φ)
    (hCS : SupportInChartOfCentred Λ p κ red s t φ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (D : Fin (e + m) → Derivation ℤ Λ Λ)
    (hD : IsDualToCoordinates s t D) (S : EmbeddedPointData.{u} Λ p e t) {c : ℕ} (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) (b0 : Fin (S.N + 1))
    (hb0 : IsCentredInChart S S.w b0) (a : Fin (S.N + 1)) :
    ∃ r : ℝ, 0 < r ∧ ∃ O : Set (LocalSeminorm Λ S.K), @IsOpen _ S.F.topology O ∧ S.w ∈ O ∧ ∀ w₀ ∈ O, w₀ ∈ S.F.normSphere →
      IsCentredInChart S w₀ a → ExistsMinorValuationGt φ D S fd a r w₀ := by
  by_cases ha : IsCentredInChart S S.w a
  · have hsupp : ∀ b, S.s b / S.s a ∈ S.wY.R := hCS hB S a ha
    obtain ⟨hJ, hDm⟩ := hCG hB D hD S c fd a hsupp
    by_cases hp : IsUnitIn S.wY.R (p : S.KY)
    · obtain ⟨sel, hsel⟩ := hJ hp
      obtain ⟨r, hr, O, hO, hwO, hOP⟩ := exists_isOpen_lt_seminorm_evalAffineChart hCF hB S a ha _ hsel
      exact ⟨r, hr, O, hO, hwO, fun w₀ h1 h2 h3 => Or.inl ⟨hp, sel, hOP w₀ h1 h2 h3⟩⟩
    · choose dF hdF using fun k => exists_p_mul_eq_expand_map_sub_pow hB (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize a (fd.P k))
      obtain ⟨sel, hsel⟩ := hDm hp dF hdF
      obtain ⟨r, hr, O, hO, hwO, hOP⟩ := exists_isOpen_lt_seminorm_evalAffineChart hCF hB S a ha _ hsel
      exact ⟨r, hr, O, hO, hwO, fun w₀ h1 h2 h3 => Or.inr ⟨hp, dF, hdF, sel, hOP w₀ h1 h2 h3⟩⟩
  · obtain ⟨O, hO, hwO, hOP⟩ := exists_isOpen_not_isCentredInChart hCF hB S a ha b0 hb0
    exact ⟨1, one_pos, O, hO, hwO, fun w₀ h1 h2 h3 => absurd h3 (hOP w₀ h1 h2)⟩

theorem exists_subset_nbhd_uniform_lower_bound (hCF : FormIdealNormContinuous Λ p κ red s t φ) (hCG : ExistsUnitJacobianMinor Λ p κ red s t φ)
    (hCC : ExistsCentredChart Λ p κ red s t φ) (hCS : SupportInChartOfCentred Λ p κ red s t φ) (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (D : Fin (e + m) → Derivation ℤ Λ Λ) (hD : IsDualToCoordinates s t D) (S : EmbeddedPointData.{u} Λ p e t) {c : ℕ} (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c)
    (C : Set (LocalSeminorm Λ S.K)) (hC : S.IsNhd C) :
    ∃ C' ⊆ C, S.IsNhd C' ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ w₀ ∈ C', ∃ b, IsCentredInChart S w₀ b ∧ ExistsMinorValuationGtWithNormPLtPow φ D S fd b δ₀ w₀ := by
  letI := S.F.topology
  obtain ⟨b0, hb0⟩ := hCC hB S S.w S.hw
  choose r hr O hO hwO hOP using exists_isOpen_existsMinorValuationGt hCF hCG hCS hB D hD S fd b0 hb0
  set δ₁ := Finset.univ.inf' Finset.univ_nonempty r
  have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff _).2 (fun a _ => hr a)
  set δ₀ := min 1 δ₁
  have hδ₀ : 0 < δ₀ := lt_min one_pos hδ₁
  have hδt : ∀ a, δ₀ ≤ r a := fun a => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ a))
  obtain ⟨Op, hOp, hwOp, hOpP⟩ : ∃ Op : Set (LocalSeminorm Λ S.K), IsOpen Op ∧ S.w ∈ Op ∧ (¬ IsUnitIn S.wY.R (p : S.KY) →
      ∀ w₀ ∈ Op, w₀ ∈ S.F.normSphere → ∀ b', IsCentredInChart S w₀ b' → w₀.v (p : S.K) < δ₀ ^ p) := by
    by_cases hp : IsUnitIn S.wY.R (p : S.KY)
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun h => absurd hp h⟩
    · obtain ⟨Op, h1, h2, h3⟩ := exists_isOpen_seminorm_p_lt hCF hB S hp b0 hb0 (pow_pos hδ₀ p)
      exact ⟨Op, h1, h2, fun _ => h3⟩
  obtain ⟨hCL, hwC, UC, hUC, hwUC, hUCsub⟩ := hC
  refine ⟨C ∩ ((⋂ a, O a) ∩ Op), Set.inter_subset_left, ⟨fun w h => hCL h.1, ⟨hwC, Set.mem_iInter.2 hwO, hwOp⟩,
    UC ∩ ((⋂ a, O a) ∩ Op), hUC.inter ((isOpen_iInter_of_finite hO).inter hOp), ⟨hwUC, Set.mem_iInter.2 hwO, hwOp⟩,
    fun w h => ⟨hUCsub ⟨h.1.1, h.2⟩, h.1.2⟩⟩, δ₀, hδ₀, min_le_left _ _, ?_⟩
  intro w₀ hw₀
  have hL := hCL hw₀.1
  obtain ⟨b, hb⟩ := hCC hB S w₀ hL
  refine ⟨b, hb, ?_⟩
  rcases hOP b w₀ (Set.mem_iInter.1 hw₀.2.1 b) hL hb with ⟨hp, sel, y, hy, hv⟩ | ⟨hp, dF, hdF, sel, y, hy, hv⟩
  · exact Or.inl ⟨hp, sel, y, hy, lt_of_le_of_lt (hδt b) hv⟩
  · exact Or.inr ⟨hp, dF, hdF, sel, y, hy, lt_of_le_of_lt (hδt b) hv, hOpP hp w₀ hw₀.2.2 hL b hb⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.UniformLowerBound

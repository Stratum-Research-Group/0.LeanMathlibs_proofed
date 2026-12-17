import Foliation.AllRanks.Local.LieAlgebroid.ImageNotContinuousCases
import Foliation.AllRanks.Local.LieAlgebroid.LieAlgebroidFrame
import Foliation.AllRanks.Local.LieAlgebroid.DerivationOrder
import Foliation.AllRanks.Local.TerminalCase.NewBoundaryCompletion
import Foliation.AllRanks.Local.TerminalCase.HomogeneousDecompositionOfNormalisation
import Foliation.AllRanks.Local.Splitting.UnconditionalSplittingStatements

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Splitting in

def CyclicSlopesExceedPhi {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] (A : Splitting.AlgebroidData k Ω) (N : Splitting.AlgebroidModule A)
    (g : Fin A.ρ → Ω) : Prop :=
  ∀ (d : ℕ) (Em : Matrix (Fin d) (Fin N.rank) Ω) (Bs : Matrix (Fin d) (Fin d) Ω), 0 < d →
    LinearIndependent Ω Em → Statement.entrywiseDeriv (A.anchor g) Em + Em * N.connMatrixAt g = Bs * Em →
    ∀ v α : Fin d → Ω, Splitting.IsCyclicVectorData (A.anchor g) Bs v α → A.anchorOrder g < Splitting.cyclicSlope α

section

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem isHomogeneousOfDegree_zero' (β : Fin D.numBoundary → ℤ) : IsHomogeneousOfDegree D β 0 := ⟨0, D.K.zero_mem, by simp⟩

theorem isHomogeneousOfDegree_add {β : Fin D.numBoundary → ℤ} {z w : E} (hz : IsHomogeneousOfDegree D β z) (hw : IsHomogeneousOfDegree D β w) :
    IsHomogeneousOfDegree D β (z + w) := by
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  exact ⟨a + b, D.K.add_mem ha hb, by ring⟩

theorem isHomogeneousOfDegree_mul_left_of_mem {β : Fin D.numBoundary → ℤ} {c z : E} (hc : c ∈ D.K) (hz : IsHomogeneousOfDegree D β z) : IsHomogeneousOfDegree D β (c * z) := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨c * a, D.K.mul_mem hc ha, by ring⟩

theorem isHomogeneousOfDegree_of_shift (hn0 : ∀ i, D.n i ≠ 0) {β a : Fin D.numBoundary → ℤ} (ha : laurentMonomial D.n a ∈ D.K) {z : E}
    (hz : IsHomogeneousOfDegree D (β + a) z) : IsHomogeneousOfDegree D β z := by
  obtain ⟨k₀, hk, rfl⟩ := hz
  refine ⟨k₀ * laurentMonomial D.n a, D.K.mul_mem hk ha, ?_⟩
  rw [laurentMonomial_add_eq_mul hn0]
  ring

theorem isHomogeneousDerivation_zero_of_gradingDegree (hn0 : ∀ i, D.n i ≠ 0) {al : Fin D.numBoundary → ℤ} {X : Derivation k E E}
    (hX : IsHomogeneousDerivation D al X) (hd : gradingDegree D al = 0) : IsHomogeneousDerivation D 0 X := by
  have h0 : gradingDegree D al = gradingDegree D 0 := by
    rw [hd]; unfold gradingDegree; exact (QuotientAddGroup.mk_zero _).symm
  have hm : laurentMonomial D.n (al - 0) ∈ D.K := laurentMonomial_sub_mem_K_of_gradingDegree_eq hn0 h0
  rw [sub_zero] at hm
  intro β z hz
  rw [add_zero]
  exact isHomogeneousOfDegree_of_shift hn0 hm (hX β z hz)

theorem isHomogeneousDerivation_zero_sum_smul {c : Fin ρ → E} {X : Fin ρ → Derivation k E E} (hc : ∀ j, c j ∈ D.K)
    (hX : ∀ j, c j ≠ 0 → IsHomogeneousDerivation D 0 (X j)) : IsHomogeneousDerivation D 0 (∑ j, c j • X j) := by
  classical
  intro β z hz
  rw [derivation_sum_smul_apply]
  refine Finset.sum_induction _ (IsHomogeneousOfDegree D (β + 0)) (fun a b ha hb => isHomogeneousOfDegree_add ha hb) (isHomogeneousOfDegree_zero' _) ?_
  intro j _
  by_cases h : c j = 0
  · rw [h, zero_mul]; exact isHomogeneousOfDegree_zero' _
  · exact isHomogeneousOfDegree_mul_left_of_mem (hc j) (hX j h β z hz)

theorem exists_lift_coeffs_of_residues (hV : D.IsValidWithoutGoodOrDensity n ρ) (ch : FrameAndBasisChoice D ρ) (g : Fin ρ → Ω) (hgK : ∀ j, g j ∈ D.residueField)
    (hg0 : ∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) :
    ∃ c : Fin ρ → E, (∀ j, c j ∈ D.boundaryNormalization) ∧ (∀ j, IsResidue D (c j) (g j)) ∧ (∀ j, c j ∈ D.K) ∧
      (∀ j, ch.basisDegreeClass j ≠ 0 → c j = 0) := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  have hone : (1 : D.A) ∉ D.supportPrime := fun h => hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hpair : ∀ j, ∃ a b : D.A, b ∉ D.supportPrime ∧ g j = D.ρ a / D.ρ b ∧ (ch.basisDegreeClass j ≠ 0 → a = 0) := by
    intro j
    by_cases hd : ch.basisDegreeClass j = 0
    · obtain ⟨a, b, hb, he⟩ := exists_frac_of_mem_KT hV (hgK j)
      exact ⟨a, b, hb, he, fun h => absurd hd h⟩
    · exact ⟨0, 1, hone, by rw [hg0 j hd, map_zero, zero_div], fun _ => rfl⟩
  choose a b hb he ha0 using hpair
  refine ⟨fun j => (a j : E) / (b j : E), fun j => frac_mem_boundaryNormalization hV _ _ (hb j),
    fun j => by rw [he j]; exact isResidue_frac hV _ _ (hb j),
    fun j => D.K.div_mem (TowerCharts.mem_K_of_mem_A hV (a j).2) (TowerCharts.mem_K_of_mem_A hV (b j).2), fun j hd => ?_⟩
  simp only [ha0 j hd, ZeroMemClass.coe_zero, zero_div]

end

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting TerminalCase LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem exists_isFoliationLogDerivation_lift_of_rational_degree_zero {ch : FrameAndBasisChoice D ρ} (hok : ch.IsAdmissible n) (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength)
    (hbd : bd.IsOfChoice ch) (g : Fin ρ → Ω) (hgK : ∀ j, g j ∈ D.residueField) (hg0 : ∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) :
    ∃ X : Derivation k E E, IsHomogeneousDerivation D 0 X ∧ IsFoliationLogDerivation D X ∧ HasResidueCoordinates D ch.basis X g ∧ IsResidueDerivation D X (bd.toAlgebroid.anchor g) := by
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  have hn0 : ∀ i, D.n i ≠ 0 := fun i => n_ne_zero_of_isValidWithoutGoodOrDensity hV i
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  obtain ⟨c, hcO, hres, hcK, hc0⟩ := exists_lift_coeffs_of_residues hV ch g hgK hg0
  refine ⟨∑ j, c j • ch.basis j, ?_, ?_, ⟨c, hcO, rfl, hres⟩, ?_⟩
  · refine isHomogeneousDerivation_zero_sum_smul hcK fun j hcj => isHomogeneousDerivation_zero_of_gradingDegree hn0 (hok.isHomogeneousBasis.isHomogeneous j) ?_
    by_contra hd
    exact hcj (hc0 j hd)
  · exact Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_sum _ _ fun j _ => Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_smul (hcO j) (hok.isHomogeneousBasis.inTTxi j)
  · have h := isResidueDerivation_sum_smul hV Finset.univ c ch.basis bd.anchor hcO (fun j => (hok.isHomogeneousBasis.inTTxi j).2.1) hbd.isResidueDerivation
    have he : (∑ j, sharpResidue D (c j) • bd.anchor j) = bd.toAlgebroid.anchor g := by
      show (∑ j, sharpResidue D (c j) • bd.anchor j) = ∑ j, g j • bd.anchor j
      exact Finset.sum_congr rfl fun j _ => by rw [sharpResidue_eq hV (hcO j) (hres j)]
    rw [he] at h
    exact h

theorem slope_inequalities_of_anchorOrder_lt_tau [CharZero k] (h4 : ResidueConnectionsFlat.{u}) {ch : FrameAndBasisChoice D ρ} (hok : ch.IsAdmissible n) (hIm : ImageLiesInContinuous D)
    (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength) (hbd : bd.IsOfChoice ch) (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule)
    (hT₁ : T₁.IsTurrittin ch.frameOfResidueField) (hT₂ : T₂.IsTurrittin ch.frameOfResidueField) (g : Fin ρ → Ω) (hlt : bd.toAlgebroid.anchorOrder g < tauSeminorm ch.frameOfResidueField T₁ T₂ g) :
    bd.toAlgebroid.IsLieRinehart ∧ bd.firstNormalModule.IsFlat ∧ bd.secondNormalModule.IsFlat ∧ bd.toAlgebroid.anchorOrder g < bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g ∧
      CyclicSlopesExceedPhi bd.toAlgebroid bd.firstNormalModule g ∧ CyclicSlopesExceedPhi bd.toAlgebroid bd.secondNormalModule g := by
  obtain ⟨-, -, -, hb, -⟩ := lieAlgebroidFrameDecomposition.{u} k Ω E n ρ D ch hok hIm
  obtain ⟨-, -, ha, hs, hanti, hbrk, hjac, -, -⟩ := hb bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
  have hab := derivationOrder_and_boundaryBracket.{u}.2 k Ω E n ρ D ch hok hIm bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
  obtain ⟨-, -, hfl⟩ := h4 k Ω E n ρ D ch hok hIm bd.anchor hbd.isResidueDerivation
  obtain ⟨-, -, hf1, hf2, -⟩ := hfl bd hbd
  have hA : bd.toAlgebroid.IsLieRinehart := ⟨ha, hs, hanti, hbrk, hab, hjac⟩
  obtain ⟨hhor, hs1, hs2⟩ :=
    (bothConnMatricesAboveAnchorOrder_iff_anchorOrder_lt_tauSeminorm D.residueField ch.frameOfResidueField hok.isStandardFrame bd.toAlgebroid bd.firstNormalModule bd.secondNormalModule T₁ T₂ hA hf1 hf2 hT₁ hT₂ g).2 hlt
  exact ⟨hA, hf1, hf2, hhor,
    fun d Em Bs hd hli hst v α hcy => anchorOrder_lt_cyclicSlope_of_stable D.residueField ch.frameOfResidueField hok.isStandardFrame bd.toAlgebroid hA bd.firstNormalModule g hhor hs1 d Em Bs hd hli hst v α hcy,
    fun d Em Bs hd hli hst v α hcy => anchorOrder_lt_cyclicSlope_of_stable D.residueField ch.frameOfResidueField hok.isStandardFrame bd.toAlgebroid hA bd.secondNormalModule g hhor hs2 d Em Bs hd hli hst v α hcy⟩

theorem anchorOrder_lt_anchorOrderOnBase_and_derivParamLogResidue_of_lt_hor {K : IntermediateField k Ω} (F : MonomialFrame K) (A : AlgebroidData k Ω) (g : Fin A.ρ → Ω)
    (h : A.anchorOrder g < A.horizontalOrder F g) : A.anchorOrder g < A.anchorOrderOnBase F g ∧ ∀ i, A.anchorOrder g < addVal (A.boundaryCoeffApply g i) := by
  refine ⟨lt_of_lt_of_le h (min_le_left _ _), fun i => lt_of_lt_of_le h ?_⟩
  exact le_trans (min_le_right _ _) (iInf_le _ i)

end Foliation.AllRanks.Local.LieAlgebroid

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparableResidueAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPolynomial IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem LogCoordinatesWithResidueBasis.algebraicIndependent_residue_of_isUnitIn_aeval {K' : Type u} [Field K'] [Algebra k K'] (S : Subalgebra vk.integer K') [IsLocalRing S]
    (F : Type u) [Field F] [Algebra vk.integer F] [Algebra F (ResidueField S)] [IsScalarTower vk.integer F (ResidueField S)]
    (hL : ∀ (σ : Type) (q : MvPolynomial σ F), ∃ (a : F) (q₀ : MvPolynomial σ vk.integer), a ≠ 0 ∧
      map (algebraMap vk.integer F) q₀ = C a * q) {n : ℕ} (w : Fin n → S)
    (hU : ∀ p : MvPolynomial (Fin n) k, IsPrimitive vk p → IsUnitIn S (aeval (fun j => (w j : K')) p)) :
    AlgebraicIndependent F (fun j => residue S (w j)) := by
  rw [algebraicIndependent_iff]
  intro P hP; by_contra hne
  obtain ⟨a, p, ha, hp⟩ := hL _ P
  have h0 : aeval (fun j => residue S (w j)) p = 0 := by
    rw [← CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_map_algebraMap (B := F), hp, map_mul, hP, mul_zero]
  have hne' : map (algebraMap vk.integer F) p ≠ 0 := by
    rw [hp]; exact mul_ne_zero (fun h => ha (C_injective (Fin n) F (by rw [h, C_0]))) hne
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hne'
  rw [coeff_map] at hm
  have hm' : CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants S (p.coeff m) ≠ 0 := by
    intro h; apply hm
    have h1 : algebraMap vk.integer (ResidueField S) (p.coeff m) = 0 := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_apply vk.integer F (ResidueField S)] at h1
    exact (map_eq_zero (algebraMap F (ResidueField S))).1 h1
  rw [CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstants_ne_zero_iff] at hm'
  have hc : ∀ l, vk ((map (algebraMap vk.integer k) p).coeff l) ≤ 1 := fun l => by
    rw [coeff_map]; exact (p.coeff l).2
  obtain ⟨c, hc0, hc1, hc2⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_isPrimitive_of_isUnitIn_coeff S (map (algebraMap vk.integer k) p) hc m
    (by rw [coeff_map]; exact hm')
  have hu := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.isUnitIn_mul S hc1 (hU _ hc2)
  rw [CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.algebraMap_mul_aeval_C_inv_mul _ hc0, ExistsHomogeneousLogCoord.aeval_map_algebraMap_coe, ExistsHomogeneousLogCoord.isUnitIn_iff_residue_ne_zero, ExistsHomogeneousLogCoord.residue_aeval] at hu
  exact hu h0

theorem logCoordinatesWithResidueBasis : LogCoordinatesWithResidueBasis vk := by
  intro K K' _ _ _ _ i R₀ S ν d W hR₀ hS hmap hν hH1 hH2 hW hsep πS c
  have := LogCoordinatesWithResidueBasis.isLocalRing_of_isLocalSubalgebra S hS
  have hmemW : ∀ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ∈ S := fun j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa using hν.1
    · simpa using hmap ⟨W l, (by simpa using (hW.1 (X l) (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.isPrimitive_X l)).1), rfl⟩
  set w : Fin (d + 1) → S := fun j => ⟨_, hmemW j⟩ with hwdef
  have hw : ∀ j, (w j : K') = (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j := fun j => rfl
  have hU : ∀ p : MvPolynomial (Fin (d + 1)) k, IsPrimitive vk p → IsUnitIn S (aeval (fun j => (w j : K')) p) :=
    fun p hp => LogCoordinatesWithResidueBasis.isUnitIn_aeval_cons_of_isPrimitive i R₀ S ν W hH1 hW p hp
  have hResidueBasis : IsResidueTranscendenceBasis S (fun j => (w j : K')) ∧
      ∀ f ∈ S, ∃ q : MvPolynomial (Option (Fin (d + 1))) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
        aeval (fun o => Option.elim o f (fun j => (w j : K'))) q ∈ nonunitsIn S ∧
        IsUnitIn S (aeval (fun o => Option.elim o f (fun j => (w j : K'))) (pderiv none q)) := by
    by_cases hk : ∀ c : k, algebraMap k K' c ∈ S
    · letI : Algebra k (ResidueField S) := ((residue S).comp (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.constantsHom S hk)).toAlgebra
      haveI : IsScalarTower vk.integer k (ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
      have hL : ∀ (σ : Type) (q : MvPolynomial σ k), ∃ (a : k) (q₀ : MvPolynomial σ vk.integer), a ≠ 0 ∧
          map (algebraMap vk.integer k) q₀ = C a * q := fun σ q => by
        by_cases hq : q = 0
        · exact ⟨1, 0, one_ne_zero, by simp [hq]⟩
        · obtain ⟨c, hc, -, hP⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_isPrimitive_C_inv_mul (vk := vk) q hq
          obtain ⟨q₀, h⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_map_eq_of_valuation_coeff_le_one _ hP.1
          exact ⟨c⁻¹, q₀, inv_ne_zero hc, h⟩
      exact ExistsHomogeneousLogCoord.isResidueTranscendenceBasis_of_algebraicIndependent_residue S k hL w (LogCoordinatesWithResidueBasis.algebraicIndependent_residue_of_isUnitIn_aeval vk S k hL w hU)
        (LogCoordinatesWithResidueBasis.isSeparable_adjoin_residue i R₀ S k ν W hmap hν hH1 hH2 hsep w hw)
    · letI : Algebra vk.integer (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk) := (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField S hk).toAlgebra
      haveI : IsScalarTower vk.integer (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk) (ResidueField S) :=
        IsScalarTower.of_algebraMap_eq (fun x => rfl)
      have hL : ∀ (σ : Type) (q : MvPolynomial σ (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk)), ∃ (a : CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk)
          (q₀ : MvPolynomial σ vk.integer), a ≠ 0 ∧
          map (algebraMap vk.integer (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk)) q₀ = C a * q := fun σ q => by
        obtain ⟨q₀, h⟩ := map_surjective (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField S hk) (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.toResidueConstantsField_surjective S hk) q
        exact ⟨1, q₀, one_ne_zero, by rw [map_one, one_mul]; exact h⟩
      exact ExistsHomogeneousLogCoord.isResidueTranscendenceBasis_of_algebraicIndependent_residue S (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk) hL w (LogCoordinatesWithResidueBasis.algebraicIndependent_residue_of_isUnitIn_aeval vk S _ hL w hU)
        (LogCoordinatesWithResidueBasis.isSeparable_adjoin_residue i R₀ S (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.residueConstantsField S hk) ν W hmap hν hH1 hH2 hsep w hw)
  obtain ⟨hres, hsep'⟩ := hResidueBasis
  have hd : c.d = d + 1 := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.card_eq_of_isResidueTranscendenceBasis S c.W _ c.res hres
  have hdim : Algebra.trdeg k K' = ((c.r + c.c + (d + 1) : ℕ) : Cardinal) := by rw [← hd]; exact c.dim
  let c' : LogCoordinates S πS :=
    { c with d := d + 1, W := fun j => (w j : K'), res := hres, sep := hsep', dim := hdim }
  exact ⟨hd, c', rfl, rfl, rfl, fun a => rfl, fun a => rfl, fun a => rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

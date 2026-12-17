import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BasisTorusInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

lemma coeff_oneAddXUnit_zpow_mem_subfield (L : Subfield K) (n : ℤ) (d : Fin 1 →₀ ℕ) :
    coeff d ((oneAddXUnit 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) ∈ L := by
  classical
  have h1X : ∀ d, coeff d (1 + X 0 : MvPowerSeries (Fin 1) K) ∈ L := by
    intro d
    rw [map_add, coeff_one, coeff_X]
    refine L.add_mem ?_ ?_ <;> split_ifs <;> first | exact L.one_mem | exact L.zero_mem
  refine units_zpow_induction (fun F => ∀ d, coeff d F ∈ L) ?_ ?_ (oneAddXUnit 0) h1X ?_ n d
  · intro d
    rw [coeff_one]
    split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  · intro F G hF hG d
    rw [coeff_mul]
    exact L.sum_mem fun q _ => L.mul_mem (hF _) (hG _)
  · exact coeff_inv_mem L h1X

lemma closure_homogeneous_eq_top : Subfield.closure {h : K | ∃ l, h ∈ G.pc l} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsup : ∀ y ∈ ⨆ l, G.pc l, y ∈ Subfield.closure {h : K | ∃ l, h ∈ G.pc l} := by
    intro y hy
    refine Submodule.iSup_induction G.pc
      (motive := fun y => y ∈ Subfield.closure {h : K | ∃ l, h ∈ G.pc l}) hy ?_
      (Subfield.zero_mem _) ?_
    · intro l z hz
      exact Subfield.subset_closure ⟨l, hz⟩
    · intro y z hy hz
      exact Subfield.add_mem _ hy hz
  obtain ⟨p, hp, q, hq, -, rfl⟩ := G.frac x
  exact Subfield.div_mem _ (hsup p hp) (hsup q hq)

theorem mapsFieldOfDefinitionToPowerSeries_basisTorus (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : MapsFieldOfDefinitionToPowerSeries vk (basisTorus G hB a) := by
  classical
  obtain ⟨K₁, h1⟩ := hlev
  obtain ⟨S, hS⟩ := h1.fg
  have hF : ∀ s : K, ∃ F : Finset K, (F : Set K) ⊆ {h : K | ∃ l, h ∈ G.pc l} ∧ s ∈ Subfield.closure (F : Set K) :=
    fun s => exists_finset_subset_mem_closure (by rw [closure_homogeneous_eq_top G]; exact Subfield.mem_top s)
  choose F hFh hFs using hF
  obtain ⟨C, hK₂, hH⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem h1 (S.biUnion F)
  let K₂ : Subfield K := Subfield.closure ((K₁ : Set K) ∪ algebraMap k K '' (C : Set k))
  have h12 : ∀ f ∈ K₁, f ∈ K₂ := fun f hf => Subfield.subset_closure (Or.inl hf)
  let M : Subfield K := coeffStabilizerSubfield (basisTorus G hB a) (isDeformationMap_basisTorus G hB a) K₂
  have hconst : ∀ c : k, algebraMap k K c ∈ K₂ → algebraMap k K c ∈ M := by
    intro c hc
    refine mem_coeffStabilizerSubfield.mpr fun d => ?_
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact hc
    · exact K₂.zero_mem
  have hhom : ∀ h : K, (∃ l, h ∈ G.pc l) → h ∈ K₂ → h ∈ M := by
    rintro h ⟨l, hl⟩ h2
    refine mem_coeffStabilizerSubfield.mpr fun d => ?_
    obtain ⟨n, hn⟩ := exists_basisTorus_apply_eq_C_mul_zpow G hB a hl
    rw [hn, coeff_C_mul]
    exact K₂.mul_mem h2 (coeff_oneAddXUnit_zpow_mem_subfield K₂ n d)
  have hK₁M : K₁ ≤ M := by
    have hle : Subfield.closure (algebraMap k K '' (DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪ (S : Set K)) ≤ M := by
      rw [Subfield.closure_le]
      rintro x (⟨e, he, rfl⟩ | hx)
      · exact hconst e (h12 _ (by rw [hS]; exact Subfield.subset_closure (Or.inl ⟨e, he, rfl⟩)))
      · have hle : Subfield.closure (F x : Set K) ≤ M := by
          rw [Subfield.closure_le]
          intro h hh
          exact hhom h (hFh x hh)
            (hH h (Finset.mem_biUnion.mpr ⟨x, Finset.mem_coe.mp hx, Finset.mem_coe.mp hh⟩))
        exact hle (hFs x)
    intro f hf
    exact hle (hS ▸ hf)
  have hle : K₂ ≤ M := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨c, hc, rfl⟩)
    · exact hK₁M hx
    · exact hconst c (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩))
  exact ⟨K₂, hK₂, fun f hf => mem_coeffStabilizerSubfield.mp (hle hf)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice

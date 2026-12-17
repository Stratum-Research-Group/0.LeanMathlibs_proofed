import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAlgHomExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ClosedSubfieldHenselianFunction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem mem_of_mem_chart_ring {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem exists_mvPolynomial_eq_of_mem_sup_adjoin {K : IntermediateField k Ω} (Ch : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) {g : Ω}
    (hg : g ∈ Ch.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a)) :
    ∃ p : MvPolynomial (Fin N) K, (∀ d, ((p.coeff d : K) : Ω) ∈ Ch.R) ∧ g = eval₂ (K.val : K →+* Ω) a p := by
  classical
  let G : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
    { carrier := {g | ∃ p : MvPolynomial (Fin N) K, (∀ d, ((p.coeff d : K) : Ω) ∈ Ch.R) ∧ g = eval₂ (K.val : K →+* Ω) a p}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        refine ⟨p * q, fun d => ?_, by rw [eval₂_mul]⟩
        rw [coeff_mul]
        push_cast
        exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hp _) (hq _)
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        refine ⟨p + q, fun d => ?_, by rw [eval₂_add]⟩
        rw [MvPolynomial.coeff_add_apply]; push_cast
        exact Subalgebra.add_mem _ (hp _) (hq _)
      algebraMap_mem' := fun c => by
        refine ⟨C (algebraMap k K c), fun d => ?_, by simp; rfl⟩
        rw [coeff_C]
        split_ifs
        · exact Ch.R.algebraMap_mem c
        · simpa using Ch.R.zero_mem }
  have h1 : Ch.R ≤ G := fun f hf =>
    ⟨MvPolynomial.C ⟨f, mem_of_mem_chart_ring Ch hf⟩, fun d => by
      rw [coeff_C]; split_ifs
      · exact hf
      · simpa using Ch.R.zero_mem, by simp⟩
  have h2 : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a) ≤ G := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨X i, fun d => ?_, by simp⟩
    rw [coeff_X]; split_ifs
    · simpa using Ch.R.one_mem
    · simpa using Ch.R.zero_mem
  exact (sup_le h1 h2) hg

theorem norm_eval₂_le_one {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) {N : ℕ} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) L) (hp : ∀ d, ‖φ (p.coeff d)‖ ≤ 1) : ‖eval₂ (φ : L →+* Ω) a p‖ ≤ 1 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_one₀ (hp d) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))

theorem norm_eval₂_lt_one {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) {N : ℕ} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) L) (hp : ∀ d, ‖φ (p.coeff d)‖ < 1) : ‖eval₂ (φ : L →+* Ω) a p‖ < 1 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support]
  refine norm_sum_lt _ _ zero_lt_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  calc ‖φ (p.coeff d)‖ * ∏ i, ‖a i ^ d i‖ ≤ ‖φ (p.coeff d)‖ * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hp d

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies

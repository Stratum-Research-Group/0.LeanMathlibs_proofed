import Desingularization.LogResolution.StableChartRefinement.LetterWords
import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendAlongGauss
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isIsometricPoint_of_norm_apply_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem preservesValuation_of_norm_apply_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    PreservesValuation (normValuation Ω) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem adjoinTuple_algHom_ext {P Q : adjoinTuple K a →ₐ[k] Ω} (hK : ∀ f : K, P (baseInclusion K a f) = Q (baseInclusion K a f))
    (ha : ∀ i, P ⟨a i, mem_adjoinTuple K a i⟩ = Q ⟨a i, mem_adjoinTuple K a i⟩) : P = Q :=
  algHom_ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl hK ha

theorem val_comp_baseInclusion : (adjoinTuple K a).val.comp (baseInclusion K a) = K.val := by
  ext x; rfl

theorem norm_apply_eq_of_close_on_base (hG : IsGaussTuple (normValuation Ω) K.val a 1) {P Q : adjoinTuple K a →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (hK : ∀ f : K, f ≠ 0 → ‖Q (baseInclusion K a f) - P (baseInclusion K a f)‖ < ‖P (baseInclusion K a f)‖)
    (ha : ∀ i, Q ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.AbsorbingWords.SameGraded (P.comp (baseInclusion K a)) (Q.comp (baseInclusion K a)) := fun f hf => hK f hf
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) hG P hP
  have hGQ := isGaussTuple_of_sameGraded hsg hGP
  have hφ : ∀ x : K, ‖(Q.comp (baseInclusion K a)) x‖ = ‖(x : Ω)‖ := fun x => by
    rw [hsg.norm_eq x]; exact hP _
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl
    (fun _ => by simp) hG hφ hGQ
  have e : ψ = Q := adjoinTuple_algHom_ext (fun f => h1 f) (fun i => by rw [h2, ha])
  rw [← e]; exact h3

theorem exists_isometric_algEquiv_extending (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) {P : adjoinTuple K a →ₐ[k] Ω}
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinTuple K a, j f = P f :=
  hB.ext (adjoinTuple K a) (isSmall_adjoinTuple K a hK) P hP

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

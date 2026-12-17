import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.MonomialDenominators
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

theorem exists_algClosed_realHahnSeries_embedding (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hE : Desingularization.AbsorbingWords.ExistsHahnEmbedding.{u}) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), IsAlgClosed κ ∧
      ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ ∧ ValuedFunctionFieldsEmbedIsometrically k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧
      IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  obtain ⟨κ, _, _, hκ, hnr, hemb⟩ := hE k
  refine ⟨κ, inferInstance, inferInstance, hκ, hnr, ?_, Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ⟩
  exact fun K _ _ h v hv => hemb K h v hv

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def numParams (Ps : List (LocalPresentation k K)) : ℕ := 1 + (Ps.map LocalPresentation.N).sum

theorem numVars_le_numParams (Ps : List (LocalPresentation k K)) : ∀ p ∈ Ps, p.N ≤ numParams Ps := by
  intro p hp
  unfold numParams
  induction Ps with
  | nil => exact absurd hp (List.not_mem_nil)
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | h
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have := ih h
      simp only [List.map_cons, List.sum_cons]
      omega

def paramEmbedding (Ps : List (LocalPresentation k K)) {N : ℕ} (hN : ∀ p ∈ Ps, p.N ≤ N) (t : Fin Ps.length) :
    Fin (Ps.get t).N ↪ Fin N :=
  Fin.castLEEmb (hN _ (List.get_mem Ps t))

theorem trdeg_lt_alephZero_of_isImageField {Ω : Type u} [Field Ω] [Algebra k Ω] (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
    (hL : ∀ z, z ∈ L ↔ ∃ f, P f = z) (hK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k L < Cardinal.aleph0 := by
  have hLe : L = P.fieldRange := by
    ext z
    rw [hL z, AlgHom.mem_fieldRange]
  subst hLe
  rw [AlgHom.fieldRange_eq_map, ← (IntermediateField.equivMap ⊤ P).trdeg_eq,
    IntermediateField.topEquiv.trdeg_eq]
  exact GaussTupleEmbedding.finite_trdeg_of_essFiniteType hK

end Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies

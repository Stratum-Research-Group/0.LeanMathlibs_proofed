import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.CenterSubringResiduePBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ValueGroupModPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ValueGroupIndependence
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.NormalizedPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PBasisPerturbation
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.UniformValuationBound
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem isResiduePBasis_of_isPBasis {K : Type*} [Field K] (v : Valuation K ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → v.valuationSubring) (h : IsPBasis p (fun i => residue v.valuationSubring (U i))) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p v (fun i => (U i : K)) := by
  have hI := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p h
  refine ⟨fun i => valuation_eq_one_of_residue_ne_zero v (ne_zero_of_isPIndependent p hI i), ?_, valuation_lt_one_of_sum_pMonomial_lt_one p v U hI⟩
  exact exists_valuation_sub_sum_pMonomial_lt_one_of_span p v U (fun f => by
    obtain ⟨c, hc, -⟩ := h f
    exact ⟨c, hc⟩)

theorem isPIndependent_of_isPIndependent_coe {F E : Type*} [Field F] [Field E] [Algebra F E] (k1 : IntermediateField F E)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → k1) (h : IsPIndependent p (fun i => (u i : E))) :
    IsPIndependent p u := by
  intro a ha I
  have hs := map_sum k1.val.toRingHom (fun I => pMonomial p u I * a I ^ p) Finset.univ
  simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at hs
  have hz : ∑ J, pMonomial p (fun i => (u i : E)) J * ((a J : E)) ^ p = 0 := by
    calc _ = k1.val.toRingHom (∑ J, pMonomial p u J * a J ^ p) := hs.symm
      _ = 0 := by rw [ha, map_zero]
  have h0 := h (fun J => (a J : E)) hz
  exact Subtype.ext (h0 I)

theorem isAlgebraic_of_subalgebra_le {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Subalgebra F E)
    (k1 : IntermediateField F E) (hS : ∀ x ∈ S, x ∈ k1) (y : E) (hy : IsAlgebraic S y) :
    IsAlgebraic k1 y := by
  obtain ⟨q, hq0, hq⟩ := hy
  let f : S →+* k1 :=
    { toFun := fun x => ⟨x, hS x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : k1 => (z : E)) hab
  refine ⟨q.map f, (Polynomial.map_ne_zero_iff hf).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hq
  have hcomp : (algebraMap k1 E).comp f = algebraMap S E := RingHom.ext fun _ => rfl
  rw [hcomp]
  exact hq

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

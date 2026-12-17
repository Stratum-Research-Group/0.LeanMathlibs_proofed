import Desingularization.LogResolution.HahnFieldEmbeddings.ResidueClassAutomorphisms
import Desingularization.HahnEmbedding.GaussFamily
import Desingularization.LogResolution.HahnFieldEmbeddings.FixingPairSubgroup
import Desingularization.HahnEmbedding.ConnectedSubgroup
import Desingularization.HahnEmbedding.ConnectedSubgroupCommutator
import Desingularization.HahnEmbedding.SolvablePrimePowerExponent
import Desingularization.HahnEmbedding.TypeStabilizer

namespace Desingularization.LogResolution.AdditiveWords.ResidueClassMoves
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {n N : ℕ}
  {v : AbsoluteValue K ℝ} {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)

def MovesToClass (l : I × Bool) (a : Fin N → κ) (y y' : Desingularization.AbsorbingWords.PointClassOver k κ v) : Prop :=
  ∃ (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (T l.1).IsTransformedEmbedding l.2 a' Q Q' ∧
    (∀ j, (a' j).coeff 0 = a j) ∧ y.1 = Desingularization.AbsorbingWords.embeddingClass Q ∧ y'.1 = Desingularization.AbsorbingWords.embeddingClass Q'

variable {T} {l : I × Bool} {a : Fin N → κ} {y y' y'' : Desingularization.AbsorbingWords.PointClassOver k κ v}

theorem MovesToClass.unique (h : MovesToClass T l a y y') (h' : MovesToClass T l a y y'') : y' = y'' := by
  obtain ⟨a₁, Q, Q', h1, h2, h3, h4⟩ := h
  obtain ⟨a₂, P, P', g1, g2, g3, g4⟩ := h'
  refine Subtype.ext (h4.trans ((Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 ?_).trans g4.symm))
  exact Desingularization.AbsorbingWords.GaussPointIsometries.isNear_of_isTransformedEmbedding h1 g1 (Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (h3.symm.trans g3)) fun i => (g2 i).trans (h2 i).symm

theorem MovesToClass.smul (h : MovesToClass T l a y y') (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    MovesToClass T l (fun j => Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g (a j)) (g • y) (g • y') := by
  obtain ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_comp_isometricAut h1 g,
    fun j => (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero g ((Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding h1).1 j)).symm.trans (congrArg (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut g) (h2 j)),
    by rw [coe_smul, h3, Desingularization.AbsorbingWords.smul_embeddingClass], by rw [coe_smul, h4, Desingularization.AbsorbingWords.smul_embeddingClass]⟩

theorem MovesToClass.symm {i : I} {b : Bool} (h : MovesToClass T (i, b) a y y') : MovesToClass T (i, !b) a y' y :=
  let ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  ⟨a', Q', Q, Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1, h2, h4, h3⟩

theorem MovesToClass.elim (h : MovesToClass T l a y y') : ∃ (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
    (T l.1).IsTransformedEmbedding l.2 a' Q Q' ∧ (fun j => (a' j).coeff 0) = a ∧ residueFieldOfClass (residueClass y) = Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q ∧
      residueFieldOfClass (residueClass y') = Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q' := by
  obtain ⟨a', Q, Q', h1, h2, h3, h4⟩ := h
  refine ⟨a', Q, Q', h1, funext h2, ?_, ?_⟩
  · rw [← residueFieldOfClass_residueClass_mkPointClassOver Q (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding (Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1))]
    exact congrArg (fun y => residueFieldOfClass (residueClass y)) (Subtype.ext h3)
  · rw [← residueFieldOfClass_residueClass_mkPointClassOver Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1)]
    exact congrArg (fun y => residueFieldOfClass (residueClass y)) (Subtype.ext h4)

end Desingularization.LogResolution.AdditiveWords.ResidueClassMoves

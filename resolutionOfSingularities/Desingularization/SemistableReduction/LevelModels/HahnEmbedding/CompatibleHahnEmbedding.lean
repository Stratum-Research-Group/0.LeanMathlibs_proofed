import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.TranscendentalUniformizer
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.SemistableReduction.EquivariantFamilies.HahnEmbedding
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords

variable {kk : Type u} [Field kk] (g : ValuedGround kk) (κ : Type u) [Field κ] [Algebra kk κ]

structure IsCompatibleHahnEmbedding [Algebra g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ)] : Prop where
  tower : ∀ c : kk, algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap kk g.Eb c) = algebraMap kk (Desingularization.AbsorbingWords.RealHahnSeries κ) c
  norm : ∀ c : g.Eb, ‖algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = ((g.vE c : ℝ≥0) : ℝ)

section
variable [IsAlgClosed kk] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP kk p]
  (hinf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ)
  [Algebra g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hE : IsCompatibleHahnEmbedding g κ)

include p hinf hE in
theorem isAmbientField_realHahnSeries : IsAmbientField g (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  have : IsScalarTower kk g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) := IsScalarTower.of_algebraMap_eq (fun c => (hE.tower c).symm)
  have hB := largeAndComplete kk κ p hinf
  have key : ∀ L : IntermediateField g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ), Algebra.trdeg g.Eb L < Cardinal.aleph0 →
      Algebra.trdeg kk (L.restrictScalars kk) < Cardinal.aleph0 := by
    intro L hL
    let ι : (L.restrictScalars kk) →ₐ[kk] L :=
      { toFun := fun z => ⟨z.1, z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (by
          show ((algebraMap kk (L.restrictScalars kk) c : L.restrictScalars kk) : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((algebraMap kk L c : L) : Desingularization.AbsorbingWords.RealHahnSeries κ)
          rw [IsScalarTower.algebraMap_apply kk g.Eb L c]
          exact IsScalarTower.algebraMap_apply kk g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c) }
    have h1 : Algebra.trdeg kk (L.restrictScalars kk) ≤ Algebra.trdeg kk L :=
      trdeg_le_of_injective ι (fun a b h => Subtype.ext (congrArg Subtype.val h))
    have h2 := _root_.trdeg_add_eq kk g.Eb (A := L)
    rw [trdeg_carrier_eq_one kk g] at h2
    refine h1.trans_lt ?_
    rw [← h2]
    exact Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 hL
  refine ⟨hE.norm, Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ, ?_, ?_, ?_⟩
  · have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := hB.2
    intro a ha
    have hc : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := ha ⟨ε, hε.le⟩ (by exact_mod_cast hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m hm n hn
      rw [dist_eq_norm]
      have h' : ‖a m - a n‖₊ < ⟨ε, hε.le⟩ := this
      exact_mod_cast h'
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨b, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hb) ε (by exact_mod_cast hε)
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [dist_eq_norm] at this
    show ‖a n - b‖₊ < ε
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    exact this
  · intro L hL σ hσ
    let ι : (L.restrictScalars kk) →ₐ[kk] L :=
      { toFun := fun z => ⟨z.1, z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (by
          show ((algebraMap kk (L.restrictScalars kk) c : L.restrictScalars kk) : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((algebraMap kk L c : L) : Desingularization.AbsorbingWords.RealHahnSeries κ)
          rw [IsScalarTower.algebraMap_apply kk g.Eb L c]
          exact IsScalarTower.algebraMap_apply kk g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c) }
    let σ' : (L.restrictScalars kk) →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ := (σ.restrictScalars kk).comp ι
    obtain ⟨j, hj1, hj2⟩ := hB.1.ext (L.restrictScalars kk) (key L hL) σ' (fun z => hσ ⟨z.1, z.2⟩)
    have hfix : ∀ c : g.Eb, j (algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c := by
      intro c
      have := hj2 ⟨algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c, L.algebraMap_mem c⟩
      rw [this]
      exact σ.commutes c
    refine ⟨AlgEquiv.ofRingEquiv (f := j.toRingEquiv) hfix, fun z => hj1 z, fun z => hj2 ⟨z.1, z.2⟩⟩
  · intro L hL n r hr
    obtain ⟨b, hb1, hb2⟩ := hB.1.gauss (L.restrictScalars kk) (key L hL) n r hr
    refine ⟨b, hb1, fun P d => ?_⟩
    let e : L →+* (L.restrictScalars kk) :=
      { toFun := fun z => ⟨z.1, z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h := hb2 (MvPolynomial.map e P) d
    rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
    exact h
end

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding

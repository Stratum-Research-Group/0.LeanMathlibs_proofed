import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FiniteResidueExtension
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem span_pow_char (p : ℕ) [Fact p.Prime] {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {σ : Type} [Fintype σ]
    [DecidableEq σ] (z : σ → K1) (hz : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p z) (hzc : ∀ m, ((z m : K1) : Kb) ∈ Kc)
    (y : residueField K1) : y ∈ Submodule.span (completionResidueField Kc K1 h) (Set.range fun w : residueField K1 => w ^ p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := residue_surjective K1 y
  set xK : K1 := ⟨x, (mem_valuationRing_extension.1 x.2).1⟩
  obtain ⟨a, ha⟩ := hz.1 xK
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := (hz.2 a fun _ => ⟨0, hp.pos⟩).2
  have hxK : ‖xK‖ ≤ 1 := (mem_valuationRing_extension.1 x.2).2
  have ha1 : ∀ J, ‖a J‖ ≤ 1 := by
    intro J
    have h1 := (hz.2 a J).1
    rw [← ha] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (h1.trans hxK)
  have hPc : ∀ I : σ → Fin p, ((∏ m, z m ^ (I m : ℕ) : K1) : Kb) ∈ Kc := by
    intro I; push_cast; exact Kc.prod_mem fun m _ => Kc.pow_mem (hzc m) _
  have hP1 : ∀ I : σ → Fin p, ‖((∏ m, z m ^ (I m : ℕ) : K1) : Kb)‖ ≤ 1 := by
    intro I
    push_cast
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 m)
  have hPO : ∀ I : σ → Fin p, ((∏ m, z m ^ (I m : ℕ) : K1) : Kb) ∈ valuationSubring K1 :=
    fun I => mem_valuationRing_extension.2 ⟨(∏ m, z m ^ (I m : ℕ) : K1).2, hP1 I⟩
  have haO : ∀ I, ((a I : K1) : Kb) ∈ valuationSubring K1 := fun I => mem_valuationRing_extension.2 ⟨(a I).2, ha1 I⟩
  have hx : x = ∑ I, (⟨_, hPO I⟩ : valuationSubring K1) * (⟨_, haO I⟩ : valuationSubring K1) ^ p := by
    apply Subtype.ext
    have := congrArg Subtype.val ha
    push_cast at this ⊢
    exact this
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  have := Submodule.smul_mem (Submodule.span (completionResidueField Kc K1 h) (Set.range fun w : residueField K1 => w ^ p))
    (⟨_, residue_mem_completion h ⟨_, hPO I⟩ (hPc I)⟩ : completionResidueField Kc K1 h)
    (Submodule.subset_span ⟨residue K1 ⟨_, haO I⟩, rfl⟩)
  convert this using 1
  rw [map_mul, map_pow]; rfl

theorem isSeparable_residueField (p : ℕ) [Fact p.Prime] [CharP Kb p] {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ}
    {β : Fin r → Kb} (hob : baseIntegers Kc K1 β) {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → K1)
    (hz : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p z) (hzc : ∀ m, ((z m : K1) : Kb) ∈ Kc) :
    Algebra.IsSeparable (completionResidueField Kc K1 h) (residueField K1) := by
  haveI := (finiteDimensional_residueField h hob).1
  haveI := charP_residueField p K1
  exact isSeparable_of_span_frobenius p (span_pow_char p h z hz hzc)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

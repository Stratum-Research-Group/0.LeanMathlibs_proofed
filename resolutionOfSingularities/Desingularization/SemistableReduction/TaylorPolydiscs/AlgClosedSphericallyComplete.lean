import Desingularization.SemistableReduction.TaylorPolydiscs.ValuationResidue
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal Cardinal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.AbsorbingWords

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

theorem cardinal_mk_le_residueField (κ : Type u) [Field κ] : #κ ≤ #(Desingularization.NonarchimedeanAnalysis.NormResidueField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  refine Cardinal.mk_le_of_injective (f := fun a => residue (Desingularization.AbsorbingWords.RealHahnSeries.C a)) fun a b h => ?_
  simp only at h
  have h1 : residue (Desingularization.AbsorbingWords.RealHahnSeries.C a - Desingularization.AbsorbingWords.RealHahnSeries.C b) = 0 := by
    rw [residue_sub (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one b), h, sub_self]
  rw [← map_sub] at h1
  by_contra hab
  have := (residue_eq_zero_iff (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)).1 h1
  rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero (sub_ne_zero.2 hab)] at this
  exact lt_irrefl _ this

theorem isAlgClosed_and_sphericallyComplete (κ : Type u) [Field κ] [IsAlgClosed κ] :
    IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ Desingularization.AbsorbingWords.SphericallyComplete (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ ∀ r : ℝ, 0 ≤ r → ∃ a : Desingularization.AbsorbingWords.RealHahnSeries κ, ‖a‖ = r := by
  refine ⟨Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ, Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ, fun r hr => ?_⟩
  rcases hr.lt_or_eq with hr | rfl
  · exact Desingularization.AbsorbingWords.RealHahnSeries.exists_norm_eq_of_pos hr
  · exact ⟨0, norm_zero⟩

theorem norm_algebraMap_eq_one {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {c : k} (hc : c ≠ 0) :
    ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := by
  rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
  exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero ((map_ne_zero (algebraMap k κ)).2 hc)

noncomputable def constantAlgHom (k : Type u) {κ : Type u} [Field k] [Field κ] [Algebra k κ] : κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  { Desingularization.AbsorbingWords.RealHahnSeries.C with commutes' := fun c => (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C c).symm }

theorem constantAlgHom_apply {k κ : Type u} [Field k] [Field κ] [Algebra k κ] (a : κ) : constantAlgHom k a = Desingularization.AbsorbingWords.RealHahnSeries.C a := rfl

theorem exists_uncountable_set_norm_aeval_eq_one {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {T : Type u} (x : T → κ)
    (hx : AlgebraicIndependent k x) (hT : ℵ₀ < #T) :
    ∃ S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ), ¬ S.Countable ∧
      ∀ G : MvPolynomial S k, G ≠ 0 → ‖MvPolynomial.aeval (Subtype.val : S → Desingularization.AbsorbingWords.RealHahnSeries κ) G‖ = 1 := by
  classical
  have hCinj : Function.Injective (fun t => Desingularization.AbsorbingWords.RealHahnSeries.C (x t)) :=
    (Desingularization.AbsorbingWords.RealHahnSeries.C (κ := κ)).injective.comp hx.injective
  refine ⟨Set.range (fun t => Desingularization.AbsorbingWords.RealHahnSeries.C (x t)), ?_, fun G hG => ?_⟩
  · intro hc
    have h1 : #(Set.range (fun t => Desingularization.AbsorbingWords.RealHahnSeries.C (x t))) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 hc.to_subtype
    rw [Cardinal.mk_range_eq _ hCinj] at h1
    exact absurd hT (not_lt.2 h1)
  · let g : Set.range (fun t => Desingularization.AbsorbingWords.RealHahnSeries.C (x t)) → T := fun s => s.2.choose
    have hg : ∀ s, Desingularization.AbsorbingWords.RealHahnSeries.C (x (g s)) = s := fun s => s.2.choose_spec
    have hginj : Function.Injective g := fun s s' h => Subtype.ext (by rw [← hg s, ← hg s', h])
    have hval : (Subtype.val : Set.range (fun t => Desingularization.AbsorbingWords.RealHahnSeries.C (x t)) → Desingularization.AbsorbingWords.RealHahnSeries κ) =
        fun s => constantAlgHom k (x (g s)) := funext fun s => (hg s).symm
    rw [hval, ← MvPolynomial.comp_aeval_apply, constantAlgHom_apply]
    refine Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero fun h0 => hG ?_
    have hi := (hx.comp g hginj)
    exact hi (by rw [map_zero]; exact h0)

end Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

import Desingularization.SemistableReduction.PthRootSeries.LineFlow
import Desingularization.ReductionOrder.AlgebraicReduction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NilpotentDerivations.Reduction

theorem existsResidueCoordinates : ExistsResidueCoordinates.{u} := by
  intro Q _ _ Ks N Lr i r R τ b₀ x y hKN hLN hall hR1 hR2 _hR3 hτ hb1 hb2 hb3 hb4 hx hy hyind
  set rg := Subring.closure ((Ks : Set Q) ∪ Lr) with hrg_def
  have hrg : rg ≤ N.toSubring :=
    Subring.closure_le.2 (Set.union_subset (fun a ha => hKN ha) (fun a ha => hLN ha))
  have hR1' : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖ := hR1
  have hR2' : ∀ a : N, constantCoeff (R a) = (a : Q) := hR2
  let L := MvPowerSeries (Fin (i + 1)) (Desingularization.NilpotentDerivations.Reduction.residueField Q)
  have : IsDomain L := NoZeroDivisors.to_isDomain _
  have hτI : ∀ l, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (τ l) := fun l => (hτ l).1
  have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hsub := Desingularization.NilpotentDerivations.Reduction.hasSubst_reduction τ hτI hτ0
  let τb : L →ₐ[Desingularization.NilpotentDerivations.Reduction.residueField Q] MvPowerSeries (Fin i) (Desingularization.NilpotentDerivations.Reduction.residueField Q) := substAlgHom hsub
  have hτb : ∀ f, τb f = subst (fun l => Desingularization.NilpotentDerivations.Reduction.reduction (τ l)) f := fun f => substAlgHom_apply hsub f
  choose G hGc hGy using hy
  choose G' hG' using fun l => Desingularization.NilpotentDerivations.Reduction.exists_map_subtype_eq_of_norm_coeff_le_one (G l) (hGc l)
  have hxI : ∀ a, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (R (x a)) := fun a => Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_apply_of_norm_le_one R hR1' _ (hx a).1
  have hF : ∀ a, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (subst τ (R (x a))) := fun a => (Desingularization.NilpotentDerivations.Reduction.reduction_subst τ hτI hτ0 _ (hxI a)).1
  let Y : Fin i → L := fun l => MvPolynomial.aeval (fun a => Desingularization.NilpotentDerivations.Reduction.reduction (R (x a)))
    (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall Q)) (G' l))
  have hA : ∀ l, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (MvPolynomial.aeval (fun a => subst τ (R (x a))) (G l)) ∧
      Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.aeval (fun a => subst τ (R (x a))) (G l)) = τb (Y l) := by
    intro l
    have h := Desingularization.NilpotentDerivations.Reduction.reduction_aeval_map_subtype (fun a => subst τ (R (x a))) hF (G' l)
    rw [hG' l] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, Desingularization.NilpotentDerivations.Reduction.algHom_aeval]
    congr 2
    funext a
    rw [hτb, (Desingularization.NilpotentDerivations.Reduction.reduction_subst τ hτI hτ0 _ (hxI a)).2]
  have hyI : ∀ l, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (y l) := fun l => Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_of_norm_coeff_sub_lt_one (hA l).1 (hGy l)
  have hτY : ∀ l, τb (Y l) = Desingularization.NilpotentDerivations.Reduction.reduction (y l) := fun l =>
    ((hA l).2).symm.trans (Desingularization.NilpotentDerivations.Reduction.reduction_eq_of_norm_coeff_sub_lt_one (hA l).1 (hyI l) (by
      intro I
      have := hGy l I
      rw [← norm_neg, ← map_neg, neg_sub]
      exact this))
  have hyred : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField Q) (fun l => Desingularization.NilpotentDerivations.Reduction.reduction (y l)) := Desingularization.NilpotentDerivations.Reduction.algebraicIndependent_reduction_of_norm_coeff_le y hyI hyind
  have hY : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField Q) (fun l => τb (Y l)) := by
    simp_rw [hτY]; exact hyred
  have hbI : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (R b₀) := Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_apply_of_norm_le_one R hR1' _ hb1
  set bb : Desingularization.NilpotentDerivations.Reduction.residueField Q := IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall Q) ⟨(b₀ : Q), Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 hb1⟩ with hbb
  have hβ : τb (Desingularization.NilpotentDerivations.Reduction.reduction (R b₀)) = algebraMap (Desingularization.NilpotentDerivations.Reduction.residueField Q) (MvPowerSeries (Fin i) (Desingularization.NilpotentDerivations.Reduction.residueField Q)) bb := by
    rw [hτb, ← (Desingularization.NilpotentDerivations.Reduction.reduction_subst τ hτI hτ0 _ hbI).2, hb3]
    exact Desingularization.NilpotentDerivations.Reduction.reduction_C (σ := Fin i) ⟨(b₀ : Q), Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 hb1⟩
  have hne : Desingularization.NilpotentDerivations.Reduction.reduction (R b₀) ≠ algebraMap (Desingularization.NilpotentDerivations.Reduction.residueField Q) L bb := by
    obtain ⟨I, hI0, hI1⟩ := hb2
    intro h
    have := congrArg (coeff I) h
    rw [Desingularization.NilpotentDerivations.Reduction.coeff_reduction hbI] at this
    have h2 : coeff I (algebraMap (Desingularization.NilpotentDerivations.Reduction.residueField Q) L bb) = 0 := by
      show coeff I (C bb : L) = 0
      rw [coeff_C, if_neg hI0]
    rw [h2] at this
    exact (Desingularization.NilpotentDerivations.Reduction.residue_ne_zero_iff _).2 hI1 this
  have hw := Desingularization.NilpotentDerivations.Reduction.algebraicIndependent_cons_of_algHom τb Y (Desingularization.NilpotentDerivations.Reduction.reduction (R b₀)) bb hβ hne hY
  set S := Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField Q) (Desingularization.NilpotentDerivations.Reduction.reductionImage (σ := Fin (i + 1)) R rg) with hS
  have halgb : IsAlgebraic S (Desingularization.NilpotentDerivations.Reduction.reduction (R b₀)) :=
    Desingularization.NilpotentDerivations.Reduction.isAlgebraic_reduction_of_norm_sub_lt_one R hR1' hR2' Ks Lr hrg hall b₀ hb1 b₀ (by simp)
      (isAlgebraic_algebraMap (⟨(b₀ : Q), hb4⟩ : (Ks ⊔ Subfield.closure (Lr : Set Q) : Subfield Q)))
  have halgx : ∀ a, IsAlgebraic S (Desingularization.NilpotentDerivations.Reduction.reduction (R (x a))) := by
    intro a
    obtain ⟨hxa1, x', hx'1, hx'2⟩ := hx a
    exact Desingularization.NilpotentDerivations.Reduction.isAlgebraic_reduction_of_norm_sub_lt_one R hR1' hR2' Ks Lr hrg hall (x a) hxa1 x' hx'1 hx'2
  have halgY : ∀ l, IsAlgebraic S (Y l) := by
    intro l
    let T : Subalgebra (Desingularization.NilpotentDerivations.Reduction.residueField Q) L := (Subalgebra.algebraicClosure S L).restrictScalars (Desingularization.NilpotentDerivations.Reduction.residueField Q)
    have hle : Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField Q) (Set.range fun a => Desingularization.NilpotentDerivations.Reduction.reduction (R (x a))) ≤ T := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact (Subalgebra.mem_algebraicClosure _ _).2 (halgx a)
    have hmem : Y l ∈ Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField Q) (Set.range fun a => Desingularization.NilpotentDerivations.Reduction.reduction (R (x a))) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).1 (hle hmem)
  have halgw : ∀ l, IsAlgebraic S ((Fin.cons (Desingularization.NilpotentDerivations.Reduction.reduction (R b₀)) Y : Fin (i + 1) → L) l) := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa using halgb
    · simpa using halgY l
  obtain ⟨z', hz'mem, hz'ind⟩ := Desingularization.NilpotentDerivations.Reduction.exists_algebraicIndependent_subset (Desingularization.NilpotentDerivations.Reduction.reductionImage R rg) _ hw halgw
  choose z hzrg hz1 hzred using hz'mem
  refine ⟨z, fun l => ⟨hzrg l, hz1 l⟩, ?_⟩
  intro G₀ I
  have hind : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField Q) (fun l => Desingularization.NilpotentDerivations.Reduction.reduction (R (z l))) := by
    simp_rw [hzred]; exact hz'ind
  exact Desingularization.NilpotentDerivations.Reduction.exists_norm_coeff_le_of_algebraicIndependent (fun ρ hρ => let ⟨c, _, hc⟩ := hall ρ hρ; ⟨c, hc⟩) (fun l => R (z l))
    (fun l => Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_apply_of_norm_le_one R hR1' _ (hz1 l)) hind G₀ I

end Desingularization.SemistableReduction.ArtinSchreierDiscs

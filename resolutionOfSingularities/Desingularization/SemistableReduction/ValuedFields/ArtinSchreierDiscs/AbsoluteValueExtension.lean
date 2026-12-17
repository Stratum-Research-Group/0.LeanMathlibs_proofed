import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.AlgebraicApproximation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

theorem absoluteValue_extends : AbstractHypotheses.{u} := by
  intro Q _ _ Ks N Lr i r R τ b₀ x y hKN hLN hall hR1 hR2 _hR3 hτ hb1 hb2 hb3 hb4 hx hy hyind
  set rg := Subring.closure ((Ks : Set Q) ∪ Lr) with hrg_def
  have hrg : rg ≤ N.toSubring :=
    Subring.closure_le.2 (Set.union_subset (fun a ha => hKN ha) (fun a ha => hLN ha))
  have hR1' : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖ := hR1
  have hR2' : ∀ a : N, constantCoeff (R a) = (a : Q) := hR2
  let L := MvPowerSeries (Fin (i + 1)) (extensionField Q)
  have : IsDomain L := NoZeroDivisors.to_isDomain _
  have hτI : ∀ l, IntegralSubring (τ l) := fun l => (hτ l).1
  have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hsub := hasSubst_reduction τ hτI hτ0
  let τb : L →ₐ[extensionField Q] MvPowerSeries (Fin i) (extensionField Q) := substAlgHom hsub
  have hτb : ∀ f, τb f = subst (fun l => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (τ l)) f := fun f => substAlgHom_apply hsub f
  choose G hGc hGy using hy
  choose G' hG' using fun l => mem_range_map_sub (G l) (hGc l)
  have hxI : ∀ a, IntegralSubring (R (x a)) := fun a => isInteger_algebraMap R hR1' _ (hx a).1
  have hF : ∀ a, IntegralSubring (subst τ (R (x a))) := fun a => (reduction_subst τ hτI hτ0 _ (hxI a)).1
  let Y : Fin i → L := fun l => MvPolynomial.aeval (fun a => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R (x a)))
    (MvPolynomial.map (IsLocalRing.residue (valuationSubring Q)) (G' l))
  have hA : ∀ l, IntegralSubring (MvPolynomial.aeval (fun a => subst τ (R (x a))) (G l)) ∧
      Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (MvPolynomial.aeval (fun a => subst τ (R (x a))) (G l)) = τb (Y l) := by
    intro l
    have h := reduction_aeval (fun a => subst τ (R (x a))) hF (G' l)
    rw [hG' l] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, aeval_algHom]
    congr 2
    funext a
    rw [hτb, (reduction_subst τ hτI hτ0 _ (hxI a)).2]
  have hyI : ∀ l, IntegralSubring (y l) := fun l => isInteger_of_lt (hA l).1 (hGy l)
  have hτY : ∀ l, τb (Y l) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (y l) := fun l =>
    ((hA l).2).symm.trans (reduction_eq_of_lt (hA l).1 (hyI l) (by
      intro I
      have := hGy l I
      rw [← norm_neg, ← map_neg, neg_sub]
      exact this))
  have hyred : AlgebraicIndependent (extensionField Q) (fun l => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (y l)) := algebraicIndependent_of_norm y hyI hyind
  have hY : AlgebraicIndependent (extensionField Q) (fun l => τb (Y l)) := by
    simp_rw [hτY]; exact hyred
  have hbI : IntegralSubring (R b₀) := isInteger_algebraMap R hR1' _ hb1
  set bb : extensionField Q := IsLocalRing.residue (valuationSubring Q) ⟨(b₀ : Q), mem_integers.2 hb1⟩ with hbb
  have hβ : τb (Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R b₀)) = algebraMap (extensionField Q) (MvPowerSeries (Fin i) (extensionField Q)) bb := by
    rw [hτb, ← (reduction_subst τ hτI hτ0 _ hbI).2, hb3]
    exact reduction_C (σ := Fin i) ⟨(b₀ : Q), mem_integers.2 hb1⟩
  have hne : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R b₀) ≠ algebraMap (extensionField Q) L bb := by
    obtain ⟨I, hI0, hI1⟩ := hb2
    intro h
    have := congrArg (coeff I) h
    rw [coeff_reduction hbI] at this
    have h2 : coeff I (algebraMap (extensionField Q) L bb) = 0 := by
      show coeff I (C bb : L) = 0
      rw [coeff_C, if_neg hI0]
    rw [h2] at this
    exact (residue_ne_zero_iff _).2 hI1 this
  have hw := algebraicIndependent_cons τb Y (Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R b₀)) bb hβ hne hY
  set S := Algebra.adjoin (extensionField Q) (image (σ := Fin (i + 1)) R rg) with hS
  have halgb : IsAlgebraic S (Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R b₀)) :=
    isAlgebraic_of_norm_sub_lt R hR1' hR2' Ks Lr hrg hall b₀ hb1 b₀ (by simp)
      (isAlgebraic_algebraMap (⟨(b₀ : Q), hb4⟩ : (Ks ⊔ Subfield.closure (Lr : Set Q) : Subfield Q)))
  have halgx : ∀ a, IsAlgebraic S (Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R (x a))) := by
    intro a
    obtain ⟨hxa1, x', hx'1, hx'2⟩ := hx a
    exact isAlgebraic_of_norm_sub_lt R hR1' hR2' Ks Lr hrg hall (x a) hxa1 x' hx'1 hx'2
  have halgY : ∀ l, IsAlgebraic S (Y l) := by
    intro l
    let T : Subalgebra (extensionField Q) L := (Subalgebra.algebraicClosure S L).restrictScalars (extensionField Q)
    have hle : Algebra.adjoin (extensionField Q) (Set.range fun a => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R (x a))) ≤ T := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact (Subalgebra.mem_algebraicClosure _ _).2 (halgx a)
    have hmem : Y l ∈ Algebra.adjoin (extensionField Q) (Set.range fun a => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R (x a))) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).1 (hle hmem)
  have halgw : ∀ l, IsAlgebraic S ((Fin.cons (Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R b₀)) Y : Fin (i + 1) → L) l) := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa using halgb
    · simpa using halgY l
  obtain ⟨z', hz'mem, hz'ind⟩ := exists_algebraicIndependent (image R rg) _ hw halgw
  choose z hzrg hz1 hzred using hz'mem
  refine ⟨z, fun l => ⟨hzrg l, hz1 l⟩, ?_⟩
  intro G₀ I
  have hind : AlgebraicIndependent (extensionField Q) (fun l => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (R (z l))) := by
    simp_rw [hzred]; exact hz'ind
  exact norm_of_algebraicIndependent (fun ρ hρ => let ⟨c, _, hc⟩ := hall ρ hρ; ⟨c, hc⟩) (fun l => R (z l))
    (fun l => isInteger_algebraMap R hR1' _ (hz1 l)) hind G₀ I

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting

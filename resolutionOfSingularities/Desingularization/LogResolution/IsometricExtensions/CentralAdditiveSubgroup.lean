import Desingularization.LogResolution.IsometricExtensions.CoactionBinomial
universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial Submodule

theorem existsCentralAdditiveGroup_of_existsOneParameterSubgroup {p : ℕ} (hU : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.ExistsOneParameterSubgroupOfInfiniteUnitriangular.{u} p) : Desingularization.LogResolution.FiberSystems.ExistsCentralAdditiveGroup.{u} p := by
  intro κ A _ _ _ _ _ _ Γ N a hgen hflag hinf
  obtain ⟨n, e, he, hli, hsp⟩ := exists_strictMono_linearIndependent_subfamily (κ := κ) N a
  set b := a ∘ e with hbdef
  have hgenb : Algebra.adjoin κ (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨s, rfl⟩
    exact Algebra.span_le_adjoin κ _ (span_mono (Set.image_subset_range _ _) (hsp s))
  have hF : PreservesFlag b Γ := by
    intro g hg i
    refine span_le.2 ?_ (hflag g hg (e i))
    rintro _ ⟨s, hs, rfl⟩
    refine span_mono ?_ (hsp s)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, he.lt_iff_lt.1 (lt_of_le_of_lt hj hs), rfl⟩
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) :=
    fun h hh => apply_mem_span_of_sub_mem_span_lt hli h (hF h hh)
  set Zc := {z | z ∈ Γ ∧ ∀ g ∈ Γ, g * z = z * g} with hZc
  have hZinf : Zc.Infinite := infinite_center_of_preservesFlag hli hgenb hF hinf
  let Mon : Submonoid (Matrix (Fin n) (Fin n) κ) :=
    { carrier := matrixOnSpan hli '' Zc
      mul_mem' := by
        rintro _ _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, rfl⟩
        refine ⟨z2 * z1, ⟨Γ.mul_mem hz2.1 hz1.1, fun g hg => ?_⟩,
          matrixOnSpan_mul hli _ _ (P _ hz2.1) (P _ hz1.1)⟩
        rw [← mul_assoc, hz2.2 g hg, mul_assoc, hz1.2 g hg, mul_assoc]
      one_mem' := ⟨1, ⟨Γ.one_mem, fun g _ => by rw [mul_one, one_mul]⟩, matrixOnSpan_one hli⟩ }
  have hUT : ∀ g ∈ Mon, Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsLowerUnitriangular g := by
    rintro _ ⟨z, hz, rfl⟩; exact isLowerUnitriangular_iff_isLowerBand_sub_one.2 (isLowerBand_matrixOnSpan_sub_one hli z (hF z hz.1))
  have hMinf : (Mon : Set (Matrix (Fin n) (Fin n) κ)).Infinite :=
    hZinf.image fun x hx y hy h => matrixOnSpan_injective hli hgenb (P x hx.1) (P y hy.1) h
  obtain ⟨γ, hγ1, hγ0, hγadd, hγZ⟩ := hU κ n Mon hUT hMinf
  have hrel : ∀ t : κ, ∀ F : MvPolynomial (Fin n) κ, MvPolynomial.aeval b F = 0 →
      MvPolynomial.aeval (fun i => ∑ j, (γ i j).eval t • b j) F = 0 := by
    intro t F hF0
    exact aeval_sum_smul_eq_zero_of_mem_zariskiClosure hli (Mon : Set _) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, P z hz.1, rfl⟩)
      (γ.map (eval t)) (fun f hf => hγZ f hf t) F hF0
  obtain ⟨γA, hgb⟩ := exists_coaction_of_aeval_eq_zero hgenb γ hrel
  have hc : ∀ g ∈ Γ, ∀ t, γ.map (eval t) * matrixOnSpan hli g = matrixOnSpan hli g * γ.map (eval t) := by
    intro g hg t
    ext i k
    have h := hγZ (∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (matrixOnSpan hli g j k) -
      ∑ j, MvPolynomial.C (matrixOnSpan hli g i j) * MvPolynomial.X (j, k)) (by
        rintro _ ⟨z, hz, rfl⟩
        have e1 := congrArg (matrixOnSpan hli) (hz.2 g hg)
        rw [matrixOnSpan_mul hli _ _ (P _ hg) (P _ hz.1), matrixOnSpan_mul hli _ _ (P _ hz.1) (P _ hg)] at e1
        have e2 := congrFun (congrFun e1 i) k
        simp only [Matrix.mul_apply] at e2
        simp [e2]) t
    simpa [Matrix.mul_apply, sub_eq_zero] using h
  refine ⟨Γ, γA, le_rfl, ?_, coeff_zero_apply_eq_self hgenb hgb hγ0, fun f l m => coeff_apply_coeff_eq_choose_mul hgenb hgb hγadd f l m,
    exists_pos_coeff_ne_zero_of_ne_one hli hgb hγ0 hγ1, fun g hg f m => coeff_apply_algEquiv_eq_of_commute hli hgenb hgb g (P g hg) (hc g hg) f m⟩
  rw [Subgroup.subgroupOf_self]
  infer_instance

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

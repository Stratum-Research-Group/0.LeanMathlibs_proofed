import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HasseDerivative
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups

open Polynomial Submodule

theorem exists_central_additiveGroup_subgroup {p : ℕ} (hU : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.UnipotentCurve.{u} p) : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsCentralAdditiveGroup.{u} p := by
  intro κ A _ _ _ _ _ _ Γ N a hgen hflag hinf
  obtain ⟨n, e, he, hli, hsp⟩ := exists_subBasis (κ := κ) N a
  set b := a ∘ e with hbdef
  have hgenb : Algebra.adjoin κ (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨s, rfl⟩
    exact Algebra.span_le_adjoin κ _ (span_mono (Set.image_subset_range _ _) (hsp s))
  have hF : IsFlagCompatible b Γ := by
    intro g hg i
    refine span_le.2 ?_ (hflag g hg (e i))
    rintro _ ⟨s, hs, rfl⟩
    refine span_mono ?_ (hsp s)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, he.lt_iff_lt.1 (lt_of_le_of_lt hj hs), rfl⟩
  have P : ∀ h ∈ Γ, ∀ i, h (b i) ∈ span κ (Set.range b) :=
    fun h hh => mem_span_of_lowerDegree hli h (hF h hh)
  set Zc := {z | z ∈ Γ ∧ ∀ g ∈ Γ, g * z = z * g} with hZc
  have hZinf : Zc.Infinite := center_infinite hli hgenb hF hinf
  let Mon : Submonoid (Matrix (Fin n) (Fin n) κ) :=
    { carrier := matrix hli '' Zc
      mul_mem' := by
        rintro _ _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, rfl⟩
        refine ⟨z2 * z1, ⟨Γ.mul_mem hz2.1 hz1.1, fun g hg => ?_⟩,
          matrix_mul hli _ _ (P _ hz2.1) (P _ hz1.1)⟩
        rw [← mul_assoc, hz2.2 g hg, mul_assoc, hz1.2 g hg, mul_assoc]
      one_mem' := ⟨1, ⟨Γ.one_mem, fun g _ => by rw [mul_one, one_mul]⟩, matrix_one hli⟩ }
  have hUT : ∀ g ∈ Mon, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.IsUpperTriangular g := by
    rintro _ ⟨z, hz, rfl⟩
    exact isUpperTriangular_iff.2 (matrix_lowerDegree hli z (hF z hz.1))
  have hMinf : (Mon : Set (Matrix (Fin n) (Fin n) κ)).Infinite :=
    hZinf.image fun x hx y hy h => matrix_injective hli hgenb (P x hx.1) (P y hy.1) h
  obtain ⟨γ, hγ1, hγ0, hγadd, hγZ⟩ := hU κ n Mon hUT hMinf
  have hrel : ∀ t : κ, ∀ F : MvPolynomial (Fin n) κ, MvPolynomial.aeval b F = 0 →
      MvPolynomial.aeval (fun i => ∑ j, (γ i j).eval t • b j) F = 0 := by
    intro t F hF0
    exact relation_apply hli (Mon : Set _) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, P z hz.1, rfl⟩)
      (γ.map (eval t)) (fun f hf => hγZ f hf t) F hF0
  obtain ⟨γA, hgb⟩ := coaction_eq hgenb γ hrel
  have hc : ∀ g ∈ Γ, ∀ t, γ.map (eval t) * matrix hli g = matrix hli g * γ.map (eval t) := by
    intro g hg t
    ext i k
    have h := hγZ (∑ j, MvPolynomial.X (i, j) * MvPolynomial.C (matrix hli g j k) -
      ∑ j, MvPolynomial.C (matrix hli g i j) * MvPolynomial.X (j, k)) (by
        rintro _ ⟨z, hz, rfl⟩
        have e1 := congrArg (matrix hli) (hz.2 g hg)
        rw [matrix_mul hli _ _ (P _ hg) (P _ hz.1), matrix_mul hli _ _ (P _ hz.1) (P _ hg)] at e1
        have e2 := congrFun (congrFun e1 i) k
        simp only [Matrix.mul_apply] at e2
        simp [e2]) t
    simpa [Matrix.mul_apply, sub_eq_zero] using h
  refine ⟨Γ, γA, le_rfl, ?_, additiveGroup_coeff_zero hgenb hgb hγ0, fun f l m => additiveGroup_hasseDerivative hgenb hgb hγadd f l m,
    additiveGroup_nontrivial hli hgb hγ0 hγ1, fun g hg f m => additiveGroup_commute hli hgenb hgb g (P g hg) (hc g hg) f m⟩
  rw [Subgroup.subgroupOf_self]
  infer_instance

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups

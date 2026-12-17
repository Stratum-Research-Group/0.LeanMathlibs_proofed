import Desingularization.LogResolution.StableChartRefinement.ValueFieldOfPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics.GaussStableDynamics.ValueField
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_valueField_of_isConjugateOfIdentity (Z : GaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω)
    (hP1 : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (allGaussVars Z i)) :
    ∀ f : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b, j f ∈ valueField Z P := by
  have hle : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b ≤ (valueField Z P).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine le_of_affineModel_subset Z fun g hg => ?_
      show j g ∈ valueField Z P
      rw [← hP1 ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X (mem_centerRing_firstChart_of_mem_affineModel Z hg)⟩]
      exact point_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ valueField Z P
      rw [← hP1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩]
      exact point_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (![Y.u] i) ∈ valueField Z P
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero, ← variables_zero Z, ← hP2]
      exact point_snd_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (Z.b i) ∈ valueField Z P
      rw [← variables_succ Z, ← hP2]
      exact point_snd_mem_closure_valueRing Z P _
  exact fun f => hle f.2

theorem mem_valueField_of_liesOver (Z : GaussExtension Y) (Q : Point Z) (j : Ω ≃ₐ[k] Ω)
    (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) Q) :
    ∀ f : adjoinTuple Z.Qb.fieldRange a, j f ∈ valueField Z Q := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun f hf => centerRing_chart_le_centerSubalgebraAdjoin Z (Z.den.1 ⟨f, hf, rfl⟩)
  have hM : F ≤ ((valueField Z Q).comap ((j : Ω →ₐ[k] Ω).comp Z.Qb)).map F.val := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine le_of_affineModel_subset Z fun g hg => ⟨⟨g, le_adjoinTuple_gaussVariable_gaussVars Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩, ?_, rfl⟩
      have hC := mem_centerRing_firstChart_of_mem_affineModel Z hg
      have e := ho.1.1 ⟨g, le_adjoinTuple_gaussVariable_gaussVars Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩
        ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      show j (Z.Qb _) ∈ valueField Z Q
      rw [show j (Z.Qb ⟨g, le_adjoinTuple_gaussVariable_gaussVars Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩) = Q.1 ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩ from e.symm]
      exact point_fst_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
      refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ valueField Z Q
      have e := ho.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl
      rw [extendedPoint_gaussVariable, ← variables_zero Z, show j (allGaussVars Z 0) = Q.2 0 from e]
      exact point_snd_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ valueField Z Q
      have e := ho.2 i.succ ⟨allGaussVars Z i.succ, variables_mem_centerSubalgebraAdjoin Z i.succ⟩ rfl
      rw [Z.Qb_b i _ rfl, ← variables_succ Z, show j (allGaussVars Z i.succ) = Q.2 i.succ from e]
      exact point_snd_mem_closure_valueRing Z Q _
  have hQ : ∀ f : F, j (Z.Qb f) ∈ valueField Z Q := mem_of_le_map_comap ((j : Ω →ₐ[k] Ω).comp Z.Qb) _ hM
  have hle : adjoinTuple Z.Qb.fieldRange a ≤ (valueField Z Q).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le ?_ ?_
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact hQ f
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ valueField Z Q
      have e := ho.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl
      rw [show j (a i) = Q.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ from e.symm]
      exact point_fst_mem_closure_valueRing Z Q _
  exact fun f => hle f.2

end
end ChartDynamics.GaussStableDynamics.ValueField
end Desingularization.LogResolution.PushedBall

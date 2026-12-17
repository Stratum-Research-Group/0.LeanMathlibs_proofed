import Desingularization.SemistableReduction.StableCharts.ValueField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions.GenericShiftDynamics.ValueRingClosure
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem mem_valueField_of_isConjugateOfIdentity (Z : LaterGaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω)
    (hP1 : ∀ f : productChartRing X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (parameterAndGaussVariables Z i)) :
    ∀ f : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b, j f ∈ valueField Z P := by
  have hle : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b ≤ (valueField Z P).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine le_of_forall_affineModel_mem Z fun g hg => ?_
      show j g ∈ valueField Z P
      rw [← hP1 ⟨g, firstChart_le_productChartRing X (mem_firstChart_of_mem_affineModel Z hg)⟩]
      exact point_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ valueField Z P
      rw [← hP1 ⟨a i, tuple_mem_productChartRing X.C₁ i⟩]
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

theorem map_mem_valueField_of_liesOver (Z : LaterGaussExtension Y) (Q : Point Z) (j : Ω ≃ₐ[k] Ω)
    (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) Q) :
    ∀ f : adjoinTuple Z.Qb.fieldRange a, j f ∈ valueField Z Q := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ productChartRing Z.R₁ a := fun f hf => chart_le_productChartRing Z (Z.den.1 ⟨f, hf, rfl⟩)
  have hM : F ≤ ((valueField Z Q).comap ((j : Ω →ₐ[k] Ω).comp Z.Qb)).map F.val := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine le_of_forall_affineModel_mem Z fun g hg => ⟨⟨g, le_adjoinTuple_gaussVariables Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩, ?_, rfl⟩
      have hC := mem_firstChart_of_mem_affineModel Z hg
      have e := ho.1.1 ⟨g, le_adjoinTuple_gaussVariables Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩ ⟨g, firstChart_le_productChartRing X hC⟩
        ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      show j (Z.Qb _) ∈ valueField Z Q
      rw [show j (Z.Qb ⟨g, le_adjoinTuple_gaussVariables Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩) = Q.1 ⟨g, firstChart_le_productChartRing X hC⟩ from e.symm]
      exact point_fst_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
      refine ⟨⟨Y.u, parameter_mem_adjoinTuple Z⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ valueField Z Q
      have e := ho.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl
      rw [extendedEmbedding_parameter, ← variables_zero Z, show j (parameterAndGaussVariables Z 0) = Q.2 0 from e]
      exact point_snd_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨Z.b i, gaussVariables_mem_adjoinTuple Z i⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ valueField Z Q
      have e := ho.2 i.succ ⟨parameterAndGaussVariables Z i.succ, variables_mem_productChartRing Z i.succ⟩ rfl
      rw [Z.Qb_b i _ rfl, ← variables_succ Z, show j (parameterAndGaussVariables Z i.succ) = Q.2 i.succ from e]
      exact point_snd_mem_closure_valueRing Z Q _
  have hQ : ∀ f : F, j (Z.Qb f) ∈ valueField Z Q := apply_mem_of_le_map_comap ((j : Ω →ₐ[k] Ω).comp Z.Qb) _ hM
  have hle : adjoinTuple Z.Qb.fieldRange a ≤ (valueField Z Q).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le ?_ ?_
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact hQ f
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ valueField Z Q
      have e := ho.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl
      rw [show j (a i) = Q.1 ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ from e.symm]
      exact point_fst_mem_closure_valueRing Z Q _
  exact fun f => hle f.2

end
end TowerExtensions.GenericShiftDynamics.ValueRingClosure
end Desingularization.SemistableReduction.FormalFlows

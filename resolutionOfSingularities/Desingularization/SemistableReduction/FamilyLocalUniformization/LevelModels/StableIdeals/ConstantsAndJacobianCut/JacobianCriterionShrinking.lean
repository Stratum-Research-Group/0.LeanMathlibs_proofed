import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelCut
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.JacobianWitnessOpen
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonvanishingIdeal
open scoped BigOperators NNReal
open Polynomial Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenSubspace_setOf_satisfiesJacobianCriterion (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (ξ : Subalgebra k K) (c : ℕ) :
    Desingularization.LogRegularModels.IsOpenSubspace {S | S ∈ W ∧ (S ≤ ξ → Desingularization.SemistableReduction.SingularLocusIdeals.SatisfiesJacobianCriterion S (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ S) c)} W := by
  refine ⟨fun S h => h.1, ?_⟩
  rintro S ⟨hS, hJ⟩
  by_cases hle : S ≤ ξ
  · obtain ⟨f, D, hf, hD, hU⟩ := hJ hle
    obtain ⟨A, hA, hSA, hsub⟩ := (Desingularization.SemistableReduction.LevelSubrings.isOpenSubspace_setOf_isJacobianWitness hB hV hW f D).2 S ⟨hS, fun i => (hf i).1, hD, hU⟩
    refine ⟨A, hA, hSA, fun S' hS' => ?_⟩
    obtain ⟨hS'W, hf', hD', hU'⟩ := hsub hS'
    exact ⟨hS'W, fun _ => ⟨f, D, fun i => ⟨hf' i, fun _ => (hf i).2 hle⟩, hD', hU'⟩⟩
  · obtain ⟨t, htS, htξ⟩ := SetLike.not_le_iff_exists.1 hle
    obtain ⟨A, hA, hSA, hAW⟩ := hV.pt hW hS
    obtain ⟨h, hhA, hUh, hTh⟩ := hB.spread hSA (Set.finite_singleton t) (Set.singleton_subset_iff.2 htS)
    have hac := hB.away_chart hA hhA hUh.2.1
    refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A h, hac.1, by rw [hac.2]; exact ⟨hSA, hUh⟩, fun S' hS' => ?_⟩
    have hle' : Desingularization.SemistableReduction.BirationalAlgebra.away A h ≤ S' := (hB.spec_iff.1 hS').2.1
    have hS'A : S' ∈ Desingularization.LogRegularModels.spec A := by rw [hac.2] at hS'; exact hS'.1
    exact ⟨hAW hS'A, fun h' => absurd (h' (hle' (hTh rfl))) htξ⟩
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_polynomial_isUnitIn_mem_of_isAffineChart (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (spr : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {U : Desingularization.LogRegularModels.Model kk L.formField}
    (hU : Desingularization.LogRegularModels.IsOpenSubspace U spr.𝒳) (hcov : ∀ R ∈ X, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer → L.comapSubalgebra R ∈ U)
    {C : Subalgebra kk L.formField} (hC : Desingularization.LogRegularModels.IsAffineChart C) (hCX : Desingularization.LogRegularModels.spec C ⊆ spr.𝒳) :
    ∃ f : kk[X], f ≠ 0 ∧ ∀ S ∈ Desingularization.LogRegularModels.spec C, Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f) → S ∈ U := by
  have hpC : L.formUniformizer ∈ C := hB.mem_local.2 fun R hR => spr.pin R (hCX hR)
  have hfC : ∀ f : kk[X], aeval L.formUniformizer f ∈ C := fun f =>
    (Algebra.adjoin_le (S := C) (Set.singleton_subset_iff.2 hpC)) (aeval_mem_adjoin_singleton kk _)
  let M : Submonoid C :=
    { carrier := {c | ∃ f : kk[X], f ≠ 0 ∧ (c : L.formField) = aeval L.formUniformizer f}
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro a b ⟨f, hf, ha⟩ ⟨f', hf', hb⟩
        exact ⟨f * f', mul_ne_zero hf hf', by simp [ha, hb]⟩ }
  by_contra hcon
  have hdis : Disjoint ((Desingularization.SemistableReduction.LevelSubrings.idealOfNonvanishingIn hB C U : Ideal C) : Set C) (M : Set C) :=
    Set.disjoint_left.2 fun c hc ⟨f, hf, hcf⟩ => hcon ⟨f, hf, fun S hS hu => hc S hS (hcf ▸ hu)⟩
  obtain ⟨p, hp, hIp, hpM⟩ := Ideal.exists_le_prime_disjoint _ M hdis
  have hS : Desingularization.LogRegularModels.localizationAt C p ∈ Desingularization.LogRegularModels.spec C := ⟨p, hp, rfl⟩
  have hSX := hCX hS
  have hunit : ∀ f : kk[X], f ≠ 0 → Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt C p) (aeval L.formUniformizer f) := fun f hf =>
    (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨_, hfC f⟩).2 fun h => Set.disjoint_left.1 hpM h ⟨f, hf, rfl⟩
  have hpi : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt C p) L.formUniformizer := by simpa using hunit Polynomial.X Polynomial.X_ne_zero
  obtain ⟨R, hR, hSR⟩ := spr.loc _ hSX (Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_of_isUnitIn_aeval L (hB.pt ⟨C, hC, hS⟩).2.1 hunit)
  have hSU : Desingularization.LogRegularModels.localizationAt C p ∈ U := by rw [hSR]; exact hcov R hR (hSR ▸ hpi)
  obtain ⟨B, hBc, hRB, hBU⟩ := hU.2 _ hSU
  obtain ⟨a, ha, b, hb, hua, hub, hab⟩ := hB.refine hC hBc hS hRB
  have haI : (⟨a, ha⟩ : C) ∈ Desingularization.SemistableReduction.LevelSubrings.idealOfNonvanishingIn hB C U := by
    intro T hT huT
    have h1 : T ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away C a) := by rw [(hB.away_chart hC ha hua.2.1).2]; exact ⟨hT, huT⟩
    rw [hab, (hB.away_chart hBc hb hub.2.1).2] at h1
    exact hBU h1.1
  exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨a, ha⟩).1 hua (hIp haI)

theorem exists_polynomial_isUnitIn_mem_of_spreadingOut (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (spr : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {U : Desingularization.LogRegularModels.Model kk L.formField}
    (hU : Desingularization.LogRegularModels.IsOpenSubspace U spr.𝒳) (hcov : ∀ R ∈ X, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer → L.comapSubalgebra R ∈ U) :
    ∃ f : kk[X], f ≠ 0 ∧ ∀ S ∈ spr.𝒳, Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f) → S ∈ U := by
  obtain ⟨⟨t, htf, -, htc, hX⟩, -⟩ := spr.var
  have hfS : ∀ S ∈ spr.𝒳, ∀ f : kk[X], aeval L.formUniformizer f ∈ S := fun S hS f =>
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (spr.pin S hS))) (aeval_mem_adjoin_singleton kk _)
  have hsub : ∀ C ∈ t, Desingularization.LogRegularModels.spec C ⊆ spr.𝒳 := fun C hC => by rw [hX]; exact Set.subset_biUnion_of_mem hC
  have key : ∀ t' : Set (Subalgebra kk L.formField), t'.Finite → t' ⊆ t →
      ∃ f : kk[X], f ≠ 0 ∧ ∀ C ∈ t', ∀ S ∈ Desingularization.LogRegularModels.spec C, Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f) → S ∈ U := by
    intro t' ht'
    induction t', ht' using Set.Finite.induction_on with
    | empty => intro _; exact ⟨1, one_ne_zero, by simp⟩
    | @insert C₀ t'' _ _ ih =>
      intro hin
      obtain ⟨f₁, h₁, k₁⟩ := ih fun C hC => hin (Set.mem_insert_of_mem _ hC)
      have hC₀ := hin (Set.mem_insert C₀ t'')
      obtain ⟨f₂, h₂, k₂⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_polynomial_isUnitIn_mem_of_isAffineChart hB spr hU hcov (htc C₀ hC₀) (hsub C₀ hC₀)
      refine ⟨f₂ * f₁, mul_ne_zero h₂ h₁, ?_⟩
      intro C hC S hS hu
      have hSX : S ∈ spr.𝒳 := hsub C (hin hC) hS
      rw [map_mul] at hu
      rcases hC with rfl | hC
      · exact k₂ S hS (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_right_of_isUnitIn_mul (hfS S hSX f₁) (hfS S hSX f₂) (by rwa [mul_comm]))
      · exact k₁ C hC S hS (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_right_of_isUnitIn_mul (hfS S hSX f₂) (hfS S hSX f₁) hu)
  obtain ⟨f, hf, k⟩ := key t htf subset_rfl
  refine ⟨f, hf, fun S hS hu => ?_⟩
  rw [hX] at hS
  obtain ⟨C, hC, hSC⟩ := Set.mem_iUnion₂.1 hS
  exact k C hC S hSC hu

theorem algebraMap_mem_of_isUnitIn_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {w : g.Eb} (hw : g.vE w < 1) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K w)) (c : g.Eb) :
    algebraMap g.Eb K c ∈ R := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact R.zero_mem
  have hv0 : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pos_iff_ne_zero.mpr hv0)) hw
  have hc : g.vE (c * w ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    calc g.vE c * g.vE w ^ n ≤ g.vE c * (g.vE c)⁻¹ := mul_le_mul_of_nonneg_left hn.le zero_le
      _ = 1 := mul_inv_cancel₀ hv0
  have he : algebraMap g.Eb K c = algebraMap g.Eb K (c * w ^ n) * (algebraMap g.Eb K w)⁻¹ ^ n := by
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hc⟩ : g.vE.integer)) (pow_mem hU.2.2 n)
end

theorem one_mem_boundaryIdeal_of_isUnitIn_formUniformizer {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) {R : Subalgebra g.vE.integer A.K}
    (hR : R ∈ A.variety) (hU : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer) : (1 : A.K) ∈ A.F.π R := by
  have h1 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff L R L.formUniformizer).1 hU
  rw [L.embedding_formUniformizer_eq_uniformizer] at h1
  have hϖ0 : A.F.ϖ ≠ 0 := fun h => by
    have := A.F.nrm
    rw [h, map_zero] at this
    exact (Real.exp_pos (-1)).ne this
  rw [A.F.const R hR]
  refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap g.Eb A.K A.F.ϖ⁻¹, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_isUnitIn_of_valuation_lt_one R L.lt h1 _⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, ← map_mul, inv_mul_cancel₀ hϖ0, map_one]

theorem jacobianCriterionOnShrunkCurve_of_normalizedBlowup {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCriterionOnShrunkCurve g := by
  intro A L D ξs c hJ
  have hX := D.space_eq_spreadOut hB hV hI hN
  obtain ⟨f, hf, hfU⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_polynomial_isUnitIn_mem_of_spreadingOut hB D.spr (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOpenSubspace_setOf_satisfiesJacobianCriterion hB hV D.spr.var ξs c)
    (fun R hR hU => ⟨D.spr.sub R hR, hJ R hR (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_boundaryIdeal_of_isUnitIn_formUniformizer A L hR hU)⟩)
  obtain ⟨n, q, rfl, hq⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_eq_X_pow_mul_coeff_zero_ne_zero hf
  obtain ⟨h0, hO, hO'⟩ := Desingularization.SemistableReduction.LevelSubrings.aeval_formUniformizer_mem_subfieldIntegers_inv_mem L hq
  refine ⟨aeval L.formUniformizer q, h0, hO, hO', fun S hS => ?_, fun S hS hUh hUp hle => ?_⟩
  · rw [hX] at hS
    exact (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (D.spr.pin S hS))) (aeval_mem_adjoin_singleton kk _)
  · rw [hX] at hS
    refine (hfU S hS ?_).2 hle
    rw [map_mul, map_pow, aeval_X]
    exact Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn_of_isUnitIn (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_pow_of_isUnitIn_subalgebra hUp n) hUh

theorem jacobianCriterionOnShrunkCurve_of_isAlgClosed {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCriterionOnShrunkCurve g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.jacobianCriterionOnShrunkCurve_of_normalizedBlowup g (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormUniformizerPolynomial
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
open Polynomial Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem isUnitIn_right_of_isUnitIn_mul {S : Subalgebra kk Ks} {a b : Ks} (ha : a ∈ S) (hb : b ∈ S) (h : Desingularization.LogRegularModels.IsUnitIn S (a * b)) : Desingularization.LogRegularModels.IsUnitIn S b := by
  have ha0 := left_ne_zero_of_mul h.2.1
  have hb0 := right_ne_zero_of_mul h.2.1
  refine ⟨hb, hb0, ?_⟩
  have : b⁻¹ = a * (a * b)⁻¹ := by field_simp
  rw [this]; exact S.mul_mem ha h.2.2

theorem isUnitIn_mul_of_isUnitIn_of_isUnitIn {S : Subalgebra kk Ks} {a b : Ks} (ha : Desingularization.LogRegularModels.IsUnitIn S a) (hb : Desingularization.LogRegularModels.IsUnitIn S b) : Desingularization.LogRegularModels.IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow_of_isUnitIn_subalgebra {S : Subalgebra kk Ks} {a : Ks} (ha : Desingularization.LogRegularModels.IsUnitIn S a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn S (a ^ n) :=
  ⟨S.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact S.pow_mem ha.2.2 n⟩

def idealOfNonvanishingIn (hB : SubalgebraSpectrumProperties kk) (C : Subalgebra kk Ks) (U : Desingularization.LogRegularModels.Model kk Ks) : Ideal C where
  carrier := {f | ∀ S ∈ Desingularization.LogRegularModels.spec C, Desingularization.LogRegularModels.IsUnitIn S (f : Ks) → S ∈ U}
  zero_mem' := fun S _ h => absurd rfl h.2.1
  add_mem' := by
    intro a b ha hb S hS hu
    by_contra hne
    have hl : IsLocalSubalgebra S := (hB.spec_iff.1 hS).1
    have hCS : C ≤ S := (hB.spec_iff.1 hS).2.1
    have : ((a : Ks) + b) ∈ Desingularization.LogRegularModels.nonUnits S := by
      rw [← hB.nonU_add hl]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨hCS a.2, fun h => hne (ha S hS h)⟩)
        (Submodule.subset_span ⟨hCS b.2, fun h => hne (hb S hS h)⟩)
    exact this.2 hu
  smul_mem' := by
    intro c a ha S hS hu
    have hCS : C ≤ S := (hB.spec_iff.1 hS).2.1
    exact ha S hS (isUnitIn_right_of_isUnitIn_mul (hCS c.2) (hCS a.2) hu)
end

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_aeval_isUnitIn_mem_spec_of_isAffineChart (hB : SubalgebraSpectrumProperties kk) {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (spr : SpreadingOut L X)
    {s : Set (Subalgebra kk L.formField)} (hs : ∀ B ∈ s, Desingularization.LogRegularModels.IsAffineChart B) (hcov : ∀ R ∈ X, ∃ B ∈ s, L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec B)
    {C : Subalgebra kk L.formField} (hC : Desingularization.LogRegularModels.IsAffineChart C) (hCX : Desingularization.LogRegularModels.spec C ⊆ spr.𝒳) :
    ∃ f : kk[X], f.coeff 0 ≠ 0 ∧ ∀ S ∈ Desingularization.LogRegularModels.spec C, Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f) → ∃ B ∈ s, S ∈ Desingularization.LogRegularModels.spec B := by
  set U : Desingularization.LogRegularModels.Model kk L.formField := {S | ∃ B ∈ s, S ∈ Desingularization.LogRegularModels.spec B} with hU
  have hpC : L.formUniformizer ∈ C := hB.mem_local.2 fun R hR => spr.pin R (hCX hR)
  have hfC : ∀ f : kk[X], aeval L.formUniformizer f ∈ C := fun f =>
    (Algebra.adjoin_le (S := C) (Set.singleton_subset_iff.2 hpC)) (aeval_mem_adjoin_singleton kk _)
  let M : Submonoid C :=
    { carrier := {c | ∃ f : kk[X], f.coeff 0 ≠ 0 ∧ (c : L.formField) = aeval L.formUniformizer f}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro a b ⟨f, hf, ha⟩ ⟨f', hf', hb⟩
        exact ⟨f * f', by rw [mul_coeff_zero]; exact mul_ne_zero hf hf', by simp [ha, hb]⟩ }
  by_contra hcon
  have hdis : Disjoint ((idealOfNonvanishingIn hB C U : Ideal C) : Set C) (M : Set C) :=
    Set.disjoint_left.2 fun c hc ⟨f, hf, hcf⟩ => hcon ⟨f, hf, fun S hS hu => hc S hS (hcf ▸ hu)⟩
  obtain ⟨p, hp, hIp, hpM⟩ := Ideal.exists_le_prime_disjoint _ M hdis
  have hS : Desingularization.LogRegularModels.localizationAt C p ∈ Desingularization.LogRegularModels.spec C := ⟨p, hp, rfl⟩
  have hSX := hCX hS
  have hunit : ∀ f : kk[X], f.coeff 0 ≠ 0 → Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt C p) (aeval L.formUniformizer f) := fun f hf =>
    (AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨_, hfC f⟩).2 fun h => Set.disjoint_left.1 hpM h ⟨f, hf, rfl⟩
  have hLocalizationEqComap : ∃ R ∈ X, Desingularization.LogRegularModels.localizationAt C p = L.comapSubalgebra R := by
    by_cases hpi : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt C p) L.formUniformizer
    · apply spr.loc _ hSX
      apply subfieldIntegers_subset_of_isUnitIn_aeval L (hB.pt ⟨C, hC, hS⟩).2.1
      intro f hf
      obtain ⟨n, q, rfl, hq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero hf
      rw [map_mul, map_pow, aeval_X]
      exact isUnitIn_mul_of_isUnitIn_of_isUnitIn (isUnitIn_pow_of_isUnitIn_subalgebra hpi n) (hunit q hq)
    · obtain ⟨R, hR, -, h⟩ := spr.vert _ hSX ⟨spr.pin _ hSX, hpi⟩
      exact ⟨R, hR, h⟩
  obtain ⟨R, hR, hSR⟩ := hLocalizationEqComap
  obtain ⟨B, hBs, hRB⟩ := hcov R hR
  rw [← hSR] at hRB
  obtain ⟨a, ha, b, hb, hua, hub, hab⟩ := hB.refine hC (hs B hBs) hS hRB
  have haI : (⟨a, ha⟩ : C) ∈ idealOfNonvanishingIn hB C U := by
    intro T hT huT
    have h1 : T ∈ Desingularization.LogRegularModels.spec (away C a) := by rw [(hB.away_chart hC ha hua.2.1).2]; exact ⟨hT, huT⟩
    rw [hab, (hB.away_chart (hs B hBs) hb hub.2.1).2] at h1
    exact ⟨B, hBs, h1.1⟩
  exact (AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨a, ha⟩).1 hua (hIp haI)

theorem exists_aeval_isUnitIn_mem_spec_of_spreadingOut (hB : SubalgebraSpectrumProperties kk) {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (spr : SpreadingOut L X)
    {s : Set (Subalgebra kk L.formField)} (hs : ∀ B ∈ s, Desingularization.LogRegularModels.IsAffineChart B) (hcov : ∀ R ∈ X, ∃ B ∈ s, L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec B) :
    ∃ f : kk[X], f.coeff 0 ≠ 0 ∧ ∀ S ∈ spr.𝒳, Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f) → ∃ B ∈ s, S ∈ Desingularization.LogRegularModels.spec B := by
  obtain ⟨⟨t, htf, -, htc, hX⟩, -⟩ := spr.var
  have hfS : ∀ S ∈ spr.𝒳, ∀ f : kk[X], aeval L.formUniformizer f ∈ S := fun S hS f =>
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (spr.pin S hS))) (aeval_mem_adjoin_singleton kk _)
  have hsub : ∀ C ∈ t, Desingularization.LogRegularModels.spec C ⊆ spr.𝒳 := fun C hC => by rw [hX]; exact Set.subset_biUnion_of_mem hC
  have key : ∀ t' : Set (Subalgebra kk L.formField), t'.Finite → t' ⊆ t →
      ∃ f : kk[X], f.coeff 0 ≠ 0 ∧ ∀ C ∈ t', ∀ S ∈ Desingularization.LogRegularModels.spec C, Desingularization.LogRegularModels.IsUnitIn S (aeval L.formUniformizer f) → ∃ B ∈ s, S ∈ Desingularization.LogRegularModels.spec B := by
    intro t' ht'
    induction t', ht' using Set.Finite.induction_on with
    | empty => intro _; exact ⟨1, by simp, by simp⟩
    | @insert C₀ t'' _ _ ih =>
      intro hin
      obtain ⟨f₁, h₁, k₁⟩ := ih fun C hC => hin (Set.mem_insert_of_mem _ hC)
      have hC₀ := hin (Set.mem_insert C₀ t'')
      obtain ⟨f₂, h₂, k₂⟩ := exists_aeval_isUnitIn_mem_spec_of_isAffineChart hB spr hs hcov (htc C₀ hC₀) (hsub C₀ hC₀)
      refine ⟨f₂ * f₁, by rw [mul_coeff_zero]; exact mul_ne_zero h₂ h₁, ?_⟩
      intro C hC S hS hu
      have hSX : S ∈ spr.𝒳 := hsub C (hin hC) hS
      rw [map_mul] at hu
      rcases hC with rfl | hC
      · exact k₂ S hS (isUnitIn_right_of_isUnitIn_mul (hfS S hSX f₁) (hfS S hSX f₂) (by rwa [mul_comm]))
      · exact k₁ C hC S hS (isUnitIn_right_of_isUnitIn_mul (hfS S hSX f₂) (hfS S hSX f₁) hu)
  obtain ⟨f, hf, k⟩ := key t htf subset_rfl
  refine ⟨f, hf, fun S hS hu => ?_⟩
  rw [hX] at hS
  obtain ⟨C, hC, hSMemC⟩ := Set.mem_iUnion₂.1 hS
  exact k C hC S hSMemC hu

end Desingularization.SemistableReduction.LevelSubrings

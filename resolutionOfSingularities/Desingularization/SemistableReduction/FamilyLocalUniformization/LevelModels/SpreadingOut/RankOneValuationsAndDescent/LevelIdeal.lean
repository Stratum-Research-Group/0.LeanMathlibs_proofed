import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.UnitDenominatorFractions
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace LevelIdeal

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem spanIn_subset {S : Subalgebra kk F} {T : Set F} (h : T ⊆ S) : Desingularization.LogRegularModels.spanIn S T ⊆ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact S.mul_mem r.2 hx

theorem mem_spanIn_of_mem {S : Subalgebra kk F} {T : Set F} {x : F} (hx : x ∈ T) : x ∈ Desingularization.LogRegularModels.spanIn S T :=
  Submodule.subset_span hx

theorem mul_mem_spanIn {S : Subalgebra kk F} {T : Set F} {a x : F} (ha : a ∈ S) (hx : x ∈ Desingularization.LogRegularModels.spanIn S T) :
    a * x ∈ Desingularization.LogRegularModels.spanIn S T := by
  have : a * x = (⟨a, ha⟩ : S) • x := rfl
  rw [this]; exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn_eq {S : Subalgebra kk F} (T : Set F) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn S T) = Desingularization.LogRegularModels.spanIn S T := by
  show (Submodule.span S (Submodule.span S T : Set F) : Set F) = _
  rw [Submodule.span_eq]; rfl

theorem spanIn_eq_of_isUnitIn_mem {S : Subalgebra kk F} {T : Set F} (hT : T ⊆ S) {u : F} (hu : Desingularization.LogRegularModels.IsUnitIn S u)
    (huT : u ∈ Desingularization.LogRegularModels.spanIn S T) : Desingularization.LogRegularModels.spanIn S T = S := by
  apply subset_antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_subset hT)
  intro x hx
  have : x = (x * u⁻¹) * u := by rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
  rw [this]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (S.mul_mem hx hu.2.2) huT

theorem spanIn_eq_spanIn_image_of_eq_div_isUnitIn {S : Subalgebra kk F} {T : Set F} (a u : F → F) (hau : ∀ t ∈ T, t = a t / u t)
    (hu : ∀ t ∈ T, Desingularization.LogRegularModels.IsUnitIn S (u t)) : Desingularization.LogRegularModels.spanIn S T = Desingularization.LogRegularModels.spanIn S (a '' T) := by
  apply subset_antisymm
  · show (Submodule.span S T : Set F) ⊆ (Submodule.span S (a '' T) : Set F)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro t ht
    rw [hau t ht, div_eq_mul_inv, mul_comm]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (hu t ht).2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem ⟨t, ht, rfl⟩)
  · show (Submodule.span S (a '' T) : Set F) ⊆ (Submodule.span S T : Set F)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    have : a t = u t * t := by
      have h := hau t ht
      rw [eq_div_iff (hu t ht).2.1] at h
      rw [← h, mul_comm]
    show a t ∈ Desingularization.LogRegularModels.spanIn S T
    rw [this]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (hu t ht).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem ht)

theorem spanIn_one (S : Subalgebra kk F) : Desingularization.LogRegularModels.spanIn S {1} = S := by
  apply subset_antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_subset (by simp [S.one_mem]))
  intro x hx
  have : x = x * 1 := (mul_one x).symm
  rw [this]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn hx (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem rfl)
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Desingularization.LogRegularModels.IdealSheaf kk L.formField := by
  classical
  exact fun S => if L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S then L.comapSet (J (L.baseChangeLocalization S)) else (S : Set L.formField)

theorem levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra kk L.formField} (h : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J S = L.comapSet (J (L.baseChangeLocalization S)) := by
  classical
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal; rw [if_pos h]

theorem levelIdeal_eq_of_formUniformizer_not_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra kk L.formField} (h : L.formUniformizer ∉ Desingularization.LogRegularModels.nonUnits S) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J S = (S : Set L.formField) := by
  classical
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal; rw [if_neg h]

theorem formUniformizer_mem_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.formUniformizer ∈ L.comapSubalgebra R := by
  show L.incl L.formUniformizer ∈ R
  rw [Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L.lt.le

theorem formUniformizer_ne_zero (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer ≠ 0 := by
  intro h
  have := Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer L
  rw [h, map_zero] at this
  exact L.ne ((map_eq_zero_iff _ (algebraMap g.Eb K).injective).1 this.symm)

theorem algebraMap_uniformizer_mem (R : Subalgebra g.vE.integer K) : algebraMap g.Eb K g.π ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ g.π_lt.le

theorem formUniformizer_isUnitIn_of_not_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hR : ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer := by
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h; exact hR ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R, h⟩
  obtain ⟨y, -, hy1, hy⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_comapSubalgebra L R, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_ne_zero L, ?_⟩
  show L.incl L.formUniformizer⁻¹ ∈ R
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  have : L.incl L.formUniformizer⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [map_inv₀, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer, hy, map_mul]
    have hy0 : algebraMap g.Eb K y ≠ 0 := by
      intro h0; apply hU.2.1; rw [hy, map_mul, h0, mul_zero]
    field_simp
  rw [this]; exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R y hy1) hU.2.2

theorem formUniformizer_mem_nonUnits_of_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hR : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_comapSubalgebra L R, fun hu => hR.2 ?_⟩
  have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
    have : L.incl (L.formUniformizer)⁻¹ ∈ R := hu.2.2
    rwa [map_inv₀, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer] at this
  obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_mul
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R, (map_ne_zero _).2 g.π_ne, ?_⟩
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
    rw [← map_pow, hN, map_mul]
  have he0 : algebraMap g.Eb K e ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
  have hπ : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
    rw [inv_pow, h2]; field_simp
  rw [h1]; exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R e he) (R.pow_mem hinv' N)

theorem exists_pow_formUniformizer_mem_of_mem_radical {R : Subalgebra g.vE.integer K} (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {I : Set K}
    (hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I = I) (hc : algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R I) :
    ∃ M : ℕ, L.incl (L.formUniformizer ^ M) ∈ I := by
  obtain ⟨-, n, hn⟩ := hc
  rw [hI] at hn
  obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_mul
  refine ⟨N * n, ?_⟩
  have : L.incl (L.formUniformizer ^ (N * n)) = algebraMap g.Eb K (e ^ n) * (algebraMap g.Eb K g.π) ^ n := by
    rw [map_pow, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer, pow_mul, ← map_pow, hN, map_mul, mul_pow, map_pow, mul_comm]
  rw [this, ← hI]
  have hmem : algebraMap g.Eb K (e ^ n) ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ (by rw [map_pow]; exact pow_le_one₀ zero_le' he)
  have : algebraMap g.Eb K (e ^ n) * (algebraMap g.Eb K g.π) ^ n = (⟨_, hmem⟩ : R) • (algebraMap g.Eb K g.π) ^ n := rfl
  rw [this]; exact Submodule.smul_mem _ _ (show _ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I by rw [hI]; exact hn)

theorem exists_eq_span_image_of_idealIsOfLevelOn {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ T : Set L.formField, T ⊆ (L.comapSubalgebra R : Set L.formField) ∧ J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T) := by
  obtain ⟨cs, -, hcs, hX⟩ := s.cov
  have hR' := hR; rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  obtain ⟨T, -, hTA, hT⟩ := hLev A (hcs A hA).1 (hcs A hA).2 hAX
  obtain ⟨p, hp, rfl⟩ := hRA
  refine ⟨T, fun t ht => ?_, hT _ ⟨p, hp, rfl⟩⟩
  exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra p (hTA ht)
end

end LevelIdeal
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationSpecLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace LevelIdeal

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {F : Type u} [Field F] [Algebra k F]

theorem span_subset_of_subset {S : Subalgebra vk.integer F} {T : Set F} (h : T ⊆ S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T ⊆ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact S.mul_mem r.2 hx

theorem mem_span_of_mem {S : Subalgebra vk.integer F} {T : Set F} {x : F} (hx : x ∈ T) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T :=
  Submodule.subset_span hx

theorem mul_mem_span {S : Subalgebra vk.integer F} {T : Set F} {a x : F} (ha : a ∈ S) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T) :
    a * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T := by
  have : a * x = (⟨a, ha⟩ : S) • x := rfl
  rw [this]; exact Submodule.smul_mem _ _ hx

theorem span_span {S : Subalgebra vk.integer F} (T : Set F) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T := by
  show (Submodule.span S (Submodule.span S T : Set F) : Set F) = _
  rw [Submodule.span_eq]; rfl

theorem span_eq_of_isUnitIn_mem {S : Subalgebra vk.integer F} {T : Set F} (hT : T ⊆ S) {u : F} (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S u)
    (huT : u ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T = S := by
  apply subset_antisymm (span_subset_of_subset hT)
  intro x hx
  have : x = (x * u⁻¹) * u := by rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
  rw [this]; exact mul_mem_span (S.mul_mem hx hu.2.2) huT

theorem span_one (S : Subalgebra vk.integer F) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {1} = S := by
  apply subset_antisymm (span_subset_of_subset (by simp [S.one_mem]))
  intro x hx
  have : x = x * 1 := (mul_one x).symm
  rw [this]; exact mul_mem_span hx (mem_span_of_mem rfl)
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelIdeal (L : FunctionFieldForm g K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField := by
  classical
  exact fun S => if L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S then L.restrictSet (J (L.baseChangePoint S)) else (S : Set L.FormField)

theorem levelIdeal_eq_restrictSet_baseChangePoint (L : FunctionFieldForm g K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra L.valuation.integer L.FormField} (h : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    levelIdeal L J S = L.restrictSet (J (L.baseChangePoint S)) := by
  classical
  unfold levelIdeal; rw [if_pos h]

theorem levelIdeal_eq_of_uniformizerForm_not_mem_nonunitsIn (L : FunctionFieldForm g K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra L.valuation.integer L.FormField} (h : L.uniformizerForm ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    levelIdeal L J S = (S : Set L.FormField) := by
  classical
  unfold levelIdeal; rw [if_neg h]

theorem uniformizerForm_mem_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.uniformizerForm ∈ L.restrictSubalgebra R := by
  show L.incl L.uniformizerForm ∈ R
  rw [FunctionFieldFormOver.inclusion_uniformizerForm]; exact algebraMap_mem_of_valuation_le_one R _ L.lt.le

theorem uniformizerForm_ne_zero (L : FunctionFieldForm g K) : L.uniformizerForm ≠ 0 := by
  intro h
  have := FunctionFieldFormOver.inclusion_uniformizerForm L
  rw [h, map_zero] at this
  exact L.ne ((map_eq_zero_iff _ (algebraMap g.Eb K).injective).1 this.symm)

theorem uniformizer_mem (R : Subalgebra g.vE.integer K) : algebraMap g.Eb K g.π ∈ R := algebraMap_mem_of_valuation_le_one R _ g.π_lt.le

theorem isUnitIn_uniformizerForm_of_not_isVertical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hR : ¬ IsVertical g R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) L.uniformizerForm := by
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h; exact hR ⟨uniformizer_mem R, h⟩
  obtain ⟨y, -, hy1, hy⟩ := L.unif g.π (L.le g.uniformizer_mem_discreteSubfield) g.π_lt
  refine ⟨uniformizerForm_mem_restrictSubalgebra L R, uniformizerForm_ne_zero L, ?_⟩
  show L.incl L.uniformizerForm⁻¹ ∈ R
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  have : L.incl L.uniformizerForm⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [map_inv₀, FunctionFieldFormOver.inclusion_uniformizerForm, hy, map_mul]
    have hy0 : algebraMap g.Eb K y ≠ 0 := by
      intro h0; apply hU.2.1; rw [hy, map_mul, h0, mul_zero]
    field_simp
  rw [this]; exact R.mul_mem (algebraMap_mem_of_valuation_le_one R y hy1) hU.2.2

theorem uniformizerForm_mem_nonunitsIn_of_isVertical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hR : IsVertical g R) :
    L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
  refine ⟨uniformizerForm_mem_restrictSubalgebra L R, fun hu => hR.2 ?_⟩
  have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
    have : L.incl (L.uniformizerForm)⁻¹ ∈ R := hu.2.2
    rwa [map_inv₀, FunctionFieldFormOver.inclusion_uniformizerForm] at this
  obtain ⟨N, e, he, hN⟩ := exists_uniformizer_pow_eq_uniformizer_mul L
  refine ⟨uniformizer_mem R, (map_ne_zero _).2 g.π_ne, ?_⟩
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
    rw [← map_pow, hN, map_mul]
  have he0 : algebraMap g.Eb K e ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
  have hπ : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
    rw [inv_pow, h2]; field_simp
  rw [h1]; exact R.mul_mem (algebraMap_mem_of_valuation_le_one R e he) (R.pow_mem hinv' N)

theorem exists_pow_uniformizerForm_mem {R : Subalgebra g.vE.integer K} (L : FunctionFieldForm g K) {I : Set K}
    (hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I = I) (hc : algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R I) :
    ∃ M : ℕ, L.incl (L.uniformizerForm ^ M) ∈ I := by
  obtain ⟨-, n, hn⟩ := hc
  rw [hI] at hn
  obtain ⟨N, e, he, hN⟩ := exists_uniformizer_pow_eq_uniformizer_mul L
  refine ⟨N * n, ?_⟩
  have : L.incl (L.uniformizerForm ^ (N * n)) = algebraMap g.Eb K (e ^ n) * (algebraMap g.Eb K g.π) ^ n := by
    rw [map_pow, FunctionFieldFormOver.inclusion_uniformizerForm, pow_mul, ← map_pow, hN, map_mul, mul_pow, map_pow, mul_comm]
  rw [this, ← hI]
  have hmem : algebraMap g.Eb K (e ^ n) ∈ R := algebraMap_mem_of_valuation_le_one R _ (by rw [map_pow]; exact pow_le_one₀ zero_le' he)
  have : algebraMap g.Eb K (e ^ n) * (algebraMap g.Eb K g.π) ^ n = (⟨_, hmem⟩ : R) • (algebraMap g.Eb K g.π) ^ n := rfl
  rw [this]; exact Submodule.smul_mem _ _ (show _ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I by rw [hI]; exact hn)

theorem uniformizerForm_mem_of_mem_model {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ s.𝒳) :
    L.uniformizerForm ∈ S := by
  obtain ⟨R, -, rfl⟩ := s.loc S hS
  exact uniformizerForm_mem_restrictSubalgebra L R

theorem exists_isVertical_eq_restrictSubalgebra_of_mem_model {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ s.𝒳)
    (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : ∃ R ∈ X, IsVertical g R ∧ S = L.restrictSubalgebra R := by
  obtain ⟨R, hR, rfl⟩ := s.loc S hS
  refine ⟨R, hR, ?_, rfl⟩
  by_contra h
  exact hv.2 (isUnitIn_uniformizerForm_of_not_isVertical L h)

def IsLocallyGeneratedAtLevel (L : FunctionFieldForm g K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  ∀ R ∈ X, ∃ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ IsChartDefinedOverForm L A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧
    ∃ T : Set L.FormField, T.Finite ∧ T ⊆ (L.restrictSubalgebra A : Set L.FormField) ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, J R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (L.incl '' T)

theorem isLocallyGeneratedAtLevel_of_idealHasFormOnCharts {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : IdealHasFormOnCharts L X J) : IsLocallyGeneratedAtLevel L X J := by
  intro R hR
  obtain ⟨cs, -, hcs, hX⟩ := s.cov
  have hR' := hR; rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  exact ⟨A, (hcs A hA).1, (hcs A hA).2, hAX, hRA, hLev A (hcs A hA).1 (hcs A hA).2 hAX⟩

theorem exists_subset_restrictSubalgebra_span_eq {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : IsLocallyGeneratedAtLevel L X J) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    ∃ T : Set L.FormField, T ⊆ (L.restrictSubalgebra R : Set L.FormField) ∧ J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T) := by
  obtain ⟨A, -, -, -, hRA, T, -, hTA, hT⟩ := hLev R hR
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨T, fun t ht => mem_localizationAt_of_mem_rankOneBase p (hTA ht), hT _ ⟨p, hp, rfl⟩⟩
end

end LevelIdeal
end Desingularization.SemistableReduction.LevelIdeals

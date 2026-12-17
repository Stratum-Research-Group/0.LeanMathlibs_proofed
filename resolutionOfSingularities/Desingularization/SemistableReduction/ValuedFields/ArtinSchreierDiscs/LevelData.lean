import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.BaseRingEmbedding
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InjectiveSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.DerivationDecomposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasSubst_of_constantCoeff (c : Fin j → series j P) (hc : ∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0) : HasSubst c :=
  hasSubst_of_constantCoeff_zero (fun m => (hc m).2)

lemma constantCoeff_subst {c : Fin j → series j P} (hc : ∀ m, constantCoeff (c m) = 0) (f : series j P) :
    constantCoeff (subst c f) = constantCoeff f := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h1 : constantCoeff (subst c (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero ha hc (by simp)
  have h2 : subst c (C (constantCoeff f) : series j P) = C (constantCoeff f) := by
    have := (substAlgHom ha).commutes (constantCoeff f)
    rw [coe_substAlgHom] at this
    simpa [MvPowerSeries.algebraMap_apply] using this
  rw [subst_sub ha, h2, map_sub, constantCoeff_C] at h1
  exact sub_eq_zero.1 h1

lemma hasBoundedCoeffs_subst {c : Fin j → series j P} (hc : ∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0) {g : series j P}
    (hg : IsBounded g) : IsBounded (subst c g) := by
  obtain ⟨B, hB⟩ := hg
  exact ⟨B, fun I => by
    obtain ⟨K, hK⟩ := exists_coeff_subst_le c hc g I
    exact hK.trans (hB K)⟩

lemma isInjectiveSubst_comp {a b : Fin j → series j P} (ha : ComparisonInjective a) (hb : ComparisonInjective b) :
    ComparisonInjective (fun m => subst a (b m)) := by
  have ha' := hasSubst_of_constantCoeff a ha.1
  have hb' := hasSubst_of_constantCoeff b hb.1
  refine ⟨fun m => ⟨isIntegral_subst a ha.1 _ (hb.1 m).1,
    constantCoeff_subst_eq_zero ha' (fun m => (ha.1 m).2) (hb.1 m).2⟩, fun g hg I => ?_⟩
  obtain ⟨I', hI'⟩ := hb.2 g hg I
  obtain ⟨I'', hI''⟩ := ha.2 (subst b g) (hasBoundedCoeffs_subst hb.1 hg) I'
  refine ⟨I'', hI'.trans (hI''.trans (le_of_eq ?_))⟩
  rw [subst_comp_subst_apply hb' ha']

lemma subst_injective_of_isInjectiveSubst {c : Fin j → series j P} (hc : ComparisonInjective c) {g : series j P} (hg : IsBounded g)
    (h0 : subst c g = 0) : g = 0 := by
  ext I
  obtain ⟨I', hI'⟩ := hc.2 g hg I
  rw [h0, map_zero, norm_zero] at hI'
  simpa using norm_le_zero_iff.1 hI'

lemma isInjectiveSubst_X : ComparisonInjective (fun m => (X m : series j P)) := by
  refine ⟨fun m => ⟨fun I => ?_, by simp⟩, fun g _ I => ⟨I, ?_⟩⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [show (fun m => (X m : series j P)) = X from rfl, subst_self]; rfl

lemma isIntegral_of_hasBoundedCoeffs {f : series j P} (hf : IntegralityCondition f) : IsBounded f := ⟨1, hf⟩

def orderIdeal (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (p : ℕ) (N : ℕ) (f : series j P) :
    Prop := IntegralityCondition f ∧ Annihilates T i (p ^ N) f

def coordinateFunction (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (p : ℕ) (N : ℕ)
    (c : Fin j → series j P) : Prop :=
  ComparisonInjective c ∧ (∀ g : series j P, IntegralityCondition g → orderIdeal T i p N (subst c g)) ∧
    (∀ f, orderIdeal T i p N f → ∃ g : series j P, IntegralityCondition g ∧ f = subst c g)

variable (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (p : ℕ)

lemma coordinate_zero : coordinateFunction T i p 0 (fun m => (X m : series j P)) := by
  refine ⟨isInjectiveSubst_X, fun g hg => ?_, fun f hf => ⟨f, hf.1, ?_⟩⟩
  · rw [show (fun m => (X m : series j P)) = X from rfl, subst_self]
    exact ⟨hg, fun n h0 hn => by rw [pow_zero] at hn; omega⟩
  · rw [show (fun m => (X m : series j P)) = X from rfl, subst_self]; rfl

structure LevelData (N : ℕ) where
  e : Fin j → series j P
  m₀ : Fin j
  κ : P
  crd : coordinateFunction T i p N e
  hH : divisor T i (p ^ N) (e m₀) = C κ
  hW : ∀ m, m ≠ m₀ → Annihilates T i (p ^ (N + 1)) (e m)
  hκ : κ ≠ 0
  hbd : ∀ f, orderIdeal T i p N f → ∀ I, ‖coeff I (divisor T i (p ^ N) f)‖ ≤ ‖κ‖
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

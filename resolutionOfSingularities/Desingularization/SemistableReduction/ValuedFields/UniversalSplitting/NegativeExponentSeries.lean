import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.IndexSlice
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {α β : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma isIntegral_rename {G : MvPowerSeries β Q} (hG : IntegralityCondition G) : IntegralityCondition (rename (Sum.inl : β → β ⊕ Fin 1) G) := by
  intro L
  obtain ⟨K, e, rfl⟩ := index_surjective L
  rw [coeff_index_rename]
  split_ifs
  · exact hG K
  · simp

lemma isIntegral_X {σ : Type} (s : σ) : IntegralityCondition (X s : MvPowerSeries σ Q) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma isIntegral_lift {S : α → MvPowerSeries β Q} (hS : ∀ l, IntegralityCondition (S l)) (o : Option α) : IntegralityCondition (liftRing S o) := by
  cases o with
  | none => exact isIntegral_X _
  | some l => exact isIntegral_rename (hS l)

lemma constantCoeff_lift {S : α → MvPowerSeries β Q} (hS : ∀ l, constantCoeff (S l) = 0) (o : Option α) :
    constantCoeff (liftRing S o) = 0 := by
  cases o with
  | none => simp [liftRing]
  | some l => simp [liftRing, constantCoeff_rename, hS]

lemma hasBoundedCoeffs_subst_of_isIntegral {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h0 : ∀ s, constantCoeff (a s) = 0)
    (hi : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ Q} (hf : IsBounded f) : IsBounded (subst a f) :=
  ⟨supNorm f, fun L => Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le h0 hi (supNorm_nonneg _) (norm_coeff_le_supNorm hf) L⟩

lemma supNorm_subst_le_of_isIntegral {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h0 : ∀ s, constantCoeff (a s) = 0)
    (hi : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ Q} (hf : IsBounded f) : supNorm (subst a f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg _) fun L => Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le h0 hi (supNorm_nonneg _) (norm_coeff_le_supNorm hf) L

theorem le_supNorm_lift [Fintype α] {S : α → MvPowerSeries β Q} (hS0 : ∀ l, constantCoeff (S l) = 0)
    (hSi : ∀ l, IntegralityCondition (S l)) (hiso : ∀ c : MvPowerSeries α Q, IsBounded c → supNorm c ≤ supNorm (subst S c))
    {H : MvPowerSeries (Option α) Q} (hH : IsBounded H) : supNorm H ≤ supNorm (subst (liftRing S) H) := by
  have hb : IsBounded (subst (liftRing S) H) := hasBoundedCoeffs_subst_of_isIntegral (constantCoeff_lift hS0) (isIntegral_lift hSi) hH
  refine supNorm_le (supNorm_nonneg _) fun d => ?_
  rw [eq_optionIndex d]
  set e := d none
  set I := Finsupp.comapDomain some d (Option.some_injective α).injOn
  have hsl : IsBounded (slice e H) := ⟨supNorm H, fun I => norm_coeff_le_supNorm hH _⟩
  calc ‖coeff (orderIndex e I) H‖ = ‖coeff I (slice e H)‖ := rfl
    _ ≤ supNorm (slice e H) := norm_coeff_le_supNorm hsl I
    _ ≤ supNorm (subst S (slice e H)) := hiso _ hsl
    _ ≤ supNorm (subst (liftRing S) H) := supNorm_le (supNorm_nonneg _) fun K => by
        rw [← coeff_subst_lift S hS0 H K e]; exact norm_coeff_le_supNorm hb _

noncomputable def negativeExponent : Option α → MvPowerSeries (Option α) Q :=
  fun o => o.elim (-X none) fun l => X (some l)

lemma negSeries_eq : (negativeExponent : Option α → MvPowerSeries (Option α) Q) =
    (fun o : Option α => o.elim (-1 : Q) fun _ => 1) • X := by
  funext o
  cases o <;> simp [negativeExponent]

lemma norm_coeff_negSeries (H : MvPowerSeries (Option α) Q) (d : Option α →₀ ℕ) :
    ‖coeff d (subst (negativeExponent (Q := Q)) H)‖ = ‖coeff d H‖ := by
  rw [negSeries_eq, ← rescale_eq_subst, coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  rw [Finset.prod_eq_one (fun o _ => by cases o <;> simp), one_mul]

lemma hasBoundedCoeffs_negSeries {H : MvPowerSeries (Option α) Q} (hH : IsBounded H) : IsBounded (subst (negativeExponent (Q := Q)) H) :=
  ⟨supNorm H, fun d => by rw [norm_coeff_negSeries]; exact norm_coeff_le_supNorm hH d⟩

lemma supNorm_negSeries {H : MvPowerSeries (Option α) Q} (hH : IsBounded H) : supNorm (subst (negativeExponent (Q := Q)) H) = supNorm H := by
  refine le_antisymm (supNorm_le (supNorm_nonneg _) fun d => ?_) (supNorm_le (supNorm_nonneg _) fun d => ?_)
  · rw [norm_coeff_negSeries]; exact norm_coeff_le_supNorm hH d
  · rw [← norm_coeff_negSeries]; exact norm_coeff_le_supNorm (hasBoundedCoeffs_negSeries hH) d

theorem coeff_subst_flow [Fintype α] {φ : α → MvPowerSeries (Option α) Q}
    (h0 : ∀ m, constantCoeff (φ m) = 0)
    (hφ : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries α Q))
    (h : MvPowerSeries α Q) (I : α →₀ ℕ) : coeff (orderIndex 0 I) (subst φ h) = coeff I h := by
  classical
  have hs : HasSubst φ := hasSubst_of_constantCoeff_zero h0
  let e : α ↪ Option α := ⟨some, Option.some_injective α⟩
  have hk : ∀ m, killCompl e (φ m) = X m := by
    intro m; ext J
    rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
    exact hφ m J
  have ho : orderIndex 0 I = Finsupp.embDomain e I := by simp [orderIndex, e]
  rw [coeff_subst hs, ho]
  have h1 : ∀ d : α →₀ ℕ, coeff (Finsupp.embDomain e I) (d.prod fun s k => φ s ^ k) =
      if d = I then 1 else 0 := by
    intro d
    rw [← coeff_killCompl, map_finsuppProd]
    simp only [map_pow, hk]
    rw [← monomial_one_eq, coeff_monomial]
    split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1.symm h2) | (exact absurd h2.symm h1)
  simp_rw [h1, smul_ite, smul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl, smul_eq_mul, mul_one]

lemma le_supNorm_flow [Fintype α] {φ : α → MvPowerSeries (Option α) Q}
    (h0 : ∀ m, constantCoeff (φ m) = 0) (hi : ∀ m, IntegralityCondition (φ m))
    (hφ : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries α Q))
    {h : MvPowerSeries α Q} (hh : IsBounded h) : supNorm h ≤ supNorm (subst φ h) :=
  supNorm_le (supNorm_nonneg _) fun I => by
    rw [← coeff_subst_flow h0 hφ h I]; exact norm_coeff_le_supNorm (hasBoundedCoeffs_subst_of_isIntegral h0 hi hh) _

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem automorphism_leftInverse {χ : Fin j → GlobalFrames.series j Q} (hχ : Desingularization.SemistableReduction.RegularModels.HullDynamics.autIdentityComponent χ) :
    ∃ G : Fin j → GlobalFrames.series j Q, (∀ m, GlobalFrames.IsIntegral (G m) ∧ constantCoeff (G m) = 0) ∧
      (∀ m, subst χ (G m) = X m) ∧ ∀ m, subst G (χ m) = X m := by
  have hlin : ∀ a b, coeff (Finsupp.single b 1) (χ a) = constantCoeff (pairing b (χ a)) := by
    intro a b
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (χ a)).det‖ = 1 := by
    have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (χ a)) =
        (Matrix.of fun a b => pairing b (χ a)).map constantCoeff := by
      ext a b; rw [Matrix.of_apply, hlin]; rfl
    rw [this, show ((Matrix.of fun a b => pairing b (χ a)).map constantCoeff).det =
      constantCoeff (Matrix.of fun a b => pairing b (χ a)).det from (RingHom.map_det _ _).symm]
    exact hχ.1.2
  obtain ⟨G, hGA, h1, h2⟩ := inv_zero (fun m => (hχ.1.1 m).1) hχ.2 hdet
  have hG0 : ∀ m, constantCoeff (G m) = 0 := fun m => norm_le_zero_iff.1 (hGA m).2
  refine ⟨G, fun m => ⟨(hGA m).1, hG0 m⟩, fun m => ?_, fun m => ?_⟩
  · rw [← comp_eq_subst hχ.2]; exact h1 m
  · rw [← comp_eq_subst hG0]; exact h2 m

theorem supNorm_subst_automorphism {χ : Fin j → GlobalFrames.series j Q} (hχ : Desingularization.SemistableReduction.RegularModels.HullDynamics.autIdentityComponent χ) {g : GlobalFrames.series j Q} (hg : IsBounded g) :
    supNorm (subst χ g) = supNorm g := by
  obtain ⟨G, hG, -, h2⟩ := automorphism_leftInverse hχ
  have hsχ : HasSubst χ := hasSubst_of_constantCoeff_zero hχ.2
  have hsG : HasSubst G := hasSubst_of_constantCoeff_zero fun m => (hG m).2
  refine le_antisymm (supNorm_subst_le_of_isIntegral hχ.2 (fun m => (hχ.1.1 m).1) hg) ?_
  have hb : IsBounded (subst χ g) := hasBoundedCoeffs_subst_of_isIntegral hχ.2 (fun m => (hχ.1.1 m).1) hg
  have : subst G (subst χ g) = g := by
    rw [subst_comp_subst_apply hsχ hsG, funext h2, subst_self]; rfl
  calc supNorm g = supNorm (subst G (subst χ g)) := by rw [this]
    _ ≤ supNorm (subst χ g) := supNorm_subst_le_of_isIntegral (fun m => (hG m).2) (fun m => (hG m).1) hb

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm

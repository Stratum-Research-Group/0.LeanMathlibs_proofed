import Desingularization.SemistableReduction.DerivationLifting.SubstitutionWithLastVariable
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {α β : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma coeffsNormLeOne_rename_inl {G : MvPowerSeries β Q} (hG : CoeffsNormLeOne G) : CoeffsNormLeOne (rename (Sum.inl : β → β ⊕ Fin 1) G) := by
  intro L
  obtain ⟨K, e, rfl⟩ := exists_eq_monomialIndexWithLast L
  rw [coeff_monomialIndexWithLast_rename]
  split_ifs
  · exact hG K
  · simp

lemma coeffsNormLeOne_X {σ : Type} (s : σ) : CoeffsNormLeOne (X s : MvPowerSeries σ Q) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma coeffsNormLeOne_substWithLastVariable {S : α → MvPowerSeries β Q} (hS : ∀ l, CoeffsNormLeOne (S l)) (o : Option α) : CoeffsNormLeOne (substWithLastVariable S o) := by
  cases o with
  | none => exact coeffsNormLeOne_X _
  | some l => exact coeffsNormLeOne_rename_inl (hS l)

lemma constantCoeff_substWithLastVariable {S : α → MvPowerSeries β Q} (hS : ∀ l, constantCoeff (S l) = 0) (o : Option α) :
    constantCoeff (substWithLastVariable S o) = 0 := by
  cases o with
  | none => simp [substWithLastVariable]
  | some l => simp [substWithLastVariable, constantCoeff_rename, hS]

lemma isBdd_subst_of_coeffsNormLeOne {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h0 : ∀ s, constantCoeff (a s) = 0)
    (hi : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun L => Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le h0 hi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf) L⟩

lemma supNorm_subst_le_of_coeffsNormLeOne {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h0 : ∀ s, constantCoeff (a s) = 0)
    (hi : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun L => Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le h0 hi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf) L

theorem supNorm_le_supNorm_subst_substWithLastVariable [Fintype α] {S : α → MvPowerSeries β Q} (hS0 : ∀ l, constantCoeff (S l) = 0)
    (hSi : ∀ l, CoeffsNormLeOne (S l)) (hiso : ∀ c : MvPowerSeries α Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst S c))
    {H : MvPowerSeries (Option α) Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.supNorm H ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (substWithLastVariable S) H) := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (substWithLastVariable S) H) := isBdd_subst_of_coeffsNormLeOne (constantCoeff_substWithLastVariable hS0) (coeffsNormLeOne_substWithLastVariable hSi) hH
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_
  rw [eq_optionIndex_none_comapDomain d]
  set e := d none
  set I := Finsupp.comapDomain some d (Option.some_injective α).injOn
  have hsl : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeffSliceOfNone e H) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm H, fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH _⟩
  calc ‖coeff (optionIndex e I) H‖ = ‖coeff I (coeffSliceOfNone e H)‖ := rfl
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (coeffSliceOfNone e H) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hsl I
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst S (coeffSliceOfNone e H)) := hiso _ hsl
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (substWithLastVariable S) H) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => by
        rw [← coeff_subst_substWithLastVariable S hS0 H K e]
        exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb _

noncomputable def negNoneSubst : Option α → MvPowerSeries (Option α) Q :=
  fun o => o.elim (-X none) fun l => X (some l)

lemma negNoneSubst_eq_smul_X : (negNoneSubst : Option α → MvPowerSeries (Option α) Q) =
    (fun o : Option α => o.elim (-1 : Q) fun _ => 1) • X := by
  funext o
  cases o <;> simp [negNoneSubst]

lemma norm_coeff_subst_negNoneSubst (H : MvPowerSeries (Option α) Q) (d : Option α →₀ ℕ) :
    ‖coeff d (subst (negNoneSubst (Q := Q)) H)‖ = ‖coeff d H‖ := by
  rw [negNoneSubst_eq_smul_X, ← rescale_eq_subst, coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  rw [Finset.prod_eq_one (fun o _ => by cases o <;> simp), one_mul]

lemma isBdd_subst_negNoneSubst {H : MvPowerSeries (Option α) Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (negNoneSubst (Q := Q)) H) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm H, fun d => by rw [norm_coeff_subst_negNoneSubst]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH d⟩

lemma supNorm_subst_negNoneSubst {H : MvPowerSeries (Option α) Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.supNorm (subst (negNoneSubst (Q := Q)) H) = Desingularization.NonarchimedeanAnalysis.supNorm H := by
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_)
  · rw [norm_coeff_subst_negNoneSubst]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH d
  · rw [← norm_coeff_subst_negNoneSubst]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_subst_negNoneSubst hH) d

theorem coeff_optionIndex_zero_subst [Fintype α] {φ : α → MvPowerSeries (Option α) Q}
    (h0 : ∀ m, constantCoeff (φ m) = 0)
    (hφ : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries α Q))
    (h : MvPowerSeries α Q) (I : α →₀ ℕ) : coeff (optionIndex 0 I) (subst φ h) = coeff I h := by
  classical
  have hs : HasSubst φ := hasSubst_of_constantCoeff_zero h0
  let e : α ↪ Option α := ⟨some, Option.some_injective α⟩
  have hk : ∀ m, killCompl e (φ m) = X m := by
    intro m
    ext J
    rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
    exact hφ m J
  have ho : optionIndex 0 I = Finsupp.embDomain e I := by simp [optionIndex, e]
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

lemma supNorm_le_supNorm_subst_of_coeff_some_eq_X [Fintype α] {φ : α → MvPowerSeries (Option α) Q}
    (h0 : ∀ m, constantCoeff (φ m) = 0) (hi : ∀ m, CoeffsNormLeOne (φ m))
    (hφ : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries α Q))
    {h : MvPowerSeries α Q} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) : Desingularization.NonarchimedeanAnalysis.supNorm h ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst φ h) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by
    rw [← coeff_optionIndex_zero_subst h0 hφ h I]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_subst_of_coeffsNormLeOne h0 hi hh) _

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem exists_isInt_two_sided_subst_inverse_of_isAutFixingOrigin {χ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hχ : Desingularization.SemistableReduction.UniversalPolydiscs.IsAutFixingOrigin χ) :
    ∃ G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G m) ∧ constantCoeff (G m) = 0) ∧
      (∀ m, subst χ (G m) = X m) ∧ ∀ m, subst G (χ m) = X m := by
  have hlin : ∀ a b, coeff (Finsupp.single b 1) (χ a) = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)) := by
    intro a b
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (χ a)).det‖ = 1 := by
    have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (χ a)) =
        (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)).map constantCoeff := by
      ext a b
      rw [Matrix.of_apply, hlin]
      rfl
    rw [this, show ((Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)).map constantCoeff).det =
      constantCoeff (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (χ a)).det from (RingHom.map_det _ _).symm]
    exact hχ.1.2
  obtain ⟨G, hGA, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hχ.1.1 m).1) hχ.2 hdet
  have hG0 : ∀ m, constantCoeff (G m) = 0 := fun m => norm_le_zero_iff.1 (hGA m).2
  refine ⟨G, fun m => ⟨(hGA m).1, hG0 m⟩, fun m => ?_, fun m => ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hχ.2]
    exact h1 m
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG0]
    exact h2 m

theorem supNorm_subst_of_isAutFixingOrigin {χ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hχ : Desingularization.SemistableReduction.UniversalPolydiscs.IsAutFixingOrigin χ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  obtain ⟨G, hG, -, h2⟩ := exists_isInt_two_sided_subst_inverse_of_isAutFixingOrigin hχ
  have hsχ : HasSubst χ := hasSubst_of_constantCoeff_zero hχ.2
  have hsG : HasSubst G := hasSubst_of_constantCoeff_zero fun m => (hG m).2
  refine le_antisymm (supNorm_subst_le_of_coeffsNormLeOne hχ.2 (fun m => (hχ.1.1 m).1) hg) ?_
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst χ g) := isBdd_subst_of_coeffsNormLeOne hχ.2 (fun m => (hχ.1.1 m).1) hg
  have : subst G (subst χ g) = g := by
    rw [subst_comp_subst_apply hsχ hsG, funext h2, subst_self]
    rfl
  calc Desingularization.NonarchimedeanAnalysis.supNorm g = Desingularization.NonarchimedeanAnalysis.supNorm (subst G (subst χ g)) := by rw [this]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) := supNorm_subst_le_of_coeffsNormLeOne (fun m => (hG m).2) (fun m => (hG m).1) hb

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation

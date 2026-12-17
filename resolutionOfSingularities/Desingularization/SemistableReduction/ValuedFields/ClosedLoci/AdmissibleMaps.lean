import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsAdmissible (τ : Fin j → series j P) : Prop := ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

noncomputable def comp (τ σ : Fin j → series j P) : Fin j → series j P := fun m => comparison τ (σ m)

noncomputable def point (τ : Fin j → series j P) (a : Fin j → P) : Fin j → P := fun m => evalAt a (τ m)

noncomputable def identity : Fin j → series j P := fun m => X m

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, h⟩

lemma sup_le_one {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : supNorm f ≤ 1 := supNorm_le zero_le_one h

lemma hasIntegralCoeffs_of_supNorm_le {f : series j P} (hf : IsBounded f) (h : supNorm f ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f :=
  fun I => (norm_coeff_le_supNorm hf I).trans h

lemma exists_admissible_retraction {τ σ : Fin j → series j P} {a : Fin j → P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) (ha : IsInDomain a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ σ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  let b : Fin j ⊕ (Fin j ⊕ Fin j) → P :=
    Sum.elim (fun m => constantCoeff (τ m)) (Sum.elim (fun m => constantCoeff (σ m)) a)
  have hb : ∀ x, ‖b x‖ < 1 := by
    rintro (m | m | m)
    · exact (hτ m).2
    · exact (hσ m).2
    · exact ha m
  obtain ⟨ρ, h0, h1, h⟩ := exists_radius hb
  exact ⟨ρ, h0, h1, fun m => ⟨(hτ m).1, h (Sum.inl m)⟩, fun m => ⟨(hσ m).1, h (Sum.inr (Sum.inl m))⟩,
    fun m => h (Sum.inr (Sum.inr m))⟩

lemma zero_mem_domain : IsInDomain (0 : Fin j → P) := fun m => by simp

lemma isAdmissibleMap_of_admissible {ρ : ℝ} {τ : Fin j → series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ) (hρ : ρ < 1) : IsAdmissible τ :=
  fun m => ⟨(h m).1, lt_of_le_of_lt (h m).2 hρ⟩

lemma isAdmissibleMap_of_isAutomorphism {τ : Fin j → series j P} (h : IsAutomorphism τ) : IsAdmissible τ := h.1

lemma hasIntegralCoeffs_X (l : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X l : series j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma comp_id (τ : Fin j → series j P) : comp τ identity = τ := by
  funext m; exact comp_X τ m

lemma id_comp (τ : Fin j → series j P) : comp identity τ = τ := by
  funext m; exact comp_X_eq_self (τ m)

lemma evalAt_zero (f : series j P) : evalAt (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [monomial_zero]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    simp only [Pi.zero_apply]
    exact zero_pow (Finsupp.mem_support_iff.1 hm)

lemma map_zero (τ : Fin j → series j P) : point τ 0 = fun m => constantCoeff (τ m) := by
  funext m; exact evalAt_zero _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissibleMap_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) : IsAdmissible (comp τ σ) := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_retraction hτ hσ (zero_mem_domain (P := P))
  exact isAdmissibleMap_of_admissible (isAdmissible_comp hτ' hσ' h0 h1.le) h1

lemma hasBoundedCoeffs_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : IsBounded f) : IsBounded (comparison τ f) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_retraction hτ hτ (zero_mem_domain (P := P))
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_comp hτ' h0 h1.le hf

lemma sup_le_of_le {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : IsBounded f) :
    supNorm (comparison τ f) ≤ supNorm f := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_retraction hτ hτ (zero_mem_domain (P := P))
  exact supNorm_comp_le hτ' h0 h1.le hf

lemma hasIntegralCoeffs_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (comparison τ f) :=
  hasIntegralCoeffs_of_supNorm_le (hasBoundedCoeffs_comp hτ (hasBoundedCoeffs_of_hasIntegralCoeffs hf))
    ((sup_le_of_le hτ (hasBoundedCoeffs_of_hasIntegralCoeffs hf)).trans (sup_le_one hf))

lemma comp_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) {f : series j P} (hf : IsBounded f) :
    comparison τ (comparison σ f) = comparison (comp τ σ) f := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_retraction hτ hσ (zero_mem_domain (P := P))
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_comp hτ' hσ' h0 h1 hf

lemma comp_assoc {τ σ δ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) (hδ : IsAdmissible δ) :
    comp τ (comp σ δ) = comp (comp τ σ) δ := by
  funext m; exact comp_comp hτ hσ (hasBoundedCoeffs_of_hasIntegralCoeffs (hδ m).1)

lemma mem_domain_point {τ : Fin j → series j P} (hτ : IsAdmissible τ) {a : Fin j → P} (ha : IsInDomain a) : IsInDomain (point τ a) := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_admissible_retraction hτ hτ ha
  exact fun m => lt_of_le_of_lt (norm_evalAt_le hτ' h0 h1.le hρ m) h1

lemma evalAt_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {a : Fin j → P} (ha : IsInDomain a) {f : series j P}
    (hf : IsBounded f) : evalAt a (comparison τ f) = evalAt (point τ a) f := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_admissible_retraction hτ hτ ha
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.evalAt_comp hτ' h0 h1 hρ hf

lemma point_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) {a : Fin j → P} (ha : IsInDomain a) :
    point (comp τ σ) a = point σ (point τ a) := by
  funext m; exact evalAt_comp hτ ha (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ m).1)

lemma constantCoeff_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← evalAt_zero, evalAt_comp hτ zero_mem_domain hf, map_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → series j P)} {ρ : ℝ}

lemma isAdmissibleMap_of_mem (hΔ : FreeFiniteAction Δ ρ) {δ : Fin j → series j P} (h : δ ∈ Δ) : IsAdmissible δ := isAdmissibleMap_of_isAutomorphism (hΔ.aut δ h).1

lemma comp_mem (hΔ : FreeFiniteAction Δ ρ) {δ δ' : Fin j → series j P} (h : δ ∈ Δ) (h' : δ' ∈ Δ) :
    comp δ δ' ∈ Δ := hΔ.mul δ h δ' h'

lemma id_mem (hΔ : FreeFiniteAction Δ ρ) : (identity : Fin j → series j P) ∈ Δ := hΔ.one

lemma exists_leftInverse (hΔ : FreeFiniteAction Δ ρ) {δ : Fin j → series j P} (h : δ ∈ Δ) :
    ∃ δ' ∈ Δ, comp δ' δ = identity := by
  obtain ⟨σ', hσ', h1, -⟩ := isAutomorphism_inv (hΔ.aut δ h).1
  have hfin : Finite Δ := hΔ.fin.to_subtype
  let F : Δ → Δ := fun y => ⟨comp y.1 δ, comp_mem hΔ y.2 h⟩
  have hinj : Function.Injective F := by
    intro y y' hyy
    have e : comp y.1 δ = comp y'.1 δ := congrArg Subtype.val hyy
    apply Subtype.ext
    have : comp (comp y.1 δ) σ' = comp (comp y'.1 δ) σ' := by rw [e]
    rwa [← comp_assoc (isAdmissibleMap_of_mem hΔ y.2) (isAdmissibleMap_of_mem hΔ h) (isAdmissibleMap_of_isAutomorphism hσ'),
      ← comp_assoc (isAdmissibleMap_of_mem hΔ y'.2) (isAdmissibleMap_of_mem hΔ h) (isAdmissibleMap_of_isAutomorphism hσ'),
      show comp δ σ' = identity from funext h1, comp_id, comp_id] at this
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨identity, id_mem hΔ⟩
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

noncomputable def group (hΔ : FreeFiniteAction Δ ρ) : Group Δ :=
  letI : Mul Δ := ⟨fun x y => ⟨comp x.1 y.1, comp_mem hΔ x.2 y.2⟩⟩
  letI : One Δ := ⟨⟨identity, id_mem hΔ⟩⟩
  letI : Inv Δ := ⟨fun x => ⟨(exists_leftInverse hΔ x.2).choose, (exists_leftInverse hΔ x.2).choose_spec.1⟩⟩
  Group.ofLeftAxioms
    (fun a b c => Subtype.ext (comp_assoc (isAdmissibleMap_of_mem hΔ a.2) (isAdmissibleMap_of_mem hΔ b.2) (isAdmissibleMap_of_mem hΔ c.2)).symm)
    (fun a => Subtype.ext (id_comp a.1)) (fun a => Subtype.ext (exists_leftInverse hΔ a.2).choose_spec.2)

lemma valuation_mul (hΔ : FreeFiniteAction Δ ρ) (x y : Δ) : letI := group hΔ; (x * y).1 = comp x.1 y.1 := rfl

lemma valuation_one (hΔ : FreeFiniteAction Δ ρ) : letI := group hΔ; (1 : Δ).1 = identity := rfl

lemma comp_pow (hΔ : FreeFiniteAction Δ ρ) (x : Δ) {f : series j P} (hf : IsBounded f) (n : ℕ) :
    letI := group hΔ; comparison (x ^ n).1 f = (comparison x.1)^[n] f := by
  letI := group hΔ
  induction n generalizing f with
  | zero => rw [pow_zero, valuation_one, Function.iterate_zero, id]; exact comp_X_eq_self f
  | succ n ih =>
    rw [pow_succ, valuation_mul, ← comp_comp (isAdmissibleMap_of_mem hΔ (x ^ n).2) (isAdmissibleMap_of_mem hΔ x.2) hf,
      ih (hasBoundedCoeffs_comp (isAdmissibleMap_of_mem hΔ x.2) hf), Function.iterate_succ_apply]

lemma map_pow (hΔ : FreeFiniteAction Δ ρ) (x : Δ) (n : ℕ) :
    letI := group hΔ; point (x ^ (n + 1)).1 0 = point x.1 (point (x ^ n).1 0) := by
  letI := group hΔ
  rw [pow_succ, valuation_mul, point_comp (isAdmissibleMap_of_mem hΔ (x ^ n).2) (isAdmissibleMap_of_mem hΔ x.2) zero_mem_domain]

noncomputable def stabilizer (hΔ : FreeFiniteAction Δ ρ) (f : series j P) (hf : IsBounded f) : @Subgroup Δ (group hΔ) := by
  letI := group hΔ
  exact
  { carrier := {x | comparison x.1 f = f}
    mul_mem' := fun {a b} ha hb => by
      show comparison (comp a.1 b.1) f = f
      rw [← comp_comp (isAdmissibleMap_of_mem hΔ a.2) (isAdmissibleMap_of_mem hΔ b.2) hf, show comparison b.1 f = f from hb]; exact ha
    one_mem' := comp_X_eq_self f
    inv_mem' := fun {x} hx => by
      have hx' : comparison x.1 f = f := hx
      show comparison x⁻¹.1 f = f
      calc comparison x⁻¹.1 f = comparison x⁻¹.1 (comparison x.1 f) := by rw [hx']
        _ = comparison (comp x⁻¹.1 x.1) f := comp_comp (isAdmissibleMap_of_mem hΔ x⁻¹.2) (isAdmissibleMap_of_mem hΔ x.2) hf
        _ = f := by
          rw [show comp x⁻¹.1 x.1 = identity from congrArg Subtype.val (inv_mul_cancel x)]
          exact comp_X_eq_self f }

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

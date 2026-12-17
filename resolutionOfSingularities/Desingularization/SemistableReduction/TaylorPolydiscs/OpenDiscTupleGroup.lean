import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralOpenDiscTuple (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

noncomputable def tupleComp (τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)

noncomputable def pointMap (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)

noncomputable def idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m

lemma isBounded_of_isIntegral {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma supNorm_le_one_of_isIntegral {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h

lemma isIntegral_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h

lemma exists_admissible_radius_lt_one {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j → P} (hτ : IsIntegralOpenDiscTuple τ) (hσ : IsIntegralOpenDiscTuple σ) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  let b : Fin j ⊕ (Fin j ⊕ Fin j) → P :=
    Sum.elim (fun m => constantCoeff (τ m)) (Sum.elim (fun m => constantCoeff (σ m)) a)
  have hb : ∀ x, ‖b x‖ < 1 := by
    rintro (m | m | m)
    · exact (hτ m).2
    · exact (hσ m).2
    · exact ha m
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  exact ⟨ρ, h0, h1, fun m => ⟨(hτ m).1, h (Sum.inl m)⟩, fun m => ⟨(hσ m).1, h (Sum.inr (Sum.inl m))⟩,
    fun m => h (Sum.inr (Sum.inr m))⟩

lemma inDisc_zero : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp

lemma isIntegralOpenDiscTuple_of_admissible {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ : ρ < 1) : IsIntegralOpenDiscTuple τ :=
  fun m => ⟨(h m).1, lt_of_le_of_lt (h m).2 hρ⟩

lemma isIntegralOpenDiscTuple_of_isAut {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : IsIntegralOpenDiscTuple τ := h.1

lemma isIntegral_X (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma tupleComp_idTuple (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : tupleComp τ idTuple = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X τ m

lemma idTuple_tupleComp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : tupleComp idTuple τ = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (τ m)

lemma evalAt_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    simp only [Pi.zero_apply]
    exact zero_pow (Finsupp.mem_support_iff.1 hm)

lemma pointMap_zero (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : pointMap τ 0 = fun m => constantCoeff (τ m) := by
  funext m; exact evalAt_zero _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isIntegralOpenDiscTuple_tupleComp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) (hσ : IsIntegralOpenDiscTuple σ) : IsIntegralOpenDiscTuple (tupleComp τ σ) := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_radius_lt_one hτ hσ (inDisc_zero (P := P))
  exact isIntegralOpenDiscTuple_of_admissible (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hτ' hσ' h0 h1.le) h1

lemma isBounded_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_radius_lt_one hτ hτ (inDisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ' h0 h1.le hf

lemma supNorm_comp_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_radius_lt_one hτ hτ (inDisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ' h0 h1.le hf

lemma isIntegral_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) :=
  isIntegral_of_supNorm_le_one (isBounded_comp hτ (isBounded_of_isIntegral hf))
    ((supNorm_comp_le hτ (isBounded_of_isIntegral hf)).trans (supNorm_le_one_of_isIntegral hf))

lemma comp_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) (hσ : IsIntegralOpenDiscTuple σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (tupleComp τ σ) f := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_radius_lt_one hτ hσ (inDisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτ' hσ' h0 h1 hf

lemma tupleComp_assoc {τ σ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) (hσ : IsIntegralOpenDiscTuple σ) (hδ : IsIntegralOpenDiscTuple δ) :
    tupleComp τ (tupleComp σ δ) = tupleComp (tupleComp τ σ) δ := by
  funext m; exact comp_comp hτ hσ (isBounded_of_isIntegral (hδ m).1)

lemma inDisc_pointMap {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (pointMap τ a) := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_admissible_radius_lt_one hτ hτ ha
  exact fun m => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hτ' h0 h1.le hρ m) h1

lemma evalAt_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (pointMap τ a) f := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_admissible_radius_lt_one hτ hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ' h0 h1 hρ hf

lemma pointMap_tupleComp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) (hσ : IsIntegralOpenDiscTuple σ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    pointMap (tupleComp τ σ) a = pointMap σ (pointMap τ a) := by
  funext m; exact evalAt_comp hτ ha (isBounded_of_isIntegral (hσ m).1)

lemma constantCoeff_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalAt_zero, evalAt_comp hτ inDisc_zero hf, pointMap_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

lemma isIntegralOpenDiscTuple_of_mem (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : δ ∈ Δ) : IsIntegralOpenDiscTuple δ := isIntegralOpenDiscTuple_of_isAut (hΔ.aut δ h).1

lemma tupleComp_mem (hΔ : IsFreeAutGroup Δ ρ) {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : δ ∈ Δ) (h' : δ' ∈ Δ) :
    tupleComp δ δ' ∈ Δ := hΔ.mul δ h δ' h'

lemma idTuple_mem (hΔ : IsFreeAutGroup Δ ρ) : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ Δ := hΔ.one

lemma exists_tupleComp_eq_idTuple (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : δ ∈ Δ) :
    ∃ δ' ∈ Δ, tupleComp δ' δ = idTuple := by
  obtain ⟨σ', hσ', h1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism (hΔ.aut δ h).1
  have hfin : Finite Δ := hΔ.fin.to_subtype
  let F : Δ → Δ := fun y => ⟨tupleComp y.1 δ, tupleComp_mem hΔ y.2 h⟩
  have hinj : Function.Injective F := by
    intro y y' hyy
    have e : tupleComp y.1 δ = tupleComp y'.1 δ := congrArg Subtype.val hyy
    apply Subtype.ext
    have : tupleComp (tupleComp y.1 δ) σ' = tupleComp (tupleComp y'.1 δ) σ' := by rw [e]
    rwa [← tupleComp_assoc (isIntegralOpenDiscTuple_of_mem hΔ y.2) (isIntegralOpenDiscTuple_of_mem hΔ h) (isIntegralOpenDiscTuple_of_isAut hσ'),
      ← tupleComp_assoc (isIntegralOpenDiscTuple_of_mem hΔ y'.2) (isIntegralOpenDiscTuple_of_mem hΔ h) (isIntegralOpenDiscTuple_of_isAut hσ'),
      show tupleComp δ σ' = idTuple from funext h1, tupleComp_idTuple, tupleComp_idTuple] at this
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨idTuple, idTuple_mem hΔ⟩
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

noncomputable def compGroup (hΔ : IsFreeAutGroup Δ ρ) : Group Δ :=
  letI : Mul Δ := ⟨fun x y => ⟨tupleComp x.1 y.1, tupleComp_mem hΔ x.2 y.2⟩⟩
  letI : One Δ := ⟨⟨idTuple, idTuple_mem hΔ⟩⟩
  letI : Inv Δ := ⟨fun x => ⟨(exists_tupleComp_eq_idTuple hΔ x.2).choose, (exists_tupleComp_eq_idTuple hΔ x.2).choose_spec.1⟩⟩
  Group.ofLeftAxioms
    (fun a b c => Subtype.ext (tupleComp_assoc (isIntegralOpenDiscTuple_of_mem hΔ a.2) (isIntegralOpenDiscTuple_of_mem hΔ b.2) (isIntegralOpenDiscTuple_of_mem hΔ c.2)).symm)
    (fun a => Subtype.ext (idTuple_tupleComp a.1)) (fun a => Subtype.ext (exists_tupleComp_eq_idTuple hΔ a.2).choose_spec.2)

lemma val_mul (hΔ : IsFreeAutGroup Δ ρ) (x y : Δ) : letI := compGroup hΔ; (x * y).1 = tupleComp x.1 y.1 := rfl

lemma val_one (hΔ : IsFreeAutGroup Δ ρ) : letI := compGroup hΔ; (1 : Δ).1 = idTuple := rfl

lemma comp_pow (hΔ : IsFreeAutGroup Δ ρ) (x : Δ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    letI := compGroup hΔ; Desingularization.NonarchimedeanAnalysis.Polydisc.comp (x ^ n).1 f = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1)^[n] f := by
  letI := compGroup hΔ
  induction n generalizing f with
  | zero => rw [pow_zero, val_one, Function.iterate_zero, id]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
  | succ n ih =>
    rw [pow_succ, val_mul, ← comp_comp (isIntegralOpenDiscTuple_of_mem hΔ (x ^ n).2) (isIntegralOpenDiscTuple_of_mem hΔ x.2) hf,
      ih (isBounded_comp (isIntegralOpenDiscTuple_of_mem hΔ x.2) hf), Function.iterate_succ_apply]

lemma pointMap_pow (hΔ : IsFreeAutGroup Δ ρ) (x : Δ) (n : ℕ) :
    letI := compGroup hΔ; pointMap (x ^ (n + 1)).1 0 = pointMap x.1 (pointMap (x ^ n).1 0) := by
  letI := compGroup hΔ
  rw [pow_succ, val_mul, pointMap_tupleComp (isIntegralOpenDiscTuple_of_mem hΔ (x ^ n).2) (isIntegralOpenDiscTuple_of_mem hΔ x.2) inDisc_zero]

noncomputable def stabilizer (hΔ : IsFreeAutGroup Δ ρ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : @Subgroup Δ (compGroup hΔ) := by
  letI := compGroup hΔ
  exact
  { carrier := {x | comp x.1 f = f}
    mul_mem' := fun {a b} ha hb => by
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (tupleComp a.1 b.1) f = f
      rw [← comp_comp (isIntegralOpenDiscTuple_of_mem hΔ a.2) (isIntegralOpenDiscTuple_of_mem hΔ b.2) hf, show Desingularization.NonarchimedeanAnalysis.Polydisc.comp b.1 f = f from hb]; exact ha
    one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
    inv_mem' := fun {x} hx => by
      have hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1 f = f := hx
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp x⁻¹.1 f = f
      calc Desingularization.NonarchimedeanAnalysis.Polydisc.comp x⁻¹.1 f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp x⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1 f) := by rw [hx']
        _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (tupleComp x⁻¹.1 x.1) f := comp_comp (isIntegralOpenDiscTuple_of_mem hΔ x⁻¹.2) (isIntegralOpenDiscTuple_of_mem hΔ x.2) hf
        _ = f := by
          rw [show tupleComp x⁻¹.1 x.1 = idTuple from congrArg Subtype.val (inv_mul_cancel x)]
          exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f }

end

end Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

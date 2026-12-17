import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsAdmissible (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

noncomputable def comp (τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)

noncomputable def evalPoint (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)

noncomputable def idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h

lemma exists_isAdmissibleSubst_of_isAdmissible {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j → P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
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

lemma inOpenUnitPolydisc_zero : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp

lemma isAdmissible_of_isAdmissibleSubst {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ : ρ < 1) : IsAdmissible τ :=
  fun m => ⟨(h m).1, lt_of_le_of_lt (h m).2 hρ⟩

lemma isAdmissible_of_isPolydiscAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : IsAdmissible τ := h.1

lemma hasIntegralCoeffs_X (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma comp_idTuple (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : comp τ idTuple = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X τ m

lemma idTuple_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : comp idTuple τ = τ := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (τ m)

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    simp only [Pi.zero_apply]
    exact zero_pow (Finsupp.mem_support_iff.1 hm)

lemma evalPoint_zero (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : evalPoint τ 0 = fun m => constantCoeff (τ m) := by
  funext m; exact evalTsum_zero _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissible_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) : IsAdmissible (comp τ σ) := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hσ (inOpenUnitPolydisc_zero (P := P))
  exact isAdmissible_of_isAdmissibleSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hτ' hσ' h0 h1.le) h1

lemma hasBoundedCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hτ (inOpenUnitPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ' h0 h1.le hf

lemma supNorm_comp_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hτ (inOpenUnitPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ' h0 h1.le hf

lemma hasIntegralCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_comp hτ (hasBoundedCoeffs_of_hasIntegralCoeffs hf))
    ((supNorm_comp_le hτ (hasBoundedCoeffs_of_hasIntegralCoeffs hf)).trans (supNorm_le_one_of_hasIntegralCoeffs hf))

lemma comp_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (comp τ σ) f := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hσ (inOpenUnitPolydisc_zero (P := P))
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτ' hσ' h0 h1 hf

lemma comp_assoc {τ σ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) (hδ : IsAdmissible δ) :
    comp τ (comp σ δ) = comp (comp τ σ) δ := by
  funext m; exact comp_comp hτ hσ (hasBoundedCoeffs_of_hasIntegralCoeffs (hδ m).1)

lemma inOpenUnitPolydisc_evalPoint {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalPoint τ a) := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hτ ha
  exact fun m => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hτ' h0 h1.le hρ m) h1

lemma evalTsum_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ a) f := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ' h0 h1 hρ hf

lemma evalPoint_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    evalPoint (comp τ σ) a = evalPoint σ (evalPoint τ a) := by
  funext m; exact evalTsum_comp hτ ha (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ m).1)

lemma constantCoeff_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, evalTsum_comp hτ inOpenUnitPolydisc_zero hf, evalPoint_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

lemma isAdmissible_of_mem (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : δ ∈ Δ) : IsAdmissible δ := isAdmissible_of_isPolydiscAutomorphism (hΔ.aut δ h).1

lemma comp_mem (hΔ : IsFreeAutGroup Δ ρ) {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : δ ∈ Δ) (h' : δ' ∈ Δ) :
    comp δ δ' ∈ Δ := hΔ.mul δ h δ' h'

lemma idTuple_mem (hΔ : IsFreeAutGroup Δ ρ) : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ Δ := hΔ.one

lemma exists_left_inverse_mem (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : δ ∈ Δ) :
    ∃ δ' ∈ Δ, comp δ' δ = idTuple := by
  obtain ⟨σ', hσ', h1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism (hΔ.aut δ h).1
  have hfin : Finite Δ := hΔ.fin.to_subtype
  let F : Δ → Δ := fun y => ⟨comp y.1 δ, comp_mem hΔ y.2 h⟩
  have hinj : Function.Injective F := by
    intro y y' hyy
    have e : comp y.1 δ = comp y'.1 δ := congrArg Subtype.val hyy
    apply Subtype.ext
    have : comp (comp y.1 δ) σ' = comp (comp y'.1 δ) σ' := by rw [e]
    rwa [← comp_assoc (isAdmissible_of_mem hΔ y.2) (isAdmissible_of_mem hΔ h) (isAdmissible_of_isPolydiscAutomorphism hσ'),
      ← comp_assoc (isAdmissible_of_mem hΔ y'.2) (isAdmissible_of_mem hΔ h) (isAdmissible_of_isPolydiscAutomorphism hσ'),
      show comp δ σ' = idTuple from funext h1, comp_idTuple, comp_idTuple] at this
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨idTuple, idTuple_mem hΔ⟩
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

noncomputable def group (hΔ : IsFreeAutGroup Δ ρ) : Group Δ :=
  letI : Mul Δ := ⟨fun x y => ⟨comp x.1 y.1, comp_mem hΔ x.2 y.2⟩⟩
  letI : One Δ := ⟨⟨idTuple, idTuple_mem hΔ⟩⟩
  letI : Inv Δ := ⟨fun x => ⟨(exists_left_inverse_mem hΔ x.2).choose, (exists_left_inverse_mem hΔ x.2).choose_spec.1⟩⟩
  Group.ofLeftAxioms
    (fun a b c => Subtype.ext (comp_assoc (isAdmissible_of_mem hΔ a.2) (isAdmissible_of_mem hΔ b.2) (isAdmissible_of_mem hΔ c.2)).symm)
    (fun a => Subtype.ext (idTuple_comp a.1)) (fun a => Subtype.ext (exists_left_inverse_mem hΔ a.2).choose_spec.2)

lemma coe_mul (hΔ : IsFreeAutGroup Δ ρ) (x y : Δ) : letI := group hΔ; (x * y).1 = comp x.1 y.1 := rfl

lemma coe_one (hΔ : IsFreeAutGroup Δ ρ) : letI := group hΔ; (1 : Δ).1 = idTuple := rfl

lemma comp_pow (hΔ : IsFreeAutGroup Δ ρ) (x : Δ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    letI := group hΔ; Desingularization.NonarchimedeanAnalysis.Polydisc.comp (x ^ n).1 f = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1)^[n] f := by
  letI := group hΔ
  induction n generalizing f with
  | zero => rw [pow_zero, coe_one, Function.iterate_zero, id]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
  | succ n ih =>
    rw [pow_succ, coe_mul, ← comp_comp (isAdmissible_of_mem hΔ (x ^ n).2) (isAdmissible_of_mem hΔ x.2) hf,
      ih (hasBoundedCoeffs_comp (isAdmissible_of_mem hΔ x.2) hf), Function.iterate_succ_apply]

lemma evalPoint_pow (hΔ : IsFreeAutGroup Δ ρ) (x : Δ) (n : ℕ) :
    letI := group hΔ; evalPoint (x ^ (n + 1)).1 0 = evalPoint x.1 (evalPoint (x ^ n).1 0) := by
  letI := group hΔ
  rw [pow_succ, coe_mul, evalPoint_comp (isAdmissible_of_mem hΔ (x ^ n).2) (isAdmissible_of_mem hΔ x.2) inOpenUnitPolydisc_zero]

noncomputable def stabilizer (hΔ : IsFreeAutGroup Δ ρ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : @Subgroup Δ (group hΔ) := by
  letI := group hΔ
  exact
  { carrier := {x | Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1 f = f}
    mul_mem' := fun {a b} ha hb => by
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (comp a.1 b.1) f = f
      rw [← comp_comp (isAdmissible_of_mem hΔ a.2) (isAdmissible_of_mem hΔ b.2) hf, show Desingularization.NonarchimedeanAnalysis.Polydisc.comp b.1 f = f from hb]; exact ha
    one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
    inv_mem' := fun {x} hx => by
      have hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1 f = f := hx
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp x⁻¹.1 f = f
      calc Desingularization.NonarchimedeanAnalysis.Polydisc.comp x⁻¹.1 f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp x⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp x.1 f) := by rw [hx']
        _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (comp x⁻¹.1 x.1) f := comp_comp (isAdmissible_of_mem hΔ x⁻¹.2) (isAdmissible_of_mem hΔ x.2) hf
        _ = f := by
          rw [show comp x⁻¹.1 x.1 = idTuple from congrArg Subtype.val (inv_mul_cancel x)]
          exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f }

end

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

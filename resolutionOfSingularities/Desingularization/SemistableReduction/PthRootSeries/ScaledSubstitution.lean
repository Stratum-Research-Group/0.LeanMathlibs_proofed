import Desingularization.SemistableReduction.PthRootSeries.IsometricComposition
import Desingularization.SemistableReduction.PthRootSeries.JacobianOfTranslate
import Desingularization.SemistableReduction.PthRootSeries.UniversalLeafOnDisc
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isBdd_map_of_isIsometric {g : P →+* P} (hg : IsIsometric g) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma comp_eq_map_of_comp_subst_eq_map {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffsNormLeOne (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : IsIsometric g) (hinj : ∀ f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f' →
      subst (fun l => map g (w l)) f = subst (fun l => map g (w l)) f' → f = f')
    {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) {τ τ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map g (w l)) (τ₁ m))
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (subst w (β' m)) = map g (subst w (β' m))) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₁ (β' m) = map g (β' m) := by
  obtain ⟨ρ, h0, h1', -, a₁, -⟩ := exists_common_adm_of_three_isAut hτ hτ₁ hτ
  apply hinj _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp a₁ h0 h1'.le (hβ' m)) (isBdd_map_of_isIsometric hg (hβ' m))
  rw [← cmp_subst_of_conj hw hg hτ hτ₁ h1 (hβ' m), h2 m, map_subst (fun l => (hw l).2) g]

lemma evalAt_subst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffsNormLeOne F) : Desingularization.NonarchimedeanAnalysis.evalTsum x (subst G F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m)) F :=
  (mvTaylorSubValue_subst_and_evalAt_subst hx hG hF).2

lemma mem_openUnitDisc_evalAt {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m) := fun m => (coeffsNormLeOne_mvTaylorSubValue_and_norm_evalAt_le hx (hG m).1).2.2.2 (hG m).2

lemma exists_mem_openUnitDisc_evalAt_eq_of_isArtinSchreierTower {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m := by
  have h := ((hTL j P hM r w hw).2.2.2 P (RingHom.id P) (fun x => rfl)).2.2 hM.ac z hz
  simp only [map_id, RingHom.id_apply] at h
  have hne : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Set.encard_empty] at h
    have : (p ^ r : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact this (by exact_mod_cast h.symm)
  obtain ⟨a, ha, haz⟩ := hne
  exact ⟨a, ha, haz⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma partialDeriv_C_mul (b : Fin j) (κ : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C κ * f) = C κ * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  ext K; simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C_mul]; ring

lemma jacobian_C_mul (κ : P) (β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => C κ * β' m) = C (κ ^ j) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β' := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C κ * β' a)) = (C κ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) • Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β' a) := by
    ext a b; simp [partialDeriv_C_mul]
  rw [this, Matrix.det_smul, Fintype.card_fin, map_pow]

lemma evalAt_jacobian_C_mul_ne_zero {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {κ : P} (hκ : κ ≠ 0) {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (h : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0) : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => C κ * β' m) ≠ 0 := by
  rw [jacobian_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (isBdd_jacobian β' hβ'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  exact mul_ne_zero (pow_ne_zero _ hκ) h

lemma coeffsNormLeOne_C_mul_of_norm_mul_le_one {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Cb : ℝ} (hCb : ∀ m I, ‖coeff I (β' m)‖ ≤ Cb) {κ : P}
    (hκ : ‖κ‖ * Cb ≤ 1) (hκ0 : 0 ≤ Cb) (m : Fin j) : CoeffsNormLeOne (C κ * β' m) := fun I => by
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hCb m I) (norm_nonneg _)).trans hκ

lemma subst_C_mul_eq_line {U : Fin j → PowerSeries P} (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {i : Fin j} {lam κ : P}
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) (m : Fin j) :
    (subst U (C κ * β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (C κ * β' m)) + if m = i then PowerSeries.C (κ * lam) * PowerSeries.X else 0 := by
  rw [subst_mul (hasSubst_of_constantCoeff_eq_zero hU0), subst_C, hline m, map_mul, constantCoeff_C]
  have hC : (C κ : MvPowerSeries Unit P) = PowerSeries.C κ := rfl
  rw [hC]
  split_ifs
  · simp only [map_mul]; ring
  · simp only [map_mul]; ring

lemma comp_C_mul_eq_C_div_mul_map {g : P →+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {κ : P} (hκ : g κ ≠ 0)
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β' m) = map g (β' m)) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C κ * β' m) = C (κ / g κ) * map g (C κ * β' m) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, h m, map_mul, map_C, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hκ]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower

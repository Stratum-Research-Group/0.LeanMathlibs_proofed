import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.ExtensionByZero
import Desingularization.SemistableReduction.LevelSubgroups.PerfectSubfieldRigidity
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

lemma norm_eq_of_norm_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {x y : Q}
    (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)
  rw [add_sub_cancel, max_eq_left h.le] at this
  exact this

theorem exists_isometry_eval_extendByZero_taylor {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
    {κ : DiscQuotientKind} (Y : LevelData p η t j hj κ) (E : BigIsometricExtension k P) (a₀ : Fin j → E.Q) (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) :
    ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ x : Y.KKj, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero a₀) (map (E.i : P →+* E.Q) (Y.tayj x)) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed E.Q := E.big.ac
  have : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete E.big.sph
  set a : Fin n → E.Q := extendByZero a₀ with ha_def
  have ha : ∀ m, ‖a m‖ < 1 := norm_extendByZero_lt_one ha₀
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hB : ∀ x : Y.KKj, ∀ I, ‖coeff I (map (E.i : P →+* E.Q) (Y.tayj x))‖ ≤ ‖x‖ := fun x I => by
    rw [coeff_map]; exact (E.iso _).trans_le (Y.tayj_le x I)
  have hBd : ∀ x : Y.KKj, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.tayj x)) := fun x => ⟨_, hB x⟩
  let σL : Y.KKj →+* E.Q :=
    { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.tayj x))
      map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one a
      map_mul' := fun x y => by
        simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hBd x) (hBd y)
      map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero a
      map_add' := fun x y => by
        simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hBd x) (hBd y) }
  have hσL : ∀ x, σL x = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.tayj x)) := fun x => rfl
  let ιK : Y.KKj →+* E.Q := (E.i : P →+* E.Q).comp Y.KKj.subtype
  have hιK : ∀ x, ‖ιK x‖ = ‖x‖ := fun x => E.iso _
  let eL : Y.KKj ≃+* ιK.fieldRange :=
    RingEquiv.ofBijective ιK.rangeRestrictField ⟨ιK.rangeRestrictField.injective,
      fun y => by obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩⟩
  have heL : ∀ x, ((eL x : ιK.fieldRange) : E.Q) = ιK x := fun x => rfl
  let σ : ιK.fieldRange →+* E.Q := σL.comp eL.symm.toRingHom
  have hσ : ∀ x : ιK.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : E.Q)‖ := by
    intro x hx
    obtain ⟨z, rfl⟩ := eL.surjective x
    have hz : z ≠ 0 := fun h => hx (by rw [h, map_zero])
    have h1 : σ (eL z) = σL z := by simp [σ]
    rw [h1, heL, hσL, hιK]
    have hc : constantCoeff (map (E.i : P →+* E.Q) (Y.tayj z)) = ιK z := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
    rw [← hc]
    calc _ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (map (E.i : P →+* E.Q) (Y.tayj z)) :=
          norm_eval_sub_constantCoeff_le hρ0 hρ1 hρ (hBd z)
      _ ≤ ρ * ‖z‖ := mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hB z)) hρ0
      _ < ‖z‖ := by
          have : 0 < ‖z‖ := norm_pos_iff.2 hz
          nlinarith
  obtain ⟨ρg, hρg1, hρg2⟩ := hSmallEmbeddingExtends E.Q E.big.sph ιK.fieldRange σ hσ
  have hval : ∀ x : Y.KKj, ρg (ιK x) = σL x := by
    intro x
    have := hρg2 (eL x)
    rw [heL] at this
    rw [this]; simp [σ]
  have hcomm : ∀ c : k, ρg (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    have hmem : algebraMap k P c ∈ Y.KKj := by
      refine Y.Kj_le ?_
      rw [Y.Kj_eq]
      exact le_sup_left (a := Y.T.K') (Y.T.le₁ (Y.T.P₀_k c))
    set z₀ : Y.KKj := ⟨algebraMap k P c, hmem⟩
    have hz : algebraMap k E.Q c = ιK z₀ := (E.i.commutes c).symm
    rw [hz, hval, hσL]
    have hC : Y.tayj z₀ = C (constantCoeff (Y.tayj z₀)) := by
      refine ringHom_eq_C_constantCoeff_of_forall_exists_pow_eq (p := p) Y.tayj fun N => ?_
      obtain ⟨y, hy, hyN⟩ := Desingularization.SemistableReduction.AnalyticFrames.FractionExtension.exists_pow_pow_eq_of_forall_exists_pow_eq (p := p) Y.T.P₀_perf N _ (Y.T.P₀_k c)
      have hyK : y ∈ Y.KKj := Y.Kj_le (by
        rw [Y.Kj_eq]; exact le_sup_left (a := Y.T.K') (Y.T.le₁ hy))
      exact ⟨⟨y, hyK⟩, Subtype.ext (by simp [hyN, z₀])⟩
    rw [hC, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Y.tayj_c]; rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := ρg) hcomm, fun x => ?_, fun x => ?_⟩
  · show ‖ρg x‖ = ‖x‖
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact norm_eq_of_norm_sub_lt (hρg1 x hx)
  · show ρg (ιK x) = _
    rw [hval]; rfl

end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

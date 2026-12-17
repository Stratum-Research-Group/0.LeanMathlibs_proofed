import Desingularization.SemistableReduction.EquivariantFamilies.RealizationFromHenselianSetup
import Desingularization.SemistableReduction.GoodOpenLoci.PointwiseWordDefs
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ParameterSnoc
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.TransportedPoint

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {m : ℕ}

noncomputable def paramsSnoc (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : Fin (m + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P (α i)) t

theorem paramsSnoc_castSucc (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) (i : Fin m) :
    paramsSnoc P α t (Fin.castSucc i) = P (α i) := Fin.snoc_castSucc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ _

theorem paramsSnoc_last (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : paramsSnoc P α t (Fin.last m) = t :=
  Fin.snoc_last (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _

theorem eq_of_mem_adjoin_singleton {L : Type*} [Field L] [Algebra k L] (φ ψ : K →ₐ[k] L) {ω : K} (h : φ ω = ψ ω)
    {x : K} (hx : x ∈ IntermediateField.adjoin k ({ω} : Set K)) : φ x = ψ x := by
  let E : IntermediateField k K :=
    { AlgHom.equalizer φ ψ with
      inv_mem' := fun y hy => by
        change φ y⁻¹ = ψ y⁻¹
        change φ y = ψ y at hy
        rw [map_inv₀, map_inv₀, hy] }
  have hle : IntermediateField.adjoin k ({ω} : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h)
  exact hle hx

theorem coe_eval_integer (U₀ : MvPolynomial (Fin m) v'.integer) (α : Fin m → v'.integer) :
    ((eval α U₀ : v'.integer) : K) = eval (fun i => (α i : K)) (map v'.integer.subtype U₀) := by
  rw [eval_map]
  change v'.integer.subtype (eval₂ (RingHom.id _) α U₀) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem evalAtPoint_paramsSnoc_rename (Ũ : MvPolynomial (Fin m) K) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    evalAtPoint P (paramsSnoc P α t) (rename Fin.castSucc Ũ) = P (eval α Ũ) := by
  rw [evalAtPoint_apply, eval₂_rename]
  change _ = (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (RingHom.id _) _ _)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext i
  exact paramsSnoc_castSucc P α t i

theorem isAdmissible_paramsSnoc {Ũ : MvPolynomial (Fin m) K} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f, ‖P f‖ = v f)
    (hU : ∀ mm, ‖P (Ũ.coeff mm)‖ ≤ 1) {α : Fin m → K} (hα : ∀ i, ‖P (α i)‖ ≤ 1) {t : Desingularization.AbsorbingWords.RealHahnSeries κ}
    (ht : ‖t‖ ≤ 1)
    (h0 : ∑ mm ∈ Ũ.support, (P (Ũ.coeff mm)).coeff 0 * ∏ i, (P (α i)).coeff 0 ^ mm i ≠ 0) :
    IsAdmissible v (rename Fin.castSucc Ũ) P (paramsSnoc P α t) := by
  have hc : ∀ i, ‖paramsSnoc P α t i‖ ≤ 1 := fun i => by
    induction i using Fin.lastCases with
    | last => rw [paramsSnoc_last]; exact ht
    | cast j => rw [paramsSnoc_castSucc]; exact hα j
  refine ⟨hP, hc, ?_⟩
  have e : (paramsSnoc P α t ∘ Fin.castSucc) = fun i => P (α i) := funext fun i => paramsSnoc_castSucc P α t i
  rw [evalAtPoint_apply, eval₂_rename, e]
  refine norm_eq_one_of_coeff_zero_ne_zero (Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le hα zero_le_one hU) ?_
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ hα hU]
  exact h0

theorem norm_paramsSnoc_sub_constantParameters_lt_one {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {α : Fin m → K} (hα : ∀ i, ‖P (α i)‖ ≤ 1)
    {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) (i : Fin (m + 1)) :
    ‖paramsSnoc P α s i - constantParameters (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖ < 1 := by
  induction i using Fin.lastCases with
  | last => rw [paramsSnoc_last, constantParameters_last]; exact Desingularization.SemistableReduction.EquivariantActions.TransportedPoint.norm_sub_C_coeff_zero_lt_one hs
  | cast j => rw [paramsSnoc_castSucc, constantParameters_castSucc]; exact Desingularization.SemistableReduction.EquivariantActions.TransportedPoint.norm_sub_C_coeff_zero_lt_one (hα j)

theorem transportedPoint_congr_parameters {U : MvPolynomial (Fin m) K} (B : SeriesEvaluationOnClosure.BaseData k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    {c c' : Fin m → Desingularization.AbsorbingWords.RealHahnSeries κ} (e : c = c') (h : IsAdmissible v U Q c) (h' : IsAdmissible v U Q c') : B.transportedPoint h = B.transportedPoint h' := by
  subst e; rfl

theorem exists_henselianPointAction_eq_transportedPoint (h2 : ExistsLetterOfBaseAtIntegerConstants.{u}) [IsAlgClosed κ] [Algebra.EssFiniteType k K]
    (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (Ũ : MvPolynomial (Fin m) K) (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc Ũ))
    {U₀ : MvPolynomial (Fin m) v'.integer} (hŨ : Ũ = map v'.integer.subtype U₀) (A : Finset K)
    (hG : IsIntegralGeneratingSet v' k A) (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (α : Fin m → K) (hα : ∀ i, v' (α i) ≤ 1) (hα1 : v' (eval α Ũ) = 1) :
    ∃ ℓ : FormalFlows.HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (h : IsAdmissible v (rename Fin.castSucc Ũ) P (paramsSnoc P α (s 0))), ℓ.act P s = B.transportedPoint h := by
  subst hŨ
  refine h2 k K κ v v' hv hr hinf inferInstance m U₀ B A hG hA (fun i => ⟨α i, hα i⟩) ?_
  rw [coe_eval_integer]
  exact hα1

end

end Desingularization.SemistableReduction.EquivariantActions.ParameterSnoc

namespace Desingularization.SemistableReduction.EquivariantActions
universe u x
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.TransportedPoint Desingularization.SemistableReduction.EquivariantActions.ParameterSnoc

theorem specWordAtSemiInvariant_of_exists_setup (h1 : ExistsSetupWithHenselianInverse.{u, x}) (h2 : ExistsLetterOfBaseAtIntegerConstants.{u}) : SpecWordAtSemiInvariant.{u, x} := by
  intro k K κ _ _ _ _ _ _ _ hinf v v' hv hr I N n E _ _ _ T S hc hHP i₀ j₀ R ρ ρi hρ hρi hMv M
    sh hBal hsh ω hχω hΦω
  classical
  by_cases hne : (Desingularization.AbsorbingWords.pointsOver k κ v).Nonempty
  swap
  · have hY : ¬ Nonempty (Desingularization.AbsorbingWords.PointClassOver k κ v) := fun ⟨y⟩ => by
      obtain ⟨Q, hQ, -⟩ := y.2; exact hne ⟨Q, hQ⟩
    refine ⟨fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim, ⟨fun y => (hY ⟨y⟩).elim,
      fun _ y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim,
      fun _ y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim⟩, fun α _ _ _ => ?_⟩
    exact ⟨idAction 1, idAction 1, fun P _ _ _ => Desingularization.AbsorbingWords.SameGraded.refl P, fun P _ _ _ => Desingularization.AbsorbingWords.SameGraded.refl P,
      fun _ _ _ _ => ⟨rfl, rfl⟩, fun P hP => (hne ⟨P, hP⟩).elim,
      fun _ _ _ P hP => (hne ⟨P, hP⟩).elim⟩
  obtain ⟨St, U₀, hŨ, B', A, hPP, hcc, hG, hHV, hinv, hsemi⟩ :=
    h1 k K κ hinf v v' hv I N n E T S hc hHP i₀ j₀ R ρ ρi hρ hρi hMv M sh hBal hsh hne
  obtain ⟨h, hh, hH⟩ := St.exists_extendsEquivariantly_classMap hinf hc hsh
  refine ⟨St.reducedDenominator hc, h, hh, fun α hαω hαle hαu => ?_⟩
  obtain ⟨eω1, eω2⟩ := hsemi ω hχω hΦω
  have hfix1 : ∀ i, St.B.W₀ (α i) = St.B.P₀ (α i) := fun i => eq_of_mem_adjoin_singleton _ _ eω1 (hαω i)
  have hfix2 : ∀ i, B'.W₀ (α i) = B'.P₀ (α i) := fun i => by
    rw [hPP]; exact eq_of_mem_adjoin_singleton _ _ eω2 (hαω i)
  have hPα : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ f, ‖P f‖ = v f) → ∀ i, ‖P (α i)‖ ≤ 1 := fun hP i => by
    rw [hP, hv]; exact_mod_cast hαle i
  have hadm : ∀ {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ f, ‖Q f‖ = v f) → ∀ {t : Desingularization.AbsorbingWords.RealHahnSeries κ}, ‖t‖ ≤ 1 →
      IsAdmissible v (rename Fin.castSucc St.Ũ) Q (paramsSnoc Q α t) := fun {Q} hQ {t} ht => by
    refine isAdmissible_paramsSnoc hQ (fun mm => (hQ _).trans_le (St.valuation_coeff_denominator_le_one mm)) (hPα hQ) ht ?_
    have e := (St.aeval_reducedDenominator_eq_coeff_zero hc (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) hQ rfl (fun i => (Q (α i)).coeff 0) 0).trans
      (St.coeff_zero_evalAtPoint_liftedDenominator hQ _ 0)
    exact fun h0 => hαu Q hQ (e.trans h0)
  have hα1 : v' (eval α St.Ũ) = 1 := by
    have := (hadm St.hP₀ (t := 0) (by rw [norm_zero]; exact zero_le_one)).norm_U
    rw [evalAtPoint_paramsSnoc_rename, St.hP₀, hv] at this
    exact_mod_cast this
  have isoP : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, FormalFlows.IsPointOverValuation v' P → ∀ f, ‖P f‖ = v f := fun hP f => by
    rw [hv, ← hP f, coe_nnnorm]
  obtain ⟨ℓ, hℓ⟩ := Desingularization.SemistableReduction.EquivariantActions.ParameterSnoc.exists_henselianPointAction_eq_transportedPoint h2 hv hr hinf St.Ũ St.B hŨ A hG (fun f hf => (hHV f hf).1) α
    hαle hα1
  obtain ⟨ℓi, hℓi⟩ := Desingularization.SemistableReduction.EquivariantActions.ParameterSnoc.exists_henselianPointAction_eq_transportedPoint h2 hv hr hinf St.Ũ B' hŨ A hG
    (fun f hf => by rw [hPP, hcc]; exact (hHV f hf).2) α hαle hα1
  have hcw : ∀ {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ i, Q' (α i) = Q (α i)) → ∀ t,
      paramsSnoc Q' α t = paramsSnoc Q α t := by
    intro Q Q' e t
    have e' : (fun i => Q' (α i)) = fun i => Q (α i) := funext e
    unfold paramsSnoc
    rw [e']
  refine ⟨ℓ, ℓi, fun P s hP hs => ?_, fun P s hP hs => ?_, fun P s hP hs => ?_,
    fun P hP s hs => ?_, fun f hχ hΦ P hP s hs => ?_⟩
  · rw [hℓ P s (hadm (isoP hP) (hs 0))]; exact St.B.sameGraded_transportedPoint _
  · rw [hℓi P s (hadm (isoP hP) (hs 0))]; exact B'.sameGraded_transportedPoint _
  · have h₁ := hadm (isoP hP) (hs 0)
    constructor
    · rw [hℓ P s h₁]
      have h₂ := hadm (St.B.norm_transportedPoint h₁) (hs 0)
      rw [hℓi _ s h₂]
      have ec := hcw (fun i => transportedPoint_apply_of_terminalPoint_eq St.B (hfix1 i) h₁) (s 0)
      have h₂' : IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.transportedPoint h₁) (paramsSnoc P α (s 0)) :=
        (congrArg (fun c => IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.transportedPoint h₁) c) ec).mp h₂
      rw [transportedPoint_congr_parameters B' ec h₂ h₂']
      exact (hinv P _ h₁).1 h₂'
    · rw [hℓi P s h₁]
      have h₂ := hadm (B'.norm_transportedPoint h₁) (hs 0)
      rw [hℓ _ s h₂]
      have ec := hcw (fun i => transportedPoint_apply_of_terminalPoint_eq B' (hfix2 i) h₁) (s 0)
      have h₂' : IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.transportedPoint h₁) (paramsSnoc P α (s 0)) :=
        (congrArg (fun c => IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.transportedPoint h₁) c) ec).mp h₂
      rw [transportedPoint_congr_parameters St.B ec h₂ h₂']
      exact (hinv P _ h₁).2 h₂'
  · have h₁ := hadm hP hs
    have hQ : ℓ.act P ![s] ∈ Desingularization.AbsorbingWords.pointsOver k κ v := by
      rw [hℓ P ![s] h₁]; exact fun f => St.B.norm_transportedPoint _ f
    refine ⟨hQ, ?_⟩
    obtain ⟨θ, hθ0, hθ1, hcθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i : Fin (M * N + 1),
        ‖paramsSnoc P α s i - constantParameters (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖ ≤ θ :=
      ⟨Finset.univ.sup' Finset.univ_nonempty fun i : Fin (M * N + 1) =>
          ‖paramsSnoc P α s i - constantParameters (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖,
        (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin (M * N + 1) =>
          ‖paramsSnoc P α s i - constantParameters (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖) (Finset.mem_univ 0)),
        (Finset.sup'_lt_iff _).2 fun i _ => norm_paramsSnoc_sub_constantParameters_lt_one (hPα hP) hs i,
        fun i => Finset.le_sup' (fun i : Fin (M * N + 1) =>
          ‖paramsSnoc P α s i - constantParameters (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖) (Finset.mem_univ i)⟩
    rw [hH (Desingularization.AbsorbingWords.mkPointClassOver P hP) _ _ (hαu P hP), St.classMap_eq_mkPointClassOver_transportedPoint hc (hαu P hP) hP rfl h₁ hθ0 hθ1 hcθ]
    exact WordBaseData.mkPointClassOver_congr (hℓ P ![s] h₁).symm _ _
  · obtain ⟨e1, e2⟩ := hsemi f hχ hΦ
    have h₁ := hadm hP (hs 0)
    rw [hℓ P s h₁, hℓi P s h₁]
    exact ⟨transportedPoint_apply_of_terminalPoint_eq St.B e1 h₁, transportedPoint_apply_of_terminalPoint_eq B' (by rw [hPP]; exact e2) h₁⟩

end Desingularization.SemistableReduction.EquivariantActions

import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClassMapPermutation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ExtensionWithPointLetters
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ParametrizedPoints
universe u x
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {m : ℕ}

theorem norm_sub_C_coeff_zero_lt_one {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) : ‖s - Desingularization.AbsorbingWords.RealHahnSeries.C (s.coeff 0)‖ < 1 := by
  refine Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_one_iff.2 fun δ hδ => ?_
  rcases hδ.lt_or_eq with h | h
  · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h.ne, Desingularization.AbsorbingWords.RealHahnSeries.norm_le_one_iff.1 hs δ h, sub_zero]
  · subst h; rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero, sub_self]

theorem pointOf_apply_of_endPoint_eq_basePoint {U : MvPolynomial (Fin (m + 1)) K} (B : LetterSetup.GaussBase k κ v U) {f : K}
    (hf : B.W₀ f = B.P₀ f) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (m + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : LetterSetup.IsAdmissible v U Q c) :
    B.pointOf h f = Q f := by
  have hMemPreimageClosure : f ∈ B.preimageClosure := by
    change B.W₀ f ∈ B.closureSubring; rw [hf]; exact apply_mem_rangeClosure B.adm f
  rw [B.pointOf_eq_closureEval_of_mem h f hMemPreimageClosure]
  have e : (⟨B.W₀ f, hMemPreimageClosure⟩ : B.closureSubring) = ⟨B.P₀ f, apply_mem_rangeClosure B.adm f⟩ := Subtype.ext hf
  rw [e, closureEval_algHom_apply]

noncomputable def paramsAtPoint (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : Fin (m + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P (α i)) t

theorem paramsAtPoint_castSucc (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) (i : Fin m) :
    paramsAtPoint P α t (Fin.castSucc i) = P (α i) := Fin.snoc_castSucc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ _

theorem paramsAtPoint_last (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : paramsAtPoint P α t (Fin.last m) = t :=
  Fin.snoc_last (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _

theorem eqOn_adjoin_of_eq {L : Type*} [Field L] [Algebra k L] (φ ψ : K →ₐ[k] L) {ω : K} (h : φ ω = ψ ω)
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

theorem evalAt_paramsAtPoint_rename (Ũ : MvPolynomial (Fin m) K) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin m → K) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    evalAt P (paramsAtPoint P α t) (rename Fin.castSucc Ũ) = P (eval α Ũ) := by
  rw [evalAt_eq_eval₂, eval₂_rename]
  change _ = (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (RingHom.id _) _ _)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext i
  exact paramsAtPoint_castSucc P α t i

theorem isAdmissible_paramsAtPoint {Ũ : MvPolynomial (Fin m) K} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f, ‖P f‖ = v f)
    (hU : ∀ mm, ‖P (Ũ.coeff mm)‖ ≤ 1) {α : Fin m → K} (hα : ∀ i, ‖P (α i)‖ ≤ 1) {t : Desingularization.AbsorbingWords.RealHahnSeries κ}
    (ht : ‖t‖ ≤ 1)
    (h0 : ∑ mm ∈ Ũ.support, (P (Ũ.coeff mm)).coeff 0 * ∏ i, (P (α i)).coeff 0 ^ mm i ≠ 0) :
    LetterSetup.IsAdmissible v (rename Fin.castSucc Ũ) P (paramsAtPoint P α t) := by
  have hc : ∀ i, ‖paramsAtPoint P α t i‖ ≤ 1 := fun i => by
    induction i using Fin.lastCases with
    | last => rw [paramsAtPoint_last]; exact ht
    | cast j => rw [paramsAtPoint_castSucc]; exact hα j
  refine ⟨hP, hc, ?_⟩
  have e : (paramsAtPoint P α t ∘ Fin.castSucc) = fun i => P (α i) := funext fun i => paramsAtPoint_castSucc P α t i
  rw [evalAt_eq_eval₂, eval₂_rename, e]
  refine norm_eq_one_of_coeff_zero_ne_zero (Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le hα zero_le_one hU) ?_
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ hα hU]
  exact h0

theorem norm_paramsAtPoint_sub_constParams_lt_one {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {α : Fin m → K} (hα : ∀ i, ‖P (α i)‖ ≤ 1)
    {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) (i : Fin (m + 1)) :
    ‖paramsAtPoint P α s i - constParams (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖ < 1 := by
  induction i using Fin.lastCases with
  | last => rw [paramsAtPoint_last, constParams_last]; exact norm_sub_C_coeff_zero_lt_one hs
  | cast j => rw [paramsAtPoint_castSucc, constParams_castSucc]; exact norm_sub_C_coeff_zero_lt_one (hα j)

theorem pointOf_congr_params {U : MvPolynomial (Fin m) K} (B : LetterSetup.GaussBase k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    {c c' : Fin m → Desingularization.AbsorbingWords.RealHahnSeries κ} (e : c = c') (h : LetterSetup.IsAdmissible v U Q c) (h' : LetterSetup.IsAdmissible v U Q c') : B.pointOf h = B.pointOf h' := by
  subst e; rfl

noncomputable def idLetter (e : ℕ) (γ : Subfield K) (hγ : PushedBall.IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v' c ≤ 1) :
    PushedBall.ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) e where
  act P _ := P
  gr := γ
  gr_ok := hγ
  lnk _ _ _ _ := ⟨0, zero_lt_one, fun c _ => by rw [sub_self, norm_zero]⟩
  hf f _ := ⟨1, by simp, fun _ => 1, PushedBall.IsPresentedFunction.congr (PushedBall.IsPresentedFunction.const (C 1))
    (fun π _ => by simp), fun P s _ _ => by simp⟩

end

theorem isFFiniteField_of_taylorDatum {g : Type u} [Field g] {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) :
    Desingularization.LogResolution.PushedBall.IsFFiniteField g := by
  classical
  have hc : ringChar g = p := ringChar.eq g p
  let mono : (Fin e → Fin p) → g := fun I => ∏ b, t.s b ^ (I b : ℕ)
  refine ⟨Field.toIsField g, hc ▸ (Fact.out : p.Prime), Finset.univ.image mono, fun c => ?_⟩
  obtain ⟨a, ha⟩ := t.pb c
  refine ⟨fun i => ∑ I ∈ Finset.univ.filter (fun I => mono I = i), a I, ?_⟩
  rw [hc]
  have e1 : ∀ i, (∑ I ∈ Finset.univ.filter (fun I => mono I = i), a I) ^ p * i =
      ∑ I ∈ Finset.univ.filter (fun I => mono I = i), mono I * a I ^ p := fun i => by
    rw [sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.1 hI).2, mul_comm]
  simp_rw [e1]
  rw [Finset.sum_fiberwise_of_maps_to (fun I _ => Finset.mem_image_of_mem mono (Finset.mem_univ I))]
  exact ha

theorem isFFiniteSubfield_fieldRange_of_taylorDatum {g K : Type u} [Field g] [Field K] [Algebra g K] {p e : ℕ} [Fact p.Prime] [CharP g p]
    (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) : Desingularization.LogResolution.PushedBall.IsFFiniteSubfield (algebraMap g K).fieldRange :=
  Desingularization.LogResolution.PushedBall.IsPresentedFunction.RingEquivTransfer.of_ringEquiv
    (RingEquiv.ofBijective (algebraMap g K).rangeRestrictField
      ⟨(algebraMap g K).rangeRestrictField.injective, fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩)
    (isFFiniteField_of_taylorDatum t)

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}

theorem hasResidueMap_of_sameGraded {Q W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) (hs : Desingularization.AbsorbingWords.SameGraded Q W) : HasResidueMap ι₀ W := fun c =>
  ⟨by rw [hs.norm_eq]; exact (h c).1, by rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded hs (h c).1]; exact (h c).2⟩

theorem pointClass_congr {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (e : Q = Q') (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (gQ : HasResidueMap ι₀ Q) (gQ' : HasResidueMap ι₀ Q') : pointClass v Q hQ gQ = pointClass v Q' hQ' gQ' := by subst e; rfl

end

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [IsScalarTower k g K] [Algebra k κ] {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {m : ℕ}

theorem exists_parametrizedPointMap_act_eq_pointOf (h2 : ExistsLetterOfBase.{u}) [IsAlgClosed κ] [Algebra.EssFiniteType g K] {p : ℕ} [Fact p.Prime]
    [CharP k p] {e : ℕ} (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (ι₀ : g →ₐ[k] κ)
    (hcard : Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ))
    (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (Ũ : MvPolynomial (Fin m) K) (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc Ũ))
    {U₀ : MvPolynomial (Fin m) v'.integer} (hŨ : Ũ = map v'.integer.subtype U₀) (A : Finset K)
    (hG : IsIntegralGeneratingSet v' g A) (hA : ∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (hsA : ∀ b, algebraMap g K (tay.s b) ∈ A) (gP : HasResidueMap ι₀ B.P₀)
    (hl : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ)
    (α : Fin m → K) (hα : ∀ i, v' (α i) ≤ 1) (hα1 : v' (eval α Ũ) = 1) :
    ∃ ℓ : PushedBall.ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ℓ.gr = (algebraMap g K).fieldRange ∧ ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (h : LetterSetup.IsAdmissible v (rename Fin.castSucc Ũ) P (paramsAtPoint P α (s 0))), ℓ.act P s = B.pointOf h := by
  subst hŨ
  refine h2 k g K κ p e tay ι₀ hcard v v' hv hr m U₀ B A hG hA hsA gP hl (fun i => ⟨α i, hα i⟩) ?_
  rw [coe_eval_integer]
  exact hα1

end

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0}
  {I : Type x} {N n : ℕ} {E : I → Type u} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}

theorem hasPointLetters_of_existsLetterOfBase (h2 : ExistsLetterOfBase.{u}) [IsAlgClosed κ] [Algebra.EssFiniteType g K] {p : ℕ} [Fact p.Prime]
    [CharP k p] {e : ℕ} (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e)
    (hcard : Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ))
    (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1) (hc : IsAttachedSystem T S)
    (St : ClassMapData S R sh) (U₀ : MvPolynomial (Fin (M * N)) v'.integer)
    (hŨ : St.Ũ = map v'.integer.subtype U₀) (B' : GaussBase k κ v (rename Fin.castSucc St.Ũ)) (A : Finset K)
    (hPP : B'.P₀ = St.B.P₀) (hcc : B'.c₀ = St.B.c₀) (hG : IsIntegralGeneratingSet v' g A)
    (hHV : ∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
      IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f))
    (hinv : ∀ Q c (h : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) Q c),
      (∀ h' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.pointOf h) c, B'.pointOf h' = Q) ∧
      ∀ h' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.pointOf h) c, St.B.pointOf h' = Q)
    (hsemi : ∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
        (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
      St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f)
    (hsA : ∀ b, algebraMap g K (tay.s b) ∈ A)
    (hl1 : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖St.B.W₀ (algebraMap g K c) - St.B.P₀ (algebraMap g K c)‖ ≤ θ)
    (hl2 : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B'.W₀ (algebraMap g K c) - St.B.P₀ (algebraMap g K c)‖ ≤ θ)
    (h : ∀ y₀ : PointClassOver K v ι₀, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀)
    (hH : ∀ y α s, aeval α (St.reducedDenominator hc y) ≠ 0 → ((h y α s).1 ⟨y, rfl⟩).1 = St.classMap hc α s y)
    (ω : K) (hχω : ∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
        (T i).IsTransformedEmbedding true a' Q Q' → Q' ω = Q ω * χ a') (hΦω : (T i₀).Φ ((T i₀).ι ω) = (T i₀).ι ω) :
    HasPointLetters v' T i₀ S M (St.reducedDenominator hc) h ω := by
  intro α hαω hαle hαu
  classical
  obtain ⟨eω1, eω2⟩ := hsemi ω hχω hΦω
  have hfix1 : ∀ i, St.B.W₀ (α i) = St.B.P₀ (α i) := fun i => eqOn_adjoin_of_eq _ _ eω1 (hαω i)
  have hfix2 : ∀ i, B'.W₀ (α i) = B'.P₀ (α i) := fun i => by
    rw [hPP]; exact eqOn_adjoin_of_eq _ _ eω2 (hαω i)
  have hPα : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ f, ‖P f‖ = v f) → ∀ i, ‖P (α i)‖ ≤ 1 := fun hP i => by
    rw [hP, hv]; exact_mod_cast hαle i
  have hα1 : v' (eval α St.Ũ) = 1 := by
    have hadm0 : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) St.B.P₀ (paramsAtPoint St.B.P₀ α 0) := by
      refine isAdmissible_paramsAtPoint St.hP₀ (fun mm => (St.hP₀ _).trans_le (St.valuation_coeff_denominatorInParams_le_one mm)) (hPα St.hP₀)
        (by rw [norm_zero]; exact zero_le_one) ?_
      have e := (St.aeval_reducedDenominator_eq_coeff_evalAt hc (pointClass v St.B.P₀ St.hP₀ St.gP₀) St.hP₀ St.gP₀ rfl
        (fun i => (St.B.P₀ (α i)).coeff 0) 0).trans (St.coeff_zero_evalAt_denominator St.hP₀ _ 0)
      exact fun h0 => hαu St.B.P₀ St.hP₀ St.gP₀ (e.trans h0)
    have := hadm0.norm_U
    rw [evalAt_paramsAtPoint_rename, St.hP₀, hv] at this
    exact_mod_cast this
  have hadm : ∀ {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ f, ‖Q f‖ = v f) → ∀ {t : Desingularization.AbsorbingWords.RealHahnSeries κ}, ‖t‖ ≤ 1 →
      LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) Q (paramsAtPoint Q α t) := fun {Q} hQ {t} ht => by
    refine ⟨hQ, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [paramsAtPoint_last]; exact ht
      | cast j => rw [paramsAtPoint_castSucc]; exact hPα hQ j
    · rw [evalAt_paramsAtPoint_rename, hQ, hv, hα1]; simp
  have isoP : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, PushedBall.IsIsometricPoint v' P → ∀ f, ‖P f‖ = v f := fun hP f => by
    rw [hv, ← hP f, coe_nnnorm]
  obtain ⟨ℓ, hℓgr, hℓ⟩ := exists_parametrizedPointMap_act_eq_pointOf h2 tay ι₀ hcard hv hr St.Ũ St.B hŨ A hG (fun f hf => (hHV f hf).1) hsA
    St.gP₀ hl1 α hαle hα1
  obtain ⟨ℓi, hℓigr, hℓi⟩ := exists_parametrizedPointMap_act_eq_pointOf h2 tay ι₀ hcard hv hr St.Ũ B' hŨ A hG
    (fun f hf => by rw [hPP, hcc]; exact (hHV f hf).2) hsA (by rw [hPP]; exact St.gP₀)
    (by rw [hPP]; exact hl2) α hαle hα1
  have hcw : ∀ {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ i, Q' (α i) = Q (α i)) → ∀ t,
      paramsAtPoint Q' α t = paramsAtPoint Q α t := by
    intro Q Q' e t
    have e' : (fun i => Q' (α i)) = fun i => Q (α i) := funext e
    unfold paramsAtPoint
    rw [e']
  refine ⟨ℓ, ℓi, fun P s hP hs => ?_, fun P s hP hs => ?_, fun P s hP hs => ?_, ⟨hℓgr, hℓigr⟩,
    fun P hP gP s hs => ?_, fun f hχ hΦ P hP s hs => ?_⟩
  · rw [hℓ P s (hadm (isoP hP) (hs 0))]; exact St.B.sameGraded_pointOf _
  · rw [hℓi P s (hadm (isoP hP) (hs 0))]; exact B'.sameGraded_pointOf _
  · have h₁ := hadm (isoP hP) (hs 0)
    constructor
    · rw [hℓ P s h₁]
      have h₂ := hadm (St.B.norm_pointOf h₁) (hs 0)
      rw [hℓi _ s h₂]
      have ec := hcw (fun i => pointOf_apply_of_endPoint_eq_basePoint St.B (hfix1 i) h₁) (s 0)
      have h₂' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.pointOf h₁) (paramsAtPoint P α (s 0)) :=
        (congrArg (fun c => LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.pointOf h₁) c) ec).mp h₂
      rw [pointOf_congr_params B' ec h₂ h₂']
      exact (hinv P _ h₁).1 h₂'
    · rw [hℓi P s h₁]
      have h₂ := hadm (B'.norm_pointOf h₁) (hs 0)
      rw [hℓ _ s h₂]
      have ec := hcw (fun i => pointOf_apply_of_endPoint_eq_basePoint B' (hfix2 i) h₁) (s 0)
      have h₂' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.pointOf h₁) (paramsAtPoint P α (s 0)) :=
        (congrArg (fun c => LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.pointOf h₁) c) ec).mp h₂
      rw [pointOf_congr_params St.B ec h₂ h₂']
      exact (hinv P _ h₁).2 h₂'
  · have h₁ := hadm hP hs
    have hQ : ℓ.act P ![s] ∈ Desingularization.AbsorbingWords.pointsOver k κ v := by
      rw [hℓ P ![s] h₁]; exact fun f => St.B.norm_pointOf _ f
    have gQ : HasResidueMap ι₀ (ℓ.act P ![s]) := by
      rw [hℓ P ![s] h₁]; exact hasResidueMap_of_sameGraded gP (St.B.sameGraded_pointOf h₁)
    refine ⟨hQ, gQ, ?_⟩
    obtain ⟨θ, hθ0, hθ1, hcθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i : Fin (M * N + 1),
        ‖paramsAtPoint P α s i - constParams (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖ ≤ θ :=
      ⟨Finset.univ.sup' Finset.univ_nonempty fun i : Fin (M * N + 1) =>
          ‖paramsAtPoint P α s i - constParams (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖,
        (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin (M * N + 1) =>
          ‖paramsAtPoint P α s i - constParams (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖) (Finset.mem_univ 0)),
        (Finset.sup'_lt_iff _).2 fun i _ => norm_paramsAtPoint_sub_constParams_lt_one (hPα hP) hs i,
        fun i => Finset.le_sup' (fun i : Fin (M * N + 1) =>
          ‖paramsAtPoint P α s i - constParams (fun i => (P (α i)).coeff 0) (s.coeff 0) i‖) (Finset.mem_univ i)⟩
    rw [hH (pointClass v P hP gP) _ _ (hαu P hP gP), St.classMap_eq_pointClass_of_isAdmissible hc (hαu P hP gP) hP gP rfl h₁ hθ0 hθ1 hcθ]
    exact pointClass_congr (hℓ P ![s] h₁).symm _ _ _ _
  · obtain ⟨e1, e2⟩ := hsemi f hχ hΦ
    have h₁ := hadm hP (hs 0)
    rw [hℓ P s h₁, hℓi P s h₁]
    exact ⟨pointOf_apply_of_endPoint_eq_basePoint St.B e1 h₁, pointOf_apply_of_endPoint_eq_basePoint B' (by rw [hPP]; exact e2) h₁⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ParametrizedPoints

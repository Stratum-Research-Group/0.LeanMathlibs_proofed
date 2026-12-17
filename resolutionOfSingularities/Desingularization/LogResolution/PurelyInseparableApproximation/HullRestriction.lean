import Desingularization.LogResolution.PurelyInseparableApproximation.ResidueMvPolynomialFinite
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def constIntegralHom : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E →+* integralRestrictedSeries σ E :=
  (MvPowerSeries.C.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype).codRestrict (integralRestrictedSeries σ E) fun c => C_mem_integralRestrictedSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 c.2)

theorem aeval_mem_integralRestrictedSeries_and_reduction_eq {k' : ℕ} (y : Fin k' → MvPowerSeries σ E) (hy : ∀ l, y l ∈ integralRestrictedSeries σ E)
    (G : MvPolynomial (Fin k') (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) :
    MvPolynomial.aeval y (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G) ∈ integralRestrictedSeries σ E ∧
      reduction (MvPolynomial.aeval y (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G)) =
        MvPolynomial.aeval (fun l => reduction (y l)) (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) G) := by
  set yI : Fin k' → integralRestrictedSeries σ E := fun l => ⟨y l, hy l⟩
  set e := MvPolynomial.eval₂ (constIntegralHom (σ := σ)) yI G
  have he : (e : MvPowerSeries σ E) = MvPolynomial.aeval y (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    show (integralRestrictedSeries σ E).subtype e = _
    rw [MvPolynomial.hom_eval₂]; rfl
  refine ⟨he ▸ e.2, ?_⟩
  rw [← he, ← reductionHom_apply, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.algebraMap_eq]
  show reduction (C (c : E)) = _
  rw [reduction_C (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 c.2), residueOrZero_coe]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : SettingWithHull p η n n' j m)

def ResIsMultiplicativeIsometric : Prop :=
  (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
  (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x)

variable {T}

lemma restrictTaylor_mk_map (h : K) : T.restrictTaylor ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h

variable (hR : ResIsMultiplicativeIsometric T)
include hR

noncomputable def resAddHom : T.KK →+ MvPowerSeries (Fin m) P :=
  AddMonoidHom.mk' T.restrictTaylor fun x y => (hR.1 x y).1

lemma restrictTaylor_sum_mul {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ T.K') (v : Fin r → T.KK) :
    T.restrictTaylor (∑ s, ⟨c s, T.le₂ (hc s)⟩ * v s) = ∑ s, c s • T.restrictTaylor (v s) := by
  have := map_sum (resAddHom hR) (fun s => (⟨c s, T.le₂ (hc s)⟩ : T.KK) * v s) Finset.univ
  simp only [resAddHom, AddMonoidHom.mk'_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(hR.1 _ _).2, hR.2.2.1 ⟨c s, T.le₂ (hc s)⟩ (hc s), smul_eq_C_mul]

lemma supNorm_sum_smul_restrictTaylor {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ T.K') (v : Fin r → T.KK) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • T.restrictTaylor (v s)) = ‖∑ s, c s * (v s : P)‖ := by
  rw [← restrictTaylor_sum_mul hR c hc v, (hR.2.1 _).2.2]
  have e : ((∑ s, (⟨c s, T.le₂ (hc s)⟩ : T.KK) * v s : T.KK) : P) = ∑ s, c s * (v s : P) := by simp
  rw [← e]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}
  {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

noncomputable def frameElement (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ∑ l, ⟨A a l, T.le₂ (hA a l)⟩ * ⟨η (h l), T.L_le (h l)⟩

lemma restrictTaylor_frameElement (hR : ResIsMultiplicativeIsometric T) (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) :
    T.restrictTaylor (frameElement h A hA a) = T.hullRestriction h A a := by
  rw [frameElement, restrictTaylor_sum_mul hR (A a) (hA a) (fun l => ⟨η (h l), T.L_le (h l)⟩), SettingWithHull.hullRestriction]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [restrictTaylor_mk_map]

lemma coe_frameElement (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) :
    (frameElement h A hA a : P) = ∑ l, A a l * η (h l) := by
  simp [frameElement]

lemma isRestricted_hullRestriction (a : Fin M) : Desingularization.NonarchimedeanAnalysis.IsRestricted (T.hullRestriction h A a) :=
  isRestricted_sum _ _ fun l _ => isRestricted_smul _ (T.H.restr _)

theorem hullRestriction_mem_integralRestrictedSeries (hR : ResIsMultiplicativeIsometric T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : T.hullRestriction h A a ∈ integralRestrictedSeries (Fin m) P := by
  refine mem_integralRestrictedSeries_of_supNorm_le_one (isRestricted_hullRestriction h A a) ?_
  rw [← restrictTaylor_frameElement h A hR hOrthonormalFlag.mem a, (hR.2.1 _).2.2]
  show ‖(frameElement h A hOrthonormalFlag.mem a : P)‖ ≤ 1
  rw [coe_frameElement]
  exact hOrthonormalFlag.le a

lemma smul_mem_span_coeffField {S : Set (MvPowerSeries (Fin m) P)} {c : P} (hc : c ∈ T.K')
    {v : MvPowerSeries (Fin m) P} (hv : v ∈ Submodule.span T.K' S) : c • v ∈ Submodule.span T.K' S :=
  Submodule.smul_mem _ (⟨c, hc⟩ : T.K') hv

theorem expansion_mem_span_hullRestriction (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) :
    T.H.ex ⟨h a, trivial⟩ ∈ Submodule.span T.K' (Set.range (T.hullRestriction h A)) := by
  classical
  set S := Submodule.span T.K' (Set.range (T.hullRestriction h A))
  have key : ∀ N, ∀ a : Fin M, (a : ℕ) = N → T.H.ex ⟨h a, trivial⟩ ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a ha
      have hrest : T.hullRestriction h A a - A a a • T.H.ex ⟨h a, trivial⟩ ∈ S := by
        rw [SettingWithHull.hullRestriction, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
        refine Submodule.sum_mem _ fun l hl => ?_
        rcases lt_trichotomy l a with hla | hla | hla
        · exact smul_mem_span_coeffField (hOrthonormalFlag.mem a l) (ih l (ha ▸ hla) l rfl)
        · exact absurd hla (Finset.ne_of_mem_erase hl)
        · rw [hOrthonormalFlag.tri a l hla, zero_smul]; exact Submodule.zero_mem _
      have h1 : A a a • T.H.ex ⟨h a, trivial⟩ ∈ S := by
        have := Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self a)) hrest
        rwa [sub_sub_cancel] at this
      have h2 := smul_mem_span_coeffField (T.K'.inv_mem (hOrthonormalFlag.mem a a)) h1
      rwa [smul_smul, inv_mul_cancel₀ (hOrthonormalFlag.diag a).2, one_smul] at h2
  exact key _ a rfl

theorem exists_integral_coeffs_eq_sum_hullRestriction (hR : ResIsMultiplicativeIsometric T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) {y : MvPowerSeries (Fin m) P}
    (hy : y ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩)) (hyI : CoeffNormLeOne y) :
    ∃ e : Fin M → P, (∀ b, e b ∈ T.K' ∧ ‖e b‖ ≤ 1) ∧ y = ∑ b, e b • T.hullRestriction h A b := by
  have hle : Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ≤
      Submodule.span T.K' (Set.range (T.hullRestriction h A)) := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact expansion_mem_span_hullRestriction h A hOrthonormalFlag a
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 (hle hy)
  have he' : y = ∑ b, (e b : P) • T.hullRestriction h A b := by rw [← he]; rfl
  refine ⟨fun b => e b, fun b => ⟨(e b).2, ?_⟩, he'⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.supNorm y ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hyI
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm y = ‖∑ b, (e b : P) * ∑ l, A b l * η (h l)‖ := by
    rw [he']
    have := supNorm_sum_smul_restrictTaylor hR (fun b => (e b : P)) (fun b => (e b).2) (frameElement h A hOrthonormalFlag.mem)
    simp only [restrictTaylor_frameElement h A hR hOrthonormalFlag.mem, coe_frameElement] at this
    exact this
  exact (hOrthonormalFlag.orth (fun b => (e b : P)) (fun b => (e b).2) b).trans (h2 ▸ h1)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_unitBall_matrix_of_isFrameDistLE (g : Q ≃+* Q) (hg : ∀ a, ‖g a‖ = ‖a‖) {M : ℕ} (B : Matrix (Fin M) (Fin M) Q)
    (hB : B.det ≠ 0) (hW : WoundFrames.IsFrameDistLE B (B.map g.symm) 1) :
    (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g (B a l) = ∑ b, U a b * B b l) ∧
    (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g.symm (B a l) = ∑ b, U a b * B b l) := by
  set N := B.map g.symm
  have hN : N.det ≠ 0 := by
    rw [show N = (g.symm : Q →+* Q).mapMatrix B from rfl, ← RingHom.map_det]
    simpa using hB
  refine ⟨⟨(B * N⁻¹).map g, fun a b => ?_, fun a l => ?_⟩, ⟨N * B⁻¹, fun a b => (hW a b).2, fun a l => ?_⟩⟩
  · rw [Matrix.map_apply, hg]; exact (hW a b).1
  · have h1 : B * N⁻¹ * N = B := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hN)
    have h2 : (B * N⁻¹ * N).map (g : Q →+* Q) = B.map (g : Q →+* Q) := by rw [h1]
    rw [Matrix.map_mul] at h2
    have h3 : N.map (g : Q →+* Q) = B := by
      ext a l; show g (g.symm (B a l)) = B a l; exact g.apply_symm_apply _
    rw [h3] at h2
    have := congrFun (congrFun h2 a) l
    rw [Matrix.mul_apply] at this
    simpa using this.symm
  · have h1 : N * B⁻¹ * B = N := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hB)
    have := congrFun (congrFun h1 a) l
    rw [Matrix.mul_apply] at this
    rw [this]; rfl

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

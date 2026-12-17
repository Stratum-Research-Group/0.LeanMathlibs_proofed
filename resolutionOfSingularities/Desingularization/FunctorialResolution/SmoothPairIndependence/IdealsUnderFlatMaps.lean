import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrameGroupoidConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeTransport
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeGroupoid
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TruncatedReesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusBases
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLift
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.ChartEmbedding
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.FittingBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidFoundations
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals.ChartFittingIdeals
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ResidueRelativeDimension.ResidueRelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.GradingTwist.GradingTwist
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DifferentialRank.DifferentialRank
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets.AdaptedJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbeddingData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension.PieceRelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.DimensionDecomposition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution

noncomputable section

theorem blowupCenterIdealShift_zero (k : Type u) [Field k] {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    [Algebra k B] (QB : BigradedData B KB) {n n' : ℕ} {m₁ m₂ : KB} (h₁ : m₁ ∈ QB.piece (n + 1, 0))
    (h₂ : m₂ ∈ QB.piece (0, n' + 1)) : blowupCenterIdealShift k QB 0 h₁ h₂ = normalizedChartIdeal k QB h₁ h₂ := rfl

section

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma tmul_eq_zero_of_mem_map_aux {R S P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] (I : Ideal R) (p : P) (hp : ∀ a ∈ I, a • p = 0) {y : S}
    (hy : y ∈ Ideal.map (algebraMap R S) I) : (y ⊗ₜ[R] p : S ⊗[R] P) = 0 := by
  have hy' : y ∈ Submodule.span S (algebraMap R S '' (I : Set R)) := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, hp a ha, TensorProduct.tmul_zero]
  | zero => exact TensorProduct.zero_tmul _ _
  | add x z _ _ hx hz => rw [TensorProduct.add_tmul, hx, hz, add_zero]
  | smul s x _ hx => rw [← TensorProduct.smul_tmul', hx, smul_zero]

private lemma mem_map_of_tmul_one_eq_zero_aux {R S P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [AddCommGroup P] [Module R P] (f : R →ₗ[R] P) (x : S)
    (hx : (x ⊗ₜ[R] f 1 : S ⊗[R] P) = 0) :
    x ∈ Ideal.map (algebraMap R S) (LinearMap.ker f) := by
  have h1 : (x ⊗ₜ[R] (1 : R) : S ⊗[R] R) ∈ LinearMap.ker (AlgebraTensorModule.lTensor R S f) := by
    rw [LinearMap.mem_ker, AlgebraTensorModule.lTensor_tmul]
    exact hx
  rw [Module.Flat.ker_lTensor_eq] at h1
  obtain ⟨w, hw⟩ := h1
  have key : ∀ w : S ⊗[R] (LinearMap.ker f),
      TensorProduct.rid R S (AlgebraTensorModule.lTensor R S (LinearMap.ker f).subtype w) ∈
        Ideal.map (algebraMap R S) (LinearMap.ker f) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply, TensorProduct.rid_tmul,
        Algebra.smul_def]
      exact Ideal.mul_mem_right s _ (Ideal.mem_map_of_mem _ a.2)
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ h₁ h₂
  have := key w
  rwa [hw, TensorProduct.rid_tmul, one_smul] at this

theorem map_inf_of_flat_algebraMap (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (I J : Ideal R) :
    Ideal.map (algebraMap R S) (I ⊓ J) = Ideal.map (algebraMap R S) I ⊓ Ideal.map (algebraMap R S) J := by
  refine le_antisymm (Ideal.map_inf_le _) fun x hx => ?_
  have hker : LinearMap.ker (I.mkQ.prod J.mkQ) = I ⊓ J := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [← hker]
  refine mem_map_of_tmul_one_eq_zero_aux _ x ?_
  have h1 : (I.mkQ.prod J.mkQ) (1 : R) = (I.mkQ 1, 0) + (0, J.mkQ 1) := by
    simp
  rw [h1, TensorProduct.tmul_add, tmul_eq_zero_of_mem_map_aux I _ ?_ hx.1,
    tmul_eq_zero_of_mem_map_aux J _ ?_ hx.2, add_zero]
  · intro a ha
    rw [Prod.smul_mk, smul_zero, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero J).mpr ha]
    rfl
  · intro a ha
    rw [Prod.smul_mk, smul_zero, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero I).mpr ha]
    rfl

theorem map_inf_of_flat (ψ : R →+* S) (hψ : ψ.Flat) (I J : Ideal R) :
    Ideal.map ψ (I ⊓ J) = Ideal.map ψ I ⊓ Ideal.map ψ J := by
  letI := ψ.toAlgebra
  haveI : Module.Flat R S := hψ
  exact map_inf_of_flat_algebraMap R S I J

private lemma map_annihilator_span_singleton_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (a : R) :
    Ideal.map (algebraMap R S) (Submodule.annihilator (Submodule.span R {a})) =
      Submodule.annihilator (Submodule.span S {algebraMap R S a}) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hr
    rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, smul_eq_mul, ← map_mul, hr,
      map_zero]
  · intro x hx
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hx
    have hker : LinearMap.ker (LinearMap.mulLeft R a) = Submodule.annihilator (Submodule.span R {a}) := by
      ext r
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, Submodule.mem_annihilator_span_singleton,
        smul_eq_mul, mul_comm]
    rw [← hker]
    refine mem_map_of_tmul_one_eq_zero_aux _ x ?_
    rw [LinearMap.mulLeft_apply, mul_one, ← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_comm, hx, TensorProduct.zero_tmul]

private lemma map_annihilator_of_fg_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) (hI : I.FG) :
    Ideal.map (algebraMap R S) (Submodule.annihilator I) =
      Submodule.annihilator (Ideal.map (algebraMap R S) I) := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Ideal.span_empty, Submodule.annihilator_bot, Ideal.map_top,
      Ideal.map_bot, Submodule.annihilator_bot]
  | insert a s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert, Submodule.annihilator_sup,
      map_inf_of_flat_algebraMap, ih, Ideal.map_sup, Submodule.annihilator_sup,
      Ideal.map_span (algebraMap R S) {a}, Set.image_singleton]
    congr 1
    exact map_annihilator_span_singleton_aux a

theorem map_annihilator_of_flat (ψ : R →+* S) (hψ : ψ.Flat) (I : Ideal R) (hI : I.FG) :
    Ideal.map ψ (Submodule.annihilator I) = Submodule.annihilator (Ideal.map ψ I) := by
  letI := ψ.toAlgebra
  haveI : Module.Flat R S := hψ
  exact map_annihilator_of_fg_aux I hI

theorem span_singleton_mul_cancel {t : S} (ht : t ∈ nonZeroDivisors S) {I J : Ideal S}
    (h : Ideal.span {t} * I = Ideal.span {t} * J) : I = J := by
  have key : ∀ {I J : Ideal S}, Ideal.span {t} * I = Ideal.span {t} * J → I ≤ J := by
    intro I J h x hx
    have hmem : t * x ∈ Ideal.span {t} * J := h ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hx
    obtain ⟨z, hz, hzx⟩ := Ideal.mem_span_singleton_mul.mp hmem
    rwa [(mul_cancel_left_mem_nonZeroDivisors ht).mp hzx] at hz
  exact le_antisymm (key h) (key h.symm)

theorem map_fittingShape_of_flat (ψ : R →+* S) (hψ : ψ.Flat) (l : ℕ) (F : ℕ → Ideal R) (G : ℕ → Ideal S)
    (hFG : ∀ D, (F D).FG) (hF : ∀ D, Ideal.map ψ (F D) = G (D + l)) (t : R) :
    Ideal.map ψ (Ideal.span {t} * (F 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (F D) ⊓ F (D + 1)))) =
      Ideal.span {ψ t} * (G l ⊔ ⨆ D : ℕ, (Submodule.annihilator (G (D + l)) ⊓ G (D + 1 + l))) := by
  have hA : ∀ D, Ideal.map ψ (Submodule.annihilator (F D)) = Submodule.annihilator (G (D + l)) := by
    intro D
    rw [map_annihilator_of_flat ψ hψ _ (hFG D), hF]
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_sup, Ideal.map_iSup,
    map_inf_of_flat ψ hψ, hA, hF, zero_add]

theorem map_fittingShape_of_flat_of_nonZeroDivisor (ψ : R →+* S) (hψ : ψ.Flat) (l : ℕ) (F : ℕ → Ideal R) (G : ℕ → Ideal S)
    (hFG : ∀ D, (F D).FG) (t : R) (ht : ψ t ∈ nonZeroDivisors S)
    (hF : ∀ D, Ideal.map ψ (Ideal.span {t} * F D) = Ideal.span {ψ t} * G (D + l)) :
    Ideal.map ψ (Ideal.span {t} * (F 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (F D) ⊓ F (D + 1)))) =
      Ideal.span {ψ t} * (G l ⊔ ⨆ D : ℕ, (Submodule.annihilator (G (D + l)) ⊓ G (D + 1 + l))) := by
  refine map_fittingShape_of_flat ψ hψ l F G hFG (fun D => ?_) t
  apply span_singleton_mul_cancel ht
  rw [← hF D, Ideal.map_mul, Ideal.map_span, Set.image_singleton]

end

section

private noncomputable abbrev reesAlgebraSMulChart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    SMul Q.bigradedAlgebra (Q.Chart h₁ h₂) := Algebra.toSMul

attribute [local instance] reesAlgebraSMulChart

theorem map_blowupCenterIdeal_of_flat (k : Type u) [Field k] {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra k A] [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k B] (Q : BigradedData A K) (QB : BigradedData B KB) (l : ℕ)
    {n n' p p' : ℕ} {m₁ m₂ : K} {m₁' m₂' : KB} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (h₁B : m₁' ∈ QB.piece (p + 1, 0)) (h₂B : m₂' ∈ QB.piece (0, p' + 1)) (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B)
    (hψ : ψ.Flat) (hFG : ∀ D, (chartFittingIdeal k Q h₁ h₂ D).FG) (hT : ψ (Q.chartParameter h₁ h₂) = QB.chartParameter h₁B h₂B)
    (hTB : QB.chartParameter h₁B h₂B ∈ nonZeroDivisors (QB.Chart h₁B h₂B))
    (hF : ∀ D, Ideal.map ψ (Ideal.span {Q.chartParameter h₁ h₂} * chartFittingIdeal k Q h₁ h₂ D) =
      Ideal.span {QB.chartParameter h₁B h₂B} * chartFittingIdeal k QB h₁B h₂B (D + l)) :
    Ideal.map ψ (normalizedChartIdeal k Q h₁ h₂) = blowupCenterIdealShift k QB l h₁B h₂B := by
  have e1 : normalizedChartIdeal k Q h₁ h₂ = Ideal.span {Q.chartParameter h₁ h₂} *
      (chartFittingIdeal k Q h₁ h₂ 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (chartFittingIdeal k Q h₁ h₂ D) ⊓
        chartFittingIdeal k Q h₁ h₂ (D + 1))) := rfl
  rw [e1]
  unfold blowupCenterIdealShift
  rw [← hT]
  refine map_fittingShape_of_flat_of_nonZeroDivisor ψ hψ l _ _ hFG _ (by rw [hT]; exact hTB) (fun D => ?_)
  rw [hT]
  exact hF D

theorem fg_chartFittingIdeal (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (D : ℕ) : (chartFittingIdeal k Q h₁ h₂ D).FG := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  haveI : IsNoetherianRing Q.bigradedAlgebra := Algebra.FiniteType.isNoetherianRing A _
  haveI : IsNoetherianRing (Q.Chart h₁ h₂) := by
    unfold BigradedData.Chart
    exact IsLocalization.isNoetherianRing (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) _ inferInstance
  exact IsNoetherian.noetherian _

theorem flat_chartMap (k : Type u) [Field k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K]
    [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B]
    (φK : K →+* KB) (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (𝔠 IS : Ideal A) (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)))
    (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (h₁B : φK m₁ ∈ QB.piece (n + 1, 0)) (h₂B : φK m₂ ∈ QB.piece (0, n' + 1))
    (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B)
    (hψel : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
      ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB))
    (hψA : ∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a)) :
    ψ.Flat ∧ ψ (Q.chartParameter h₁ h₂) = QB.chartParameter h₁B h₂B := by
  have hg : ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) =
      algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) := by
    rw [map_mul, map_mul, map_mul, hψel _ _ h₁ h₁B, hψel _ _ h₂ h₂B]
  have hinv : ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
      IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) := by
    refine left_inv_eq_right_inv ?_ (IsLocalization.Away.mul_invSelf _)
    rw [mul_comm (ψ _), ← hg, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨?_, ?_⟩
  · obtain ⟨Φ, hΦ⟩ := rees_baseChange_smooth k A K B KB φK hφK 𝔠 IS Q QB hQ hQB
    let e : Q.bigradedAlgebra ⊗[A] B ≃+* QB.bigradedAlgebra :=
      (Algebra.TensorProduct.comm A Q.bigradedAlgebra B).toRingEquiv.trans Φ.toRingEquiv
    let f : Q.bigradedAlgebra →+* QB.bigradedAlgebra := e.toRingHom.comp (algebraMap _ _)
    have hf : ∀ z, f z = Φ ((1 : B) ⊗ₜ[A] z) := by
      intro z
      simp [f, e, Algebra.TensorProduct.algebraMap_apply]
    have hpiece : ∀ {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun hx =>
      FittingBaseChange.map_mem_reesGradedPiece_baseChange φK hφK hQ hQB hx
    have hfgen : ∀ {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
        f (Q.generator hx) = QB.generator hxB := by
      intro ν x hx hxB
      apply Subtype.ext
      rw [hf, hΦ, map_one, one_mul]
      rfl
    have hfA : ∀ r : A, f (algebraMap A _ r) = algebraMap B QB.bigradedAlgebra (algebraMap A B r) := by
      intro r
      rw [hf, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
        ← Φ.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have hagree : ψ.comp (algebraMap _ (Q.Chart h₁ h₂)) = (algebraMap _ (QB.Chart h₁B h₂B)).comp f := by
      refine RingHom.ext fun z => ?_
      obtain ⟨z, hz⟩ := z
      show ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) ⟨z, hz⟩) =
        algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (f ⟨z, hz⟩)
      have hz' : z ∈ Algebra.adjoin A {g | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ g = bigradedMonomial ν x} := hz
      revert hz
      induction hz' using Algebra.adjoin_induction with
      | mem y hy =>
        intro hz
        obtain ⟨ν, x, hx, rfl⟩ := hy
        exact (hψel ν x hx (hpiece hx)).trans (congrArg _ (hfgen hx (hpiece hx)).symm)
      | algebraMap r =>
        intro hz
        have e1 : (⟨algebraMap A _ r, hz⟩ : ↥Q.bigradedAlgebra) = algebraMap A Q.bigradedAlgebra r := rfl
        rw [e1, ← IsScalarTower.algebraMap_apply, hψA, hfA,
          IsScalarTower.algebraMap_apply B QB.bigradedAlgebra (QB.Chart h₁B h₂B)]
      | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
        intro hz
        have e1 : (⟨y₁ + y₂, hz⟩ : ↥Q.bigradedAlgebra) = ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
        rw [e1, RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, ih₁ hy₁, ih₂ hy₂]
      | mul y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
        intro hz
        have e1 : (⟨y₁ * y₂, hz⟩ : ↥Q.bigradedAlgebra) = ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ := rfl
        rw [e1, map_mul, map_mul, map_mul, map_mul, ih₁ hy₁, ih₂ hy₂]
    haveI : IsLocalization.Away (Q.generator h₁ * Q.generator h₂) (Q.Chart h₁ h₂) := by
      unfold BigradedData.Chart
      infer_instance
    have hfg : f (Q.generator h₁ * Q.generator h₂) = QB.generator h₁B * QB.generator h₂B := by
      rw [map_mul, hfgen h₁ h₁B, hfgen h₂ h₂B]
    haveI : IsLocalization.Away (f (Q.generator h₁ * Q.generator h₂)) (QB.Chart h₁B h₂B) := by
      rw [hfg]
      unfold BigradedData.Chart
      infer_instance
    have hψeq : ψ = IsLocalization.Away.map (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) f
        (Q.generator h₁ * Q.generator h₂) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
      rw [hagree]
      unfold IsLocalization.Away.map
      rw [IsLocalization.map_comp]
    rw [hψeq]
    have hff : f.Flat :=
      RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) (RingHom.Flat.of_bijective e.bijective)
    exact RingHom.Flat.propertyIsLocal.localizationAwayPreserves f _ _ _ hff
  · show ψ (algebraMap _ _ (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
        IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
      algebraMap _ _ (QB.generator (QB.piece_step 0 n' h₂B) * QB.generator h₁B) *
        IsLocalization.Away.invSelf (QB.generator h₁B * QB.generator h₂B)
    rw [map_mul, hinv, map_mul, map_mul, hψel _ _ (Q.piece_step 0 n' h₂) (QB.piece_step 0 n' h₂B),
      hψel _ _ h₁ h₁B, ← map_mul]

theorem map_blowupCenterIdeal_of_smooth (k : Type u) [Field k] [PerfectField k] (A K B KB : Type u) [CommRing A] [CommRing K]
    [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] (l : ℕ)
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (φK : K →+* KB) (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (𝔠 IS : Ideal A) (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B)))
    (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (h₁B : φK m₁ ∈ QB.piece (n + 1, 0)) (h₂B : φK m₂ ∈ QB.piece (0, n' + 1))
    (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B)
    (hψel : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
      ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB))
    (hψA : ∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a))
    (𝔞 : Ideal A) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h𝔠 : 𝔠 = 𝔞 ^ a * IS ^ b) :
    Ideal.map ψ (normalizedChartIdeal k Q h₁ h₂) = blowupCenterIdealShift k QB l h₁B h₂B := by
  obtain ⟨hflat, hT⟩ := flat_chartMap k A K B KB φK hφK 𝔠 IS Q QB hQ hQB n n' m₁ m₂ h₁ h₂ h₁B h₂B ψ hψel hψA
  have hFGQ : Q.bigradedAlgebra.FG := normalBirees_fg k A K 𝔠 IS Q hQ
  exact map_blowupCenterIdeal_of_flat k Q QB l h₁ h₂ h₁B h₂B ψ hflat (fg_chartFittingIdeal k Q hFGQ h₁ h₂) hT
    (rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁B h₂B)
    (chart_fittingIdeal_smooth_base_change k A K B KB l hfree hrank φK hφK 𝔠 IS Q QB hQ hQB n n' m₁ m₂
      h₁ h₂ h₁B h₂B ψ hψel hψA)

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence

import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.AdicSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

lemma isPBasis_comp_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (ht : IsPBasis p t) : IsPBasis p (e ∘ t) := by
  have hm : ∀ I, pMonomial p (e ∘ t) I = e (pMonomial p t I) := fun I => by simp [pMonomial, map_prod, map_pow]
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, hm]
  · have h3 : (fun I => e.symm (b I)) = a := by
      apply hu
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, hm]
      simp
    funext I; rw [← h3]; simp

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem exists_pow_mul_eq_sum_pMonomial_mul_pow (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (hk : IsFFinite κ₁ p)
    (A₁ : Subalgebra κ₁ Ω) (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁) {N : ℕ} (τ₁ : Fin N → L₁) (hb : IsPBasis p τ₁)
    (hτ1 : ∀ i, (τ₁ i : Ω) ∈ A₁) :
    ∃ j : A₁, j ≠ 0 ∧ ∀ a : A₁, ∃ b : (Fin N → Fin p) → A₁,
      j ^ p * a = ∑ I, pMonomial p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) I * b I ^ p := by
  classical
  have hAL : ∀ a ∈ A₁, a ∈ L₁ := fun a ha => (hA.2.2 a).2 ⟨a, ha, 1, A₁.one_mem, by simp⟩
  let ι : A₁ →+* L₁ :=
    { toFun := fun a => ⟨a, hAL a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra A₁ L₁ := ι.toAlgebra
  have hinj : Function.Injective (algebraMap A₁ L₁) := fun x y h => by
    apply Subtype.ext; have := congrArg (fun z : L₁ => (z : Ω)) h; exact this
  have : FaithfulSMul A₁ L₁ := (faithfulSMul_iff_algebraMap_injective A₁ L₁).2 hinj
  have : IsFractionRing A₁ L₁ := by
    refine IsFractionRing.of_field A₁ L₁ ?_
    intro z
    obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 z).1 z.2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, by apply Subtype.ext; simp [e]; rfl⟩
  let e : L₁ ≃+* FractionRing A₁ := (FractionRing.algEquiv A₁ L₁).symm.toRingEquiv
  have hPB : IsPBasis p (algebraMap A₁ (FractionRing A₁) ∘ fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) := by
    have h := isPBasis_comp_ringEquiv p e τ₁ hb
    convert h using 1
    funext i
    show _ = (FractionRing.algEquiv A₁ L₁).symm (algebraMap A₁ L₁ ⟨_, hτ1 i⟩)
    exact ((FractionRing.algEquiv A₁ L₁).symm.commutes _).symm
  have : Algebra.FiniteType κ₁ A₁ := ⟨(Subalgebra.fg_top A₁).2 hA.1⟩
  obtain ⟨j, hj0, hj, -⟩ := PBasisProperties.existsConductorPBasisLocalization p κ₁ A₁ hk _ hPB
  exact ⟨j, hj0, hj⟩

end

def adicParameter {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (B : Subalgebra κ Ω) (hB : ∀ f ∈ B, w f ≤ 1)
    {ζ : Ω} (hζ : ζ ∈ B) : adicSeriesSubring w B hB ζ hζ :=
  ⟨ζ, mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w hζ)⟩

instance instCharPSubring {Ω : Type u} [Field Ω] (p : ℕ) [CharP Ω p] (S : Subring Ω) : CharP S p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff Ω p n]
  constructor
  · intro h; have := congrArg Subtype.val h; simpa using this
  · intro h; exact Subtype.ext (by simpa using h)

def ExistsApproxRingHomModPow : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      ∀ (hτ1 : ∀ i, (τ₁ i : Ω) ∈ A₁), (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ, ∀ hζ : ζ ∈ A₂, 0 < w ζ → w ζ < 1 →
    ∀ j : A₁, j ≠ 0 → (∀ a : A₁, ∃ b : (Fin N → Fin p) → A₁,
          j ^ p * a = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) I * b I ^ p) →
    ∃ (A₂' : Subalgebra κ₂ Ω) (hA' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂') (hle : A₂ ≤ A₂') (m M : ℕ), 1 ≤ m ∧ 3 * p * m ≤ M ∧
      ∃ φ₀ : A₁ →+* adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ) ⧸
          Ideal.span {adicParameter w A₂' hA'.2.1 (hle hζ) ^ M},
        (∀ i (c : adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ)), (c : Ω) = τ₁ i →
          Ideal.Quotient.mk _ c = φ₀ ⟨(τ₁ i : Ω), hτ1 i⟩) ∧
        (∃ js : adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ), Ideal.Quotient.mk _ js = φ₀ j ∧
          js ∣ adicParameter w A₂' hA'.2.1 (hle hζ) ^ m) ∧
        ∃ ε : ℝ≥0, ε ^ (p - 1) < w ζ ^ (m * p) ∧
          ∀ a : A₁, ∃ c : adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ), Ideal.Quotient.mk _ c = φ₀ a ∧
            w ((c : Ω) - a) ≤ ε

theorem existsApproxRingHomToSeries_of_existsApproxRingHomModPow (hAp : ExistsApproxRingHomModPow.{u} p) : ExistsApproxRingHomToSeries.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1
  obtain ⟨j, hj0, hj⟩ := exists_pow_mul_eq_sum_pMonomial_mul_pow p w κ₁ L₁ hC.1.1.1 A₁ hA₁ τ₁ hb1 hτ1
  obtain ⟨A', hA', hle, m, M, hm1, hmM, φ₀, hφτ, ⟨js, hjs, hdiv⟩, ε, hε, hεc⟩ :=
    hAp Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA
      ζ hζ hζ0 hζ1 j hj0 hj
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hτS : ∀ i, (τ₁ i : Ω) ∈ adicSeriesSet w A' ζ := fun i => by
    rw [(hτ i).1]; exact mem_adicSeriesSet_of_mem_centerLocalization w hA'.2.1 (mem_centerLocalization w (hle (hτ2 i)))
  let τS : Fin N → adicSeriesSubring w A' hA'.2.1 ζ (hle hζ) := fun i => ⟨(τ₁ i : Ω), hτS i⟩
  have hAL : ∀ x ∈ A₁, x ∈ L₁ := fun x hx => (hA₁.2.2 x).2 ⟨x, hx, 1, A₁.one_mem, by simp⟩
  have hpi : IsPIndependent p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) := by
    intro a ha I
    obtain ⟨c, -, hu⟩ := hb1 0
    have e1 : (fun I => (⟨(a I : Ω), hAL _ (a I).2⟩ : L₁)) = c := hu _ (by
      apply Subtype.ext
      have := congrArg Subtype.val ha
      simpa [pMonomial] using this.symm)
    have e0 : (fun _ => (0 : L₁)) = c := hu _ (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    have := congrFun (e1.trans e0.symm) I
    apply Subtype.ext
    simpa using congrArg Subtype.val this
  have hz0 : adicParameter w A' hA'.2.1 (hle hζ) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [adicParameter, ZeroMemClass.coe_zero] at this
    rw [this, map_zero] at hζ0; exact lt_irrefl _ hζ0
  obtain ⟨Φ, hΦτ, hΦc⟩ := PBasisProperties.existsLiftModPowOfPIndepConductor p A₁ (adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)) _ j hpi hj0 hj
    (adicParameter w A' hA'.2.1 (hle hζ)) (isAdicComplete_adicSeriesSubring w hA'.2.1 (hle hζ) hc hζ0 hζ1)
    (mem_nonZeroDivisors_of_ne_zero hz0) M m hm1 hmM φ₀ τS js (fun i => hφτ i (τS i) rfl) hjs hdiv
  have hrep : ∀ (a : A₁) (c : adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)), Ideal.Quotient.mk _ c = φ₀ a →
      w ((Φ a : Ω) - c) ≤ w ζ ^ (M - p * m) := by
    intro a c hcq
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (hΦc a c hcq)
    have he' : (e : Ω) * ζ ^ (M - p * m) = (Φ a : Ω) - c := by
      have := congrArg Subtype.val he; simpa [adicParameter] using this
    rw [← he', map_mul, map_pow]
    calc w (e : Ω) * w ζ ^ (M - p * m) ≤ 1 * w ζ ^ (M - p * m) :=
          mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_adicSeriesSet w e.2) (zero_le)
      _ = _ := one_mul _
  have hpm : 0 < p * m := Nat.mul_pos (by omega) hm1
  have hK : 2 * (p * m) ≤ M - p * m := by
    have : 3 * p * m = 3 * (p * m) := by ring
    omega
  have hmK : m < M - p * m := by
    have : m ≤ p * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  refine ⟨A', hA', hle, (adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)).subtype.comp Φ, j, max (w ζ ^ (M - p * m)) ε,
    fun a => (Φ a).2, fun i => ?_, hj, fun a => ?_, ?_⟩
  · show ((Φ ⟨(τ₁ i : Ω), hτ1 i⟩ : adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)) : Ω) = _
    rw [hΦτ i]
  · obtain ⟨c, hcq, hcw⟩ := hεc a
    show w ((Φ a : Ω) - a) ≤ _
    have : (Φ a : Ω) - a = ((Φ a : Ω) - c) + ((c : Ω) - a) := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le_max (hrep a c hcq) hcw)
  · show _ < w ((Φ j : Ω)) ^ p
    obtain ⟨q, hq⟩ := hdiv
    have hq' : ζ ^ m = (js : Ω) * q := by
      have := congrArg Subtype.val hq; simpa [adicParameter] using this
    have hjsw : w ζ ^ m ≤ w (js : Ω) := by
      have h := congrArg w hq'
      rw [map_pow, map_mul] at h
      rw [h]
      calc w (js : Ω) * w (q : Ω) ≤ w (js : Ω) * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w q.2) (zero_le)
        _ = _ := mul_one _
    have hd := hrep j js hjs
    have hdlt : w ((Φ j : Ω) - js) < w (js : Ω) :=
      lt_of_le_of_lt hd (lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 hmK) hjsw)
    have hΦj : w ζ ^ m ≤ w (Φ j : Ω) := by
      have h1 : w (js : Ω) ≤ max (w (Φ j : Ω)) (w ((Φ j : Ω) - js)) := by
        have := w.map_sub (Φ j : Ω) ((Φ j : Ω) - js)
        rwa [show (Φ j : Ω) - ((Φ j : Ω) - js) = js by ring] at this
      rcases le_max_iff.1 h1 with h | h
      · exact hjsw.trans h
      · exact absurd (lt_of_le_of_lt h hdlt) (lt_irrefl _)
    have hfin : w ζ ^ (m * p) ≤ w (Φ j : Ω) ^ p := by
      rw [pow_mul]; exact pow_le_pow_left₀ (zero_le) hΦj p
    rcases le_total (w ζ ^ (M - p * m)) ε with h | h
    · rw [max_eq_right h]; exact lt_of_lt_of_le hε hfin
    · rw [max_eq_left h, ← pow_mul]
      refine lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 ?_) hfin
      have h1 : M - p * m ≤ (M - p * m) * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : m * p = p * m := Nat.mul_comm _ _
      omega

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def closedUnitBall {κ : Subfield Ω} (A : Subalgebra κ Ω) (hA : ∀ f ∈ A, w f ≤ 1) : Subalgebra κ Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_mul] at *
    calc w a * w b ≤ 1 * 1 := mul_le_mul' ha hb
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (w.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' := fun c => hA _ (A.algebraMap_mem c)

lemma isAffineModel_sup {κ : Subfield Ω} {L : IntermediateField κ Ω} {A B : Subalgebra κ Ω}
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) (hBfg : B.FG) (hBL : ∀ x ∈ B, x ∈ L) (hB1 : ∀ x ∈ B, w x ≤ 1) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L (A ⊔ B) := by
  have hAL : ∀ a ∈ A, a ∈ L := fun a ha => (hA.2.2 a).2 ⟨a, ha, 1, A.one_mem, by simp⟩
  have hle : A ⊔ B ≤ L.toSubalgebra := sup_le (fun a ha => hAL a ha) (fun b hb => hBL b hb)
  refine ⟨hA.1.sup hBfg, fun f hf => (sup_le (c := closedUnitBall w A hA.2.1) (fun g hg => hA.2.1 g hg)
    (fun g hg => hB1 g hg)) hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
    exact ⟨g, (le_sup_left : A ≤ _) hg, h, (le_sup_left : A ≤ _) hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (hle hg) (hle hh)

lemma isAffineModel_sup_adjoin {κ : Subfield Ω} {L : IntermediateField κ Ω} {A : Subalgebra κ Ω}
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ L ∧ w x ≤ 1) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L (A ⊔ Algebra.adjoin κ (s : Set Ω)) := by
  refine isAffineModel_sup w hA ⟨s, rfl⟩ (fun x hx => ?_) (fun x hx => ?_)
  · exact (Algebra.adjoin_le (S := L.toSubalgebra) (fun y hy => (hs y hy).1)) hx
  · have hb : Algebra.adjoin κ (s : Set Ω) ≤ closedUnitBall w A hA.2.1 := Algebra.adjoin_le (fun y hy => (hs y hy).2)
    exact hb hx

lemma eval₂_le_one_and_sub_le_of_close {κ : Subfield Ω} {σ : Type*} (ψ₁ ψ₂ : κ →+* Ω) (x₁ x₂ : σ → Ω) (ε : ℝ≥0)
    (h1 : ∀ c, w (ψ₁ c) ≤ 1) (h2 : ∀ c, w (ψ₂ c) ≤ 1) (hx1 : ∀ i, w (x₁ i) ≤ 1) (hx2 : ∀ i, w (x₂ i) ≤ 1)
    (hc : ∀ c, w (ψ₁ c - ψ₂ c) ≤ ε) (hx : ∀ i, w (x₁ i - x₂ i) ≤ ε) (f : MvPolynomial σ κ) :
    w (MvPolynomial.eval₂ ψ₁ x₁ f) ≤ 1 ∧ w (MvPolynomial.eval₂ ψ₂ x₂ f) ≤ 1 ∧
      w (MvPolynomial.eval₂ ψ₁ x₁ f - MvPolynomial.eval₂ ψ₂ x₂ f) ≤ ε := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C]; exact ⟨h1 c, h2 c, hc c⟩
  | add f g hf hg =>
    simp only [MvPolynomial.eval₂_add]
    refine ⟨(w.map_add _ _).trans (max_le hf.1 hg.1), (w.map_add _ _).trans (max_le hf.2.1 hg.2.1), ?_⟩
    have : MvPolynomial.eval₂ ψ₁ x₁ f + MvPolynomial.eval₂ ψ₁ x₁ g -
        (MvPolynomial.eval₂ ψ₂ x₂ f + MvPolynomial.eval₂ ψ₂ x₂ g) =
        (MvPolynomial.eval₂ ψ₁ x₁ f - MvPolynomial.eval₂ ψ₂ x₂ f) +
        (MvPolynomial.eval₂ ψ₁ x₁ g - MvPolynomial.eval₂ ψ₂ x₂ g) := by ring
    rw [this]; exact (w.map_add _ _).trans (max_le hf.2.2 hg.2.2)
  | mul_X f n hf =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    refine ⟨(mul_le_mul' hf.1 (hx1 n)).trans (by simp), (mul_le_mul' hf.2.1 (hx2 n)).trans (by simp), ?_⟩
    have : MvPolynomial.eval₂ ψ₁ x₁ f * x₁ n - MvPolynomial.eval₂ ψ₂ x₂ f * x₂ n =
        MvPolynomial.eval₂ ψ₁ x₁ f * (x₁ n - x₂ n) + (MvPolynomial.eval₂ ψ₁ x₁ f - MvPolynomial.eval₂ ψ₂ x₂ f) * x₂ n := by
      ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul' hf.1 (hx n)).trans (by simp)
    · exact (mul_le_mul' hf.2.2 (hx2 n)).trans (by simp)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

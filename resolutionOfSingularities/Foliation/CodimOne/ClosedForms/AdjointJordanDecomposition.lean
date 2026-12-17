import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements
import Foliation.CodimOne.ClosedForms.PowerSeriesDerivations
import Foliation.CodimOne.ClosedForms.CompositionEndomorphisms

universe u v

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

section LiftQK

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  {N : Type*} [AddCommGroup N] [Module K N]

noncomputable def quotLiftLinear (P : Submodule A M) (T : M →ₗ[K] N) (h : ∀ x ∈ P, T x = 0) : (M ⧸ P) →ₗ[K] N :=
  (P.restrictScalars K).liftQ T (fun x hx => LinearMap.mem_ker.mpr (h x hx)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K P).symm.toLinearMap

theorem quotLiftLinear_mk (P : Submodule A M) (T : M →ₗ[K] N) (h : ∀ x ∈ P, T x = 0) (x : M) :
    quotLiftLinear P T h (Submodule.Quotient.mk x) = T x := by
  simp only [quotLiftLinear, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk]
  rfl

end LiftQK

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)

theorem derivation_apply_mem_pow_of_mem_pow_smul_top (n : ℕ) (Y : 𝓓) (hY : Y ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) (f : 𝓡) :
    Y f ∈ 𝔪 ^ n := by
  refine Submodule.smul_induction_on (p := fun Y : 𝓓 => Y f ∈ 𝔪 ^ n) hY ?_ ?_
  · intro a ha Y' _
    rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha
  · intro Y1 Y2 h1 h2
    rw [Derivation.add_apply]; exact add_mem h1 h2

theorem derivation_mem_pow_smul_top_of_apply_X_mem_pow (n : ℕ) (Y : 𝓓) (h : ∀ i, Y (X i) ∈ 𝔪 ^ n) :
    Y ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓) := by
  rw [PowerSeriesDerivations.derivation_eq_sum_smul_pderiv Y]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (h j) Submodule.mem_top

theorem lie_smul_derivation (D1 Y : 𝓓) (a : 𝓡) : ⁅D1, a • Y⁆ = D1 a • Y + a • ⁅D1, Y⁆ := by
  refine Derivation.ext fun f => ?_
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring_nf

theorem lie_mem_pow_smul_top (D1 : 𝓓) (n : ℕ) (hD : ∀ f ∈ 𝔪 ^ n, D1 f ∈ 𝔪 ^ n) (Y : 𝓓)
    (hY : Y ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) : ⁅D1, Y⁆ ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓) := by
  refine Submodule.smul_induction_on (p := fun Y : 𝓓 => ⁅D1, Y⁆ ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) hY ?_ ?_
  · intro a ha Y' _
    rw [lie_smul_derivation]
    exact add_mem (Submodule.smul_mem_smul (hD a ha) Submodule.mem_top)
      (Submodule.smul_mem_smul ha Submodule.mem_top)
  · intro Y1 Y2 h1 h2
    rw [lie_add]; exact add_mem h1 h2

theorem apply_mem_maximalIdeal_pow_of_inducesOnQuotient (n : ℕ) (T : 𝓡 → 𝓡) (τ : Module.End K (𝓡 ⧸ 𝔪 ^ n))
    (h : InducesOnQuotient K σ (𝔪 ^ n) T τ) (f : 𝓡) (hf : f ∈ 𝔪 ^ n) : T f ∈ 𝔪 ^ n := by
  rw [← Submodule.Quotient.mk_eq_zero, ← h, (Submodule.Quotient.mk_eq_zero _).mpr hf, map_zero]

variable (K σ) in

noncomputable def evalQuotPowSucc (n : ℕ) (Y : 𝓓) : (𝓡 ⧸ 𝔪 ^ (n + 1)) →ₗ[K] (𝓡 ⧸ 𝔪 ^ n) :=
  PowerSeriesDerivations.quotMapLinear (𝔪 ^ (n + 1)) (𝔪 ^ n) Y.toLinearMap (PowerSeriesDerivations.derivation_apply_mem_pow_of_mem_pow_succ Y 𝔪 n)

theorem evalQuotPowSucc_mk (n : ℕ) (Y : 𝓓) (f : 𝓡) :
    evalQuotPowSucc K σ n Y (Submodule.Quotient.mk f) = Submodule.Quotient.mk (Y f) := PowerSeriesDerivations.quotMapLinear_mk _ _ _ _ _

variable (K σ) in

noncomputable def evalQuotPowSuccLinear (n : ℕ) : 𝓓 →ₗ[K] ((𝓡 ⧸ 𝔪 ^ (n + 1)) →ₗ[K] (𝓡 ⧸ 𝔪 ^ n)) where
  toFun := evalQuotPowSucc K σ n
  map_add' Y1 Y2 := PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun f => by
    simp only [LinearMap.add_apply, evalQuotPowSucc_mk, Derivation.add_apply, Submodule.Quotient.mk_add]
  map_smul' c Y := PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun f => by
    simp only [LinearMap.smul_apply, evalQuotPowSucc_mk, Derivation.smul_apply, RingHom.id_apply,
      Submodule.Quotient.mk_smul]

theorem evalQuotPowSuccLinear_eq_zero_of_mem (n : ℕ) (Y : 𝓓) (hY : Y ∈ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) : evalQuotPowSuccLinear K σ n Y = 0 :=
  PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun f => by
    show evalQuotPowSucc K σ n Y _ = 0
    rw [evalQuotPowSucc_mk, Submodule.Quotient.mk_eq_zero]
    exact derivation_apply_mem_pow_of_mem_pow_smul_top n Y hY f

variable (K σ) in

noncomputable def evalQuotPowSuccLift (n : ℕ) :
    (𝓓 ⧸ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) →ₗ[K] ((𝓡 ⧸ 𝔪 ^ (n + 1)) →ₗ[K] (𝓡 ⧸ 𝔪 ^ n)) :=
  quotLiftLinear _ (evalQuotPowSuccLinear K σ n) (evalQuotPowSuccLinear_eq_zero_of_mem n)

theorem evalQuotPowSuccLift_mk (n : ℕ) (Y : 𝓓) (f : 𝓡) :
    evalQuotPowSuccLift K σ n (Submodule.Quotient.mk Y) (Submodule.Quotient.mk f) = Submodule.Quotient.mk (Y f) := by
  rw [evalQuotPowSuccLift, quotLiftLinear_mk]; exact evalQuotPowSucc_mk n Y f

theorem evalQuotPowSuccLift_injective (n : ℕ) : Function.Injective (evalQuotPowSuccLift K σ n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  rw [LinearMap.mem_ker] at hq
  rw [Submodule.mem_bot]
  induction q using Submodule.Quotient.induction_on with
  | H Y =>
  rw [Submodule.Quotient.mk_eq_zero]
  apply derivation_mem_pow_smul_top_of_apply_X_mem_pow
  intro i
  have := congrArg (fun φ => φ (Submodule.Quotient.mk (X i))) hq
  simp only [evalQuotPowSuccLift_mk, LinearMap.zero_apply] at this
  exact (Submodule.Quotient.mk_eq_zero _).mp this

theorem finiteDimensional_derivation_quot_pow_smul_top (n : ℕ) : FiniteDimensional K (𝓓 ⧸ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) := by
  haveI := PowerSeriesDerivations.finiteDimensional_quot_maximalIdeal_pow (K := K) (σ := σ) n
  haveI := PowerSeriesDerivations.finiteDimensional_quot_maximalIdeal_pow (K := K) (σ := σ) (n + 1)
  exact Module.Finite.of_injective (evalQuotPowSuccLift K σ n) (evalQuotPowSuccLift_injective n)

variable (K σ) in

noncomputable def adQuotPow (n : ℕ) (D1 : 𝓓) (hD : ∀ f ∈ 𝔪 ^ n, D1 f ∈ 𝔪 ^ n) :
    Module.End K (𝓓 ⧸ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) :=
  PowerSeriesDerivations.quotMapLinear _ _ (LieAlgebra.ad K 𝓓 D1) (fun Y hY => by
    rw [LieAlgebra.ad_apply]; exact lie_mem_pow_smul_top D1 n hD Y hY)

theorem adQuotPow_mk (n : ℕ) (D1 : 𝓓) (hD : ∀ f ∈ 𝔪 ^ n, D1 f ∈ 𝔪 ^ n) (Y : 𝓓) :
    adQuotPow K σ n D1 hD (Submodule.Quotient.mk Y) = Submodule.Quotient.mk ⁅D1, Y⁆ := by
  rw [adQuotPow, PowerSeriesDerivations.quotMapLinear_mk, LieAlgebra.ad_apply]

theorem evalQuotPowSuccLift_comp_adQuotPow (n : ℕ) (D1 : 𝓓) (hD : ∀ f ∈ 𝔪 ^ n, D1 f ∈ 𝔪 ^ n)
    (τn : Module.End K (𝓡 ⧸ 𝔪 ^ n)) (τn1 : Module.End K (𝓡 ⧸ 𝔪 ^ (n + 1)))
    (hn : InducesOnQuotient K σ (𝔪 ^ n) D1 τn) (hn1 : InducesOnQuotient K σ (𝔪 ^ (n + 1)) D1 τn1) :
    evalQuotPowSuccLift K σ n ∘ₗ adQuotPow K σ n D1 hD = (compLeftEnd τn - compRightEnd τn1) ∘ₗ evalQuotPowSuccLift K σ n := by
  refine PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun Y => ?_
  refine PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun f => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, adQuotPow_mk, evalQuotPowSuccLift_mk, LinearMap.sub_apply, compLeftEnd_apply,
    compRightEnd_apply, hn1 f, Derivation.commutator_apply, Submodule.Quotient.mk_sub]
  rw [hn]

theorem lie_eq_zero_of_isAdicJordanDecomposition (X₀ S N : 𝓓)
    (hJ : IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap) : ⁅S, N⁆ = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero]
  by_contra hne
  have : S (N f) - N (S f) = 0 := by
    apply PowerSeriesDerivations.eq_zero_of_forall_mem_pow
    intro k
    obtain ⟨τX, τS, τN, -, hS, hN, -, -, -, hc⟩ := hJ.2 k
    rw [← Submodule.Quotient.eq]
    have := congrArg (fun T : Module.End K _ => T (Submodule.Quotient.mk f)) hc.eq
    simp only [Module.End.mul_apply] at this
    have e1 := hN f; have e2 := hS f; have e3 := hS (N f); have e4 := hN (S f)
    simp only [Derivation.coeFn_coe] at e1 e2 e3 e4 this
    rw [e1, e2, e3, e4] at this
    exact this
  exact hne (sub_eq_zero.mp this)

variable (K σ) in

theorem isAdicJordanDecomposition_lie_jordanDecomposition [IsAlgClosed K] [CharZero K] (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hX : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), X₀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hJ : IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap) :
      (∀ n : ℕ, ∀ Y ∈ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ :
          Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))),
        ⁅X₀, Y⁆ ∈ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ :
          Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))) ∧
      (∀ n : ℕ, ∃ τX τS τN : Module.End K (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) ⧸
          (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ :
            Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))),
        InducesOnQuotient K σ _ (fun Y => ⁅X₀, Y⁆) τX ∧ InducesOnQuotient K σ _ (fun Y => ⁅S, Y⁆) τS ∧
        InducesOnQuotient K σ _ (fun Y => ⁅N, Y⁆) τN ∧
        τX = τS + τN ∧ Module.End.IsSemisimple τS ∧ IsNilpotent τN ∧ Commute τS τN) ∧
      (∀ W : Submodule K (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), IsAdicClosed K σ W →
        (∀ Y ∈ W, ⁅X₀, Y⁆ ∈ W) → ∀ Y ∈ W, ⁅S, Y⁆ ∈ W) := by

  have hXSN : X₀ = S + N := by
    exact Derivation.ext fun f => congrArg (fun T : 𝓡 →ₗ[K] 𝓡 => T f) hJ.1
  have hSN : ⁅S, N⁆ = 0 := lie_eq_zero_of_isAdicJordanDecomposition X₀ S N hJ
  have hXn : ∀ n : ℕ, ∀ f ∈ 𝔪 ^ n, X₀ f ∈ 𝔪 ^ n := fun n => PowerSeriesDerivations.derivation_mapsTo_pow X₀ 𝔪 hX n
  have hSn : ∀ n : ℕ, ∀ f ∈ 𝔪 ^ n, S f ∈ 𝔪 ^ n := fun n f hf => by
    obtain ⟨_, τS, _, _, h, _⟩ := hJ.2 n
    exact apply_mem_maximalIdeal_pow_of_inducesOnQuotient n S τS h f hf
  have hNn : ∀ n : ℕ, ∀ f ∈ 𝔪 ^ n, N f ∈ 𝔪 ^ n := fun n f hf => by
    obtain ⟨_, _, τN, _, _, h, _⟩ := hJ.2 n
    exact apply_mem_maximalIdeal_pow_of_inducesOnQuotient n N τN h f hf

  have level : ∀ n : ℕ, adQuotPow K σ n X₀ (hXn n) = adQuotPow K σ n S (hSn n) + adQuotPow K σ n N (hNn n) ∧
      (adQuotPow K σ n S (hSn n)).IsSemisimple ∧ IsNilpotent (adQuotPow K σ n N (hNn n)) ∧
      Commute (adQuotPow K σ n S (hSn n)) (adQuotPow K σ n N (hNn n)) := by
    intro n
    obtain ⟨_, τSn, τNn, _, hSn', hNn', _, hssn, hniln, _⟩ := hJ.2 n
    obtain ⟨_, τSn1, τNn1, _, hSn1', hNn1', _, hssn1, hniln1, _⟩ := hJ.2 (n + 1)
    haveI := PowerSeriesDerivations.finiteDimensional_quot_maximalIdeal_pow (K := K) (σ := σ) n
    haveI := PowerSeriesDerivations.finiteDimensional_quot_maximalIdeal_pow (K := K) (σ := σ) (n + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun Y => ?_
      simp only [LinearMap.add_apply, adQuotPow_mk, hXSN, add_lie, Submodule.Quotient.mk_add]
    · refine isSemisimple_of_injective_of_comp_eq (evalQuotPowSuccLift K σ n) (evalQuotPowSuccLift_injective n) _ (compLeftEnd τSn - compRightEnd τSn1)
        (evalQuotPowSuccLift_comp_adQuotPow n S (hSn n) τSn τSn1 hSn' hSn1') ?_
      exact (compLeftEnd_isSemisimple hssn).sub_of_commute (compLeftEnd_commute_compRightEnd _ _) (compRightEnd_isSemisimple hssn1)
    · refine isNilpotent_of_injective_of_comp_eq (evalQuotPowSuccLift K σ n) (evalQuotPowSuccLift_injective n) _ (compLeftEnd τNn - compRightEnd τNn1)
        (evalQuotPowSuccLift_comp_adQuotPow n N (hNn n) τNn τNn1 hNn' hNn1') ?_
      exact (compLeftEnd_commute_compRightEnd _ _).isNilpotent_sub (compLeftEnd_isNilpotent hniln) (compRightEnd_isNilpotent hniln1)
    · show adQuotPow K σ n S (hSn n) * adQuotPow K σ n N (hNn n) = adQuotPow K σ n N (hNn n) * adQuotPow K σ n S (hSn n)
      refine PowerSeriesDerivations.quot_linearMap_ext _ _ _ fun Y => ?_
      simp only [Module.End.mul_apply, adQuotPow_mk]
      rw [leibniz_lie, hSN, zero_lie, zero_add]
  refine ⟨fun n Y hY => lie_mem_pow_smul_top X₀ n (hXn n) Y hY, fun n => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := level n
    exact ⟨adQuotPow K σ n X₀ (hXn n), adQuotPow K σ n S (hSn n), adQuotPow K σ n N (hNn n),
      adQuotPow_mk n X₀ (hXn n), adQuotPow_mk n S (hSn n), adQuotPow_mk n N (hNn n), h1, h2, h3, h4⟩
  · intro W hW hXW Y hY
    apply hW
    intro n
    obtain ⟨h1, h2, h3, h4⟩ := level n
    haveI := finiteDimensional_derivation_quot_pow_smul_top (K := K) (σ := σ) n
    set τX := adQuotPow K σ n X₀ (hXn n)
    set τS := adQuotPow K σ n S (hSn n)
    set τN := adQuotPow K σ n N (hNn n)
    obtain ⟨n0, hn0, s0, hs0, hn0nil, hs0ss, hX0⟩ := Module.End.exists_isNilpotent_isSemisimple (f := τX)
    have hc0 : Commute n0 s0 :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute hs0
        (Algebra.commute_of_mem_adjoin_singleton_of_commute hn0 (Commute.refl τX)).symm |>.symm |> fun h => h.symm
    have huniq := Module.End.isNilpotent_isSemisimple_unique h3 h2 hn0nil hs0ss h4.symm hc0
      (by rw [add_comm, ← h1, hX0])
    have hSmem : τS ∈ Algebra.adjoin K {τX} := huniq.2 ▸ hs0
    set Wb : Submodule K (𝓓 ⧸ (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓)) := W.map (PowerSeriesDerivations.restrictScalarsMkQ (K := K) (𝔪 ^ n • ⊤ : Submodule 𝓡 𝓓))
    have hXWb : ∀ x ∈ Wb, τX x ∈ Wb := by
      rintro _ ⟨Y', hY', rfl⟩
      exact ⟨⁅X₀, Y'⁆, hXW Y' hY', by simp [τX, adQuotPow_mk]⟩
    obtain ⟨g, hg, hgeq⟩ := apply_mem_of_mem_adjoin_singleton_of_stable τX τS hSmem Wb hXWb _ ⟨Y, hY, rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [← Submodule.Quotient.eq]
    simp only [PowerSeriesDerivations.restrictScalarsMkQ_apply, τS, adQuotPow_mk] at hgeq
    exact hgeq.symm

end Foliation.CodimOne.ClosedForms

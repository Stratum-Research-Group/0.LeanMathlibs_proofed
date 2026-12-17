import Mathlib
import Foliation.AllRanks.Local.GoodLocus.FormalModelFreeInvolutive
import Foliation.AllRanks.Local.GoodLocus.CohenChartAtClosedPoint
import Foliation.AllRanks.Local.GoodLocus.LocalizedDerivationBasis

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries IsLocalRing Statement.RationalCharts GoodLocus

section Gens

variable {B : Type u} [CommRing B] [IsDomain B]

theorem exists_maximalIdeal_generators_of_regular (p : Ideal B) [p.IsMaximal] [IsRegularLocalRing (Localization.AtPrime p)] :
    ∃ (n : ℕ) (y : Fin n → B), (∀ i, y i ∈ p) ∧
      Ideal.span (Set.range fun i => algebraMap B (Localization.AtPrime p) (y i)) =
        maximalIdeal (Localization.AtPrime p) ∧
      (n : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := by
  classical
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (Localization.AtPrime p)))
  let x : Fin s.card → Localization.AtPrime p := fun i => (s.equivFin.symm i : Localization.AtPrime p)
  have hrange : Set.range x = (s : Set (Localization.AtPrime p)) := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hr; exact ⟨s.equivFin ⟨r, hr⟩, by simp [x]⟩
  have hspan : Ideal.span (Set.range x) = maximalIdeal (Localization.AtPrime p) := by
    rw [hrange]; exact hs_span
  have hdim : (s.card : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := by
    rw [hs_card, IsRegularLocalRing.spanFinrank_maximalIdeal]
  choose bt hbt using fun i => IsLocalization.mk'_surjective p.primeCompl (x i)
  let b : Fin s.card → B := fun i => (bt i).1
  let t : Fin s.card → p.primeCompl := fun i => (bt i).2
  have hb : ∀ i, algebraMap B (Localization.AtPrime p) (b i) =
      x i * algebraMap B (Localization.AtPrime p) (t i) := fun i => by
    rw [← hbt i]; exact (IsLocalization.mk'_spec _ _ _).symm
  have hspan' : Ideal.span (Set.range fun i => algebraMap B (Localization.AtPrime p) (b i)) =
      maximalIdeal (Localization.AtPrime p) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show algebraMap B (Localization.AtPrime p) (b i) ∈ _
      rw [hb, ← hspan]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [← hspan, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime p) (t i)
      have e : x i = algebraMap B (Localization.AtPrime p) (b i) * ↑u⁻¹ := by
        rw [hb, ← hu, _root_.mul_assoc, Units.mul_inv, _root_.mul_one]
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨s.card, b, fun i => ?_, hspan', hdim⟩
  by_contra h
  have hm : algebraMap B (Localization.AtPrime p) (b i) ∈ maximalIdeal (Localization.AtPrime p) := by
    rw [← hspan']; exact Ideal.subset_span ⟨i, rfl⟩
  exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsLocalization.map_units _ (⟨b i, h⟩ : p.primeCompl))

end Gens

theorem map_mem_maximalIdeal_pow_of_generators {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S] [IsLocalRing S] {n : ℕ}
    {x : Fin n → O} (hspan : Ideal.span (Set.range x) = maximalIdeal O) (f : O →+* S)
    (hf : ∀ i, f (x i) ∈ maximalIdeal S) {N : ℕ} {z : O} (hz : z ∈ maximalIdeal O ^ N) :
    f z ∈ maximalIdeal S ^ N := by
  have hm : Ideal.map f (maximalIdeal O) ≤ maximalIdeal S := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hf i
  have h1 : f z ∈ Ideal.map f (maximalIdeal O ^ N) := Ideal.mem_map_of_mem _ hz
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hm N h1

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem existsFormalModelAlongArc : ExistsFormalModelAlongArc.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hI ρ δ p _ hSGp ψ hψ
  classical
  haveI : IsRegularLocalRing (Localization.AtPrime p) := hreg p
  obtain ⟨n, y, hyp, hspan, hdim⟩ := exists_maximalIdeal_generators_of_regular p
  have hres := exists_sub_algebraMap_mem_maximalIdeal_atClosedPoint (k := k) p
  let ι := cohenChart hspan hres hdim
  have hιinj : Function.Injective ι := cohenChart_injective hspan hres hdim
  have hιx : ∀ i, ι (algebraMap B (Localization.AtPrime p) (y i)) = X i := cohenChart_coord hspan hres hdim
  let φ : Fin n → PowerSeries k := fun i => ψ (y i)
  have hφ : ∀ i, PowerSeries.constantCoeff (φ i) = 0 := fun i => hψ _ (hyp i)
  let a : Fin n → MvPowerSeries (Option (Fin n)) k := fun i => X (some i) + embedTVariable k n (φ i)
  have ham : ∀ i, a i ∈ maximalIdeal (MvPowerSeries (Option (Fin n)) k) := fun i =>
    add_mem (X_mem_maximalIdeal _) (embedTVariable_mem_maximalIdeal (hφ i))
  have ha : MvPowerSeries.HasSubst a := ⟨fun i => by
    rw [(TerminalCase.mem_maximalIdeal_iff_constantCoeff_eq_zero _).1 (ham i)]; exact IsNilpotent.zero, fun d => Set.toFinite _⟩
  let θ : MvPowerSeries (Fin n) k →ₐ[k] MvPowerSeries (Option (Fin n)) k := MvPowerSeries.substAlgHom ha

  let bb : Option (Fin n) → MvPowerSeries (Fin n) k := fun v => Option.elim v 0 X
  have hbb : MvPowerSeries.HasSubst bb := ⟨fun v => by
    cases v with
    | none => simp [bb]
    | some i => simp [bb], fun d => Set.toFinite _⟩
  let ev : MvPowerSeries (Option (Fin n)) k →ₐ[k] MvPowerSeries (Fin n) k := MvPowerSeries.substAlgHom hbb
  have hev_none : ev (X none) = 0 := by
    show MvPowerSeries.substAlgHom hbb (X none) = 0
    rw [MvPowerSeries.substAlgHom_X]; rfl
  have hev_some : ∀ i, ev (X (some i)) = X i := fun i => by
    show MvPowerSeries.substAlgHom hbb (X (some i)) = X i
    rw [MvPowerSeries.substAlgHom_X]; rfl
  have hev_a : ∀ i, ev (a i) = X i := fun i => by
    obtain ⟨q, hq⟩ := exists_embedTVariable_eq_X_mul_of_constantCoeff_eq_zero (n := n) (hφ i)
    simp only [a, map_add, hev_some, hq, map_mul, hev_none, MulZeroClass.zero_mul, add_zero]
  have hevθ : ∀ f, ev (θ f) = f := by
    intro f
    have e1 : ev (θ f) = MvPowerSeries.subst (fun s => MvPowerSeries.subst bb (a s)) f := by
      simp only [ev, θ, MvPowerSeries.substAlgHom_apply]
      exact MvPowerSeries.subst_comp_subst_apply ha hbb f
    have e2 : (fun s => MvPowerSeries.subst bb (a s)) = (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k) := by
      funext s
      rw [← hev_a s]
      simp [ev]
    rw [e1, e2, MvPowerSeries.subst_self]
    rfl
  have hθinj : Function.Injective θ := Function.LeftInverse.injective hevθ
  let J : Localization.AtPrime p →ₐ[k] MvPowerSeries (Option (Fin n)) k := θ.comp ι
  have hJinj : Function.Injective J := hθinj.comp hιinj
  have hJx : ∀ i, J (algebraMap B (Localization.AtPrime p) (y i)) = X (some i) + embedTVariable k n (φ i) := fun i => by
    simp only [J, θ, AlgHom.comp_apply, hιx, MvPowerSeries.substAlgHom_X, a]
  obtain ⟨hFI, hbasis, hSG⟩ := pushDerivation_isBasis_freeInvolutive J (fun i => algebraMap B (Localization.AtPrime p) (y i)) φ hJx hφ hspan
    hres hJinj (fun j => localizeDerivation p (δ j : Derivation k B B)) (linearIndependent_localizeDerivation p δ) (lie_localizeDerivation_mem_span p δ hI)
    (by rw [← localizeDerivationModule_eq_span_localizeDerivation p δ]; exact hSGp)

  have hunit : ∀ s : p.primeCompl, IsUnit (ψ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨c, hc⟩ := hres (algebraMap B (Localization.AtPrime p) s)
    have hsc : s - algebraMap k B c ∈ p := by
      by_contra h
      have hm : algebraMap B (Localization.AtPrime p) (s - algebraMap k B c) ∈ maximalIdeal _ := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply]; exact hc
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsLocalization.map_units _ (⟨_, h⟩ : p.primeCompl))
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hsc
      exact hs hsc
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have e : ψ s = ψ (s - algebraMap k B c) + algebraMap k (PowerSeries k) c := by
      rw [map_sub, AlgHom.commutes, sub_add_cancel]
    rw [e, map_add, hψ _ hsc, zero_add]
    simpa [PowerSeries.algebraMap_apply] using hc0
  let ψ' : Localization.AtPrime p →ₐ[k] PowerSeries k := IsLocalization.liftAlgHom (M := p.primeCompl) hunit
  have hψ' : ∀ b, ψ' (algebraMap B (Localization.AtPrime p) b) = ψ b := fun b => by
    simp [ψ', IsLocalization.lift_eq]
  let T : Localization.AtPrime p →ₐ[k] MvPowerSeries (Option (Fin n)) k := (embedTVariable k n).comp ψ'
  have hT : ∀ b, T (algebraMap B (Localization.AtPrime p) b) = embedTVariable k n (ψ b) := fun b => by
    simp only [T, AlgHom.comp_apply, hψ']

  have hJT : ∀ z, J z - T z ∈ curveIdeal k n := by
    intro z
    refine mem_of_forall_mem_sup_maximalIdeal_pow _ _ fun N => ?_
    obtain ⟨P, hP⟩ := exists_polynomial_approx_mod_pow hspan hres N z
    have hpoly : J (MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i)) P) -
        T (MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i)) P) ∈ curveIdeal k n := by
      rw [← Ideal.Quotient.eq]
      have e : ((Ideal.Quotient.mkₐ k (curveIdeal k n)).comp J).comp
            (MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i))) =
          ((Ideal.Quotient.mkₐ k (curveIdeal k n)).comp T).comp
            (MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i))) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hJx, hT, Ideal.Quotient.mkₐ_eq_mk, map_add]
        have hxI : (X (some i) : MvPowerSeries (Option (Fin n)) k) ∈ curveIdeal k n := Ideal.subset_span ⟨i, rfl⟩
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hxI, zero_add]
      exact congrArg (fun F => F P) e
    have hJm : ∀ i, J (algebraMap B (Localization.AtPrime p) (y i)) ∈
        maximalIdeal (MvPowerSeries (Option (Fin n)) k) := fun i => by rw [hJx]; exact ham i
    have hTm : ∀ i, T (algebraMap B (Localization.AtPrime p) (y i)) ∈
        maximalIdeal (MvPowerSeries (Option (Fin n)) k) := fun i => by rw [hT]; exact embedTVariable_mem_maximalIdeal (hψ _ (hyp i))
    have e : J z - T z = (J (MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i)) P) -
        T (MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i)) P)) +
        (J (z - MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i)) P) -
          T (z - MvPolynomial.aeval (fun i => algebraMap B (Localization.AtPrime p) (y i)) P)) := by
      rw [map_sub, map_sub]; ring
    rw [e]
    exact Submodule.add_mem_sup hpoly (sub_mem (map_mem_maximalIdeal_pow_of_generators hspan J.toRingHom hJm hP)
      (map_mem_maximalIdeal_pow_of_generators hspan T.toRingHom hTm hP))
  refine ⟨n, J.comp (IsScalarTower.toAlgHom k B (Localization.AtPrime p)), _,
    fun m => pushDerivation J (fun i => algebraMap B (Localization.AtPrime p) (y i)) (localizeDerivation p (δ m : Derivation k B B)), y,
    hFI, hSG, hbasis, fun m => pushDerivation_X_none _ _ _, fun m b => ?_, fun b => ?_, fun i => ?_⟩
  · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [pushDerivation_map J _ φ hJx hφ hspan hres, localizeDerivation_algebraMap]
  · have := hJT (algebraMap B (Localization.AtPrime p) b)
    rw [hT] at this
    simpa only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] using this
  · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    exact hJx i

end Foliation.AllRanks.Local.GoodLocus

import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.LimitLemma.FineHasseSeries
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Foundations.PBasisLifting

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem fineHasseTaylor_exists_hasseRingHom {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (i : σ) :
    ∃ G₀ : MvPowerSeries σ R →+* PowerSeries (MvPowerSeries σ R),
      ∀ g (s : ℕ), PowerSeries.coeff s (G₀ g) = hasseDerivRing (Finsupp.single i s) g := by
  classical
  have hd : ∀ (s : ℕ) (g : MvPowerSeries σ R) (e : σ →₀ ℕ),
      coeff e (hasseDerivRing (Finsupp.single i s) g) =
        (((e i + s).choose s : ℕ) : R) * coeff (e + Finsupp.single i s) g := by
    intro s g e
    show (∏ t, (((e t + Finsupp.single i s t).choose (Finsupp.single i s t) : ℕ) : R)) *
      coeff (e + Finsupp.single i s) g = _
    rw [Finset.prod_eq_single i (fun t _ ht => by
        rw [Finsupp.single_eq_of_ne ht, Nat.choose_zero_right, Nat.cast_one])
      (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]

  have hmul : ∀ (s : ℕ) (f g : MvPowerSeries σ R),
      hasseDerivRing (Finsupp.single i s) (f * g) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          hasseDerivRing (Finsupp.single i p.1) f * hasseDerivRing (Finsupp.single i p.2) g := by
    intro s f g
    refine MvPowerSeries.ext fun e => ?_
    rw [hd, map_sum]
    simp only [coeff_mul, hd]

    have step1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal e,
          (((q.1 i + p.1).choose p.1 : ℕ) : R) * coeff (q.1 + Finsupp.single i p.1) f *
            ((((q.2 i + p.2).choose p.2 : ℕ) : R) * coeff (q.2 + Finsupp.single i p.2) g) =
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal (e + Finsupp.single i s),
          if p.1 ≤ r.1 i ∧ p.2 ≤ r.2 i then
            (((r.1 i).choose p.1 : ℕ) : R) * (((r.2 i).choose p.2 : ℕ) : R) *
              (coeff r.1 f * coeff r.2 g)
          else 0 := by
      intro p hp
      have hps : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun q => (q.1 + Finsupp.single i p.1, q.2 + Finsupp.single i p.2))
        (fun r => (r.1 - Finsupp.single i p.1, r.2 - Finsupp.single i p.2)) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        have hqe : q.1 + q.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finsupp.add_apply,
          Finsupp.single_eq_same]
        refine ⟨?_, by omega, by omega⟩
        rw [← hqe, ← hps, Finsupp.single_add]
        abel
      · intro r hr
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hr
        obtain ⟨hr1, hr2, hr3⟩ := hr
        simp only [Finset.HasAntidiagonal.mem_antidiagonal]
        ext t
        have := congrArg (fun f => f t) hr1
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this ⊢
        split_ifs at this ⊢ with h
        · subst h
          omega
        · omega
      · intro q _
        simp only [add_tsub_cancel_right]
      · intro r hr
        simp only [Finset.mem_filter] at hr
        obtain ⟨-, hr2, hr3⟩ := hr
        have e1 : Finsupp.single i p.1 ≤ r.1 := by rw [Finsupp.single_le_iff]; exact hr2
        have e2 : Finsupp.single i p.2 ≤ r.2 := by rw [Finsupp.single_le_iff]; exact hr3
        simp only [tsub_add_cancel_of_le e1, tsub_add_cancel_of_le e2]
      · intro q _
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        ring
    rw [Finset.sum_congr rfl step1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hri : r.1 i + r.2 i = e i + s := by
      have := congrArg (fun f => f i) (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)
      simpa using this
    have hdrop : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal s,
        (if p.1 ≤ r.1 i ∧ p.2 ≤ r.2 i then
          (((r.1 i).choose p.1 : ℕ) : R) * (((r.2 i).choose p.2 : ℕ) : R) *
            (coeff r.1 f * coeff r.2 g)
        else 0) = (((r.1 i).choose p.1 * (r.2 i).choose p.2 : ℕ) : R) *
            (coeff r.1 f * coeff r.2 g) := by
      intro p _
      split_ifs with h
      · push_cast
        ring
      · rcases not_and_or.mp h with h' | h'
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp h'), zero_mul, Nat.cast_zero, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp h'), mul_zero, Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hdrop, ← Finset.sum_mul, ← Nat.cast_sum, ← Nat.add_choose_eq, hri]
  let G₀ : MvPowerSeries σ R →+* PowerSeries (MvPowerSeries σ R) :=
    { toFun := fun g => PowerSeries.mk fun s => hasseDerivRing (Finsupp.single i s) g
      map_one' := by
        refine PowerSeries.ext fun s => MvPowerSeries.ext fun e => ?_
        rw [PowerSeries.coeff_mk, hd, coeff_one, PowerSeries.coeff_one]
        by_cases hs : s = 0
        · subst hs
          simp only [Finsupp.single_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
            if_true, coeff_one]
        · rw [if_neg hs, if_neg, mul_zero, coeff_zero]
          intro h
          have := congrArg (fun f => f i) h
          simp at this
          omega
      map_mul' := fun f g => by
        refine PowerSeries.ext fun s => ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, hmul]
        simp only [PowerSeries.coeff_mk]
      map_zero' := by
        refine PowerSeries.ext fun s => MvPowerSeries.ext fun e => ?_
        rw [PowerSeries.coeff_mk, hd, map_zero, mul_zero, map_zero, map_zero]
      map_add' := fun f g => by
        refine PowerSeries.ext fun s => MvPowerSeries.ext fun e => ?_
        rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hd, map_add,
          map_add, hd, hd, mul_add] }
  exact ⟨G₀, fun g s =>
    PowerSeries.coeff_mk (R := MvPowerSeries σ R) s (fun s => hasseDerivRing (Finsupp.single i s) g)⟩

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

def fineHasseTaylor_unitEmb {ι : Type*} (i₀ : ι) : Unit ↪ ({i₀} : Set ι) :=
  ⟨fun _ => ⟨i₀, Set.mem_singleton i₀⟩, fun _ _ _ => Subsingleton.elim _ _⟩

def fineHasseTaylor_one {ι : Type*} (B : ι → S.k) (i₀ : ι) : S.k →+* PowerSeries S.k :=
  (MvPowerSeries.killCompl (R := S.k) (fineHasseTaylor_unitEmb i₀)).toRingHom.comp
    (taylorMap B {i₀})

def fineHasseTaylor_O {ι : Type*} (B : ι → S.k) (i₀ : ι) :
    PowerSeries S.k →+* PowerSeries (PowerSeries S.k) :=
  FineHasseSeries.coefMap Unit (S.fineHasseTaylor_one B i₀)

theorem fineHasseTaylor_exists_K' [Fact p.Prime] {ι : Type*} {B : ι → S.k} (hB : IsPBasis p B)
    (i₀ : ι) :
    ∃ θ : S.K' →+* PowerSeries S.K', (∀ c, PowerSeries.constantCoeff (θ c) = c) ∧
      ∀ a : PowerSeries S.k, θ (algebraMap (PowerSeries S.k) S.K' a) =
        PowerSeries.map (algebraMap (PowerSeries S.k) S.K') (S.fineHasseTaylor_O B i₀ a) := by
  classical
  have hp := (Fact.out : p.Prime)
  set O := PowerSeries S.k
  set K := LaurentSeries S.k

  set θO : O →+* PowerSeries S.K' :=
    (PowerSeries.map (algebraMap O S.K')).comp (S.fineHasseTaylor_O B i₀) with hθO
  have hT := taylorMap_isTaylorMap_of_isPBasis hB {i₀}
  have htay0 : ∀ c : S.k, PowerSeries.constantCoeff (S.fineHasseTaylor_one B i₀ c) = c := by
    intro c
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_def (s := 0) (by simp)]
    simp only [fineHasseTaylor_one, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coeff_killCompl,
      Finsupp.embDomain_zero]
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT.constantCoeff_apply]
  have hO0 : ∀ a : O, PowerSeries.constantCoeff (S.fineHasseTaylor_O B i₀ a) = a := by
    intro a
    refine MvPowerSeries.ext fun e => ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fineHasseTaylor_O,
      FineHasseSeries.coeff_coeff_coefMap, PowerSeries.coeff_zero_eq_constantCoeff_apply, htay0]
  have hθO0 : ∀ a : O, PowerSeries.constantCoeff (θO a) = algebraMap O S.K' a := by
    intro a
    rw [hθO, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hO0]
  have hOK' : Function.Injective (algebraMap O S.K') := by
    rw [IsScalarTower.algebraMap_eq O K S.K']
    exact (algebraMap K S.K').injective.comp (IsFractionRing.injective O K)

  have hunit : ∀ a : nonZeroDivisors O, IsUnit (θO a) := by
    intro a
    rw [PowerSeries.isUnit_iff_constantCoeff, hθO0]
    exact (map_ne_zero_iff _ hOK').mpr (nonZeroDivisors.ne_zero a.2) |>.isUnit
  let θK : K →+* PowerSeries S.K' := IsLocalization.lift (M := nonZeroDivisors O) hunit
  have hθK : ∀ a : O, θK (algebraMap O K a) = θO a := fun a => IsLocalization.lift_eq _ _
  have hθK0 : (PowerSeries.constantCoeff (R := S.K')).comp θK = algebraMap K S.K' := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors O) (RingHom.ext fun a => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hθK, hθO0,
      ← IsScalarTower.algebraMap_apply]

  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap S.k K).injective p
  have _ : CharP S.K' p := charP_of_injective_algebraMap (algebraMap K S.K').injective p
  have _ : CharP (PowerSeries S.K') p :=
    charP_of_injective_ringHom (f := (PowerSeries.C : S.K' →+* PowerSeries S.K'))
      PowerSeries.C_injective p
  obtain ⟨Bs, -, hBK⟩ := PBasis.exists_isPBasis_superset (p := p) (k := K) (s := ∅)
    (isPIndependent_of_isEmpty hp.ne_zero _)
  have hBK' : IsPBasis p (fun x : Bs => algebraMap K S.K' x) := hBK.algebraMap_of_isSeparable
  set I : Ideal (PowerSeries S.K') := Ideal.span {PowerSeries.X} with hI
  have hmodI : ∀ f g : PowerSeries S.K', PowerSeries.constantCoeff f = PowerSeries.constantCoeff g →
      Ideal.Quotient.mk I f = Ideal.Quotient.mk I g := by
    intro f g h
    rw [Ideal.Quotient.eq, hI, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, h,
      sub_self]
  have hconst : ∀ f : PowerSeries S.K', Ideal.Quotient.mk I f =
      Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff f)) := fun f =>
    hmodI _ _ (by rw [PowerSeries.constantCoeff_C])
  let φ₀ : S.K' →+* PowerSeries S.K' ⧸ I := (Ideal.Quotient.mk I).comp PowerSeries.C
  have hs : ∀ x : Bs, Ideal.Quotient.mk I (θK x) = φ₀ (algebraMap K S.K' x) := by
    intro x
    rw [hconst]
    show _ = Ideal.Quotient.mk I (PowerSeries.C (algebraMap K S.K' x))
    rw [← RingHom.comp_apply PowerSeries.constantCoeff θK, hθK0]
  obtain ⟨θ, ⟨hθ1, hθ2⟩, -⟩ := hBK'.existsUnique_lift I φ₀ (fun x => θK x) hs
  have hθc : ∀ c, PowerSeries.constantCoeff (θ c) = c := by
    intro c
    have h1 := RingHom.congr_fun hθ1 c
    rw [RingHom.comp_apply, hconst] at h1
    have h2 := Ideal.Quotient.eq.mp h1
    rw [hI, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, sub_eq_zero] at h2
    exact h2

  have hθK' : θ.comp (algebraMap K S.K') = θK := by
    obtain ⟨χ, -, huniq⟩ := hBK.existsUnique_lift I ((Ideal.Quotient.mk I).comp θK)
      (fun x => θK x) (fun x => rfl)
    have e1 : (Ideal.Quotient.mk I).comp (θ.comp (algebraMap K S.K')) =
        (Ideal.Quotient.mk I).comp θK := by
      refine RingHom.ext fun x => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hconst, hθc, hconst (θK x)]
      rw [← RingHom.comp_apply PowerSeries.constantCoeff θK, hθK0]
    exact (huniq _ ⟨e1, fun x => hθ2 x⟩).trans (huniq θK ⟨rfl, fun x => rfl⟩).symm
  refine ⟨θ, hθc, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply O K S.K', ← RingHom.comp_apply θ, hθK', hθK, hθO]
  rfl

end Setting

end LimitLemma

end LargeCharacteristic

end

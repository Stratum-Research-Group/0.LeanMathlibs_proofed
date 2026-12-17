import LargeCharacteristic.Mixed.LogGerm.BaseChange
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Invariant.Specialization
import LargeCharacteristic.LocalInvariant.PlusChain
import LargeCharacteristic.LocalInvariant.SemicontinuityLemmas
import LargeCharacteristic.LocalInvariant.PrimeCompletion
import LargeCharacteristic.LocalInvariant.LengthBounds
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.Mixed.RegularMixed
import LargeCharacteristic.Mixed.CohenStructure
import LargeCharacteristic.Mixed.CompleteCatenary
import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.Excellent.UnmixedAux
import LargeCharacteristic.Excellent.Unmixed
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.LocalInvariant.BaseChangeCore

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SpecialBase

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

def logSupportIn (e : Fin s → D) (y : Ideal D) : Finset (Fin s) :=
  Finset.univ.filter fun j => e j ∈ y

def logSubFamily (e : Fin s → D) (y : Ideal D) [y.IsPrime] :
    Fin (logSupportIn e y).card → logCompletion (Localization.AtPrime y) :=
  fun k => algebraMap D (logCompletion (Localization.AtPrime y))
    (e ((logSupportIn e y).orderEmbOfFin rfl k))

def logExtendByZero (e : Fin s → D) (y : Ideal D) (ε : Fin (logSupportIn e y).card → ℝ) :
    Fin s → ℝ :=
  fun j => if h : j ∈ logSupportIn e y then
    ε (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) else 0

private theorem logSpecialStep_spst1_natOf {x : ℕ∞} {c k : ℕ}
    (h : (x : WithBot ℕ∞) + (c : WithBot ℕ∞) = (k : WithBot ℕ∞)) :
    ∃ m : ℕ, x = m ∧ m + c = k := by
  induction x using ENat.recTopCoe with
  | top =>
    exfalso
    have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + (c : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
    rw [h1, ← WithBot.coe_natCast, WithBot.coe_inj] at h
    exact ENat.top_ne_natCast k h
  | coe m =>
    refine ⟨m, rfl, ?_⟩
    exact_mod_cast h

private theorem logSpecialStep_spst1_arith {x : WithBot ℕ∞} {m q : ℕ}
    (h : (m : WithBot ℕ∞) + x = (q : WithBot ℕ∞)) : ∃ z : ℕ, x = z ∧ m + z = q := by
  induction x using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.add_bot] at h
    exact WithBot.bot_ne_coe h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, add_top, ← WithBot.coe_natCast,
        WithBot.coe_inj] at h
      exact ENat.top_ne_natCast q h
    | coe z =>
      refine ⟨z, rfl, ?_⟩
      exact_mod_cast h

private theorem logSpecialStep_spst1_natDim (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ k : ℕ, ringKrullDim R = k := by
  have h1 : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  have h2 : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h2
  have : a ≠ ⊤ := by rintro rfl; exact h1 ha.symm
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 this
  exact ⟨k, ha.symm⟩

private theorem logSpecialStep_spst1_dimQuot {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (I : Ideal A) (hI : I ≠ ⊤) (c : WithBot ℕ∞)
    (h : ∀ w ∈ I.minimalPrimes, ringKrullDim (A ⧸ w) = c) : ringKrullDim (A ⧸ I) = c := by
  obtain ⟨w, hw, hle⟩ := Excellent.unmixedAux_exists_minimalPrime_dim I hI
  refine le_antisymm (hle.trans (h w hw).le) ?_
  rw [← h w hw]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hw.1.2)
    (Ideal.Quotient.factor_surjective hw.1.2)

private theorem logSpecialStep_spst1_dimComap {A A' : Type*} [CommRing A] [CommRing A']
    (f : A →+* A') (hf : Function.Surjective f) (P : Ideal A') :
    ringKrullDim (A ⧸ P.comap f) = ringKrullDim (A' ⧸ P) := by
  have hk : RingHom.ker ((Ideal.Quotient.mk P).comp f) = P.comap f := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hf)))

private theorem logSpecialStep_spst1_height {T : Type*} [CommRing T] [IsLocalRing T]
    [IsNoetherianRing T] [IsDomain (AdicCompletion (maximalIdeal T) T)]
    (hcat : IsCatenaryRing (AdicCompletion (maximalIdeal T) T)) (b : Ideal T) (h : ℕ∞)
    (hb : ∀ M ∈ b.minimalPrimes, M.height = h)
    (W : Ideal (AdicCompletion (maximalIdeal T) T))
    (hW : W ∈ (b.map (algebraMap T (AdicCompletion (maximalIdeal T) T))).minimalPrimes) :
    (h : WithBot ℕ∞) + ringKrullDim (AdicCompletion (maximalIdeal T) T ⧸ W) =
      ringKrullDim T := by
  have : IsNoetherianRing (AdicCompletion (maximalIdeal T) T) :=
    Excellent.completionFacts_isNoetherianRing T
  have hWp : W.IsPrime := hW.1.1
  set M := W.comap (algebraMap T (AdicCompletion (maximalIdeal T) T)) with hMdef
  have hMp : M.IsPrime := Ideal.comap_isPrime _ _
  have hlo : W.LiesOver M := ⟨rfl⟩
  have hbM : b ≤ M := Ideal.map_le_iff_le_comap.1 hW.1.2
  have hMmin : M ∈ b.minimalPrimes := by
    refine ⟨⟨hMp, hbM⟩, fun M₀ hM₀ hle => ?_⟩
    have := hM₀.1
    obtain ⟨P, hPW, hPp, hPlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := M₀) (q := M) W hle
    have hov : M₀ = P.comap (algebraMap T (AdicCompletion (maximalIdeal T) T)) := hPlo.over
    have hbP : b.map (algebraMap T (AdicCompletion (maximalIdeal T) T)) ≤ P := by
      rw [Ideal.map_le_iff_le_comap, ← hov]
      exact hM₀.2
    have hWP : W ≤ P := hW.2 ⟨hPp, hbP⟩ hPW
    rw [hov]
    exact Ideal.comap_mono hWP
  have hWmin : W ∈ (M.map (algebraMap T (AdicCompletion (maximalIdeal T) T))).minimalPrimes := by
    refine ⟨⟨hWp, Ideal.map_le_iff_le_comap.2 le_rfl⟩, fun W' hW' hle => hW.2 ⟨hW'.1, ?_⟩ hle⟩
    exact (Ideal.map_mono hbM).trans hW'.2
  have hq : (W.map (Ideal.Quotient.mk
      (M.map (algebraMap T (AdicCompletion (maximalIdeal T) T))))).height = 0 := by
    rw [Ideal.minimalPrimes_eq_comap] at hWmin
    obtain ⟨q, hq, hqW⟩ := hWmin
    have := hq.1.1
    rw [← hqW, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.height_eq_zero_iff.2 hq
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown M W
  rw [hq, add_zero, hb M hMmin] at h1
  have h2 := logBasicMu_height_add_ringKrullDim hcat W
  rw [Excellent.completionFacts_ringKrullDim, h1] at h2
  exact h2

private theorem logSpecialStep_spst1_annihilate {A : Type*} [CommRing A] [IsReduced A]
    {r : Ideal A} (hr : r ∈ minimalPrimes A) {a : A} (ha : a ∈ r) : ∃ t ∉ r, t * a = 0 := by
  have hrp : r.IsPrime := hr.1.1
  have hle : r.map (algebraMap A (Localization.AtPrime r)) ≤
      ((⊥ : Ideal A).map (algebraMap A (Localization.AtPrime r))).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq', hq⟩
    obtain ⟨h₁, h₂⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime _ r) ⟨q, hq⟩).2
    rw [Ideal.map_le_iff_le_comap] at hq' ⊢
    exact hr.2 ⟨h₁, hq'⟩ h₂
  obtain ⟨n, hn⟩ := hle (Ideal.mem_map_of_mem _ ha)
  rw [Ideal.map_bot, Ideal.mem_bot, ← map_pow] at hn
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff r.primeCompl _ (a ^ n)).1 hn
  refine ⟨m, m.2, ?_⟩
  apply IsReduced.eq_zero
  refine ⟨n + 1, ?_⟩
  have : ((m : A) * a) ^ (n + 1) = (m : A) ^ n * a * ((m : A) * a ^ n) := by ring
  rw [this, hm, mul_zero]

private theorem logSpecialStep_spst1_key [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀)
    (y : Ideal D) [y.IsPrime] (dy : ℕ) (hdy : ringKrullDim (D ⧸ y) = dy) (a : Ideal D) (c : ℕ)
    (hay : a ≤ y) (hc : ∀ M ∈ a.minimalPrimes, ringKrullDim (D ⧸ M) = c)
    (P : Ideal (logCompletion (Localization.AtPrime y)))
    (hP : P ∈ (a.map (algebraMap D (logCompletion (Localization.AtPrime y)))).minimalPrimes) :
    ringKrullDim (logCompletion (Localization.AtPrime y) ⧸ P) + dy = c := by
  classical
  have := hD.isAdicComplete
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
  have : CharP (ResidueField D) (ringChar (ResidueField D)) := ringChar.charP _
  obtain ⟨C, _, k, ψ, hC, hψ, -⟩ := cohenStructure_exists_surjective (ringChar (ResidueField D)) D
  have : IsNoetherianRing (MvPowerSeries (Fin k) C) := regularMixed_isNoetherianRing hC k
  have : IsRegularRing (MvPowerSeries (Fin k) C) := regularMixed_isRegularRing hC k
  have hQp : (y.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have : IsRegularLocalRing (Localization.AtPrime (y.comap ψ)) :=
    IsRegularRing.isRegularLocalRing_localization (y.comap ψ)
  have : IsNoetherianRing (Localization.AtPrime (y.comap ψ)) :=
    IsLocalization.isNoetherianRing (y.comap ψ).primeCompl _ inferInstance
  have : IsNoetherianRing (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
      (Localization.AtPrime (y.comap ψ))) := Excellent.completionFacts_isNoetherianRing _
  have : IsRegularLocalRing (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
      (Localization.AtPrime (y.comap ψ))) :=
    (Excellent.completionFacts_isRegularLocalRing_iff _).2 inferInstance
  have : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
      (Localization.AtPrime (y.comap ψ))) := IsRegularLocalRing.isDomain _
  have hcat := completeCatenary_isUniversallyCatenaryRing
    (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
      (Localization.AtPrime (y.comap ψ)))
    (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
      (Localization.AtPrime (y.comap ψ)))
  obtain ⟨L, hL⟩ := formalFibreTransfer_equiv ψ hψ y (RingHom.ker ψ) le_rfl
  have hk0 : ((RingHom.ker ψ).map ψ).map (algebraMap D (Localization.AtPrime y)) = ⊥ := by
    rw [(Ideal.map_eq_bot_iff_le_ker ψ).2 le_rfl, Ideal.map_bot]
  let f₀ : Localization.AtPrime (y.comap ψ) →+* Localization.AtPrime y :=
    (RingEquiv.quotientBot _).toRingHom.comp ((Ideal.quotEquivOfEq hk0).toRingHom.comp
      (L.toRingHom.comp (Ideal.Quotient.mk _)))
  have hf₀ : Function.Surjective f₀ :=
    (RingEquiv.quotientBot _).surjective.comp ((Ideal.quotEquivOfEq hk0).surjective.comp
      (L.surjective.comp Ideal.Quotient.mk_surjective))
  have hf₀s : ∀ x, f₀ (algebraMap _ (Localization.AtPrime (y.comap ψ)) x) =
      algebraMap D (Localization.AtPrime y) (ψ x) := by
    intro x
    simp only [f₀, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hL, Ideal.quotEquivOfEq_mk, RingEquiv.quotientBot_mk]
  have hkf₀ : RingHom.ker f₀ =
      (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (y.comap ψ))) := by
    ext x
    simp only [f₀, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, map_eq_zero_iff _ (RingEquiv.injective _),
      Ideal.Quotient.eq_zero_iff_mem]
  have hmax : (maximalIdeal (Localization.AtPrime (y.comap ψ))).map f₀ =
      maximalIdeal (Localization.AtPrime y) :=
    map_maximalIdeal_of_surjective f₀ hf₀
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv f₀ hf₀ _ _ hmax
  let g := E.toRingHom.comp (Ideal.Quotient.mk _)
  have hg : Function.Surjective g := E.surjective.comp Ideal.Quotient.mk_surjective
  let αS := (algebraMap (Localization.AtPrime (y.comap ψ))
      (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
        (Localization.AtPrime (y.comap ψ)))).comp
      (algebraMap (MvPowerSeries (Fin k) C) (Localization.AtPrime (y.comap ψ)))
  have hgα : g.comp αS =
      (algebraMap D (logCompletion (Localization.AtPrime y))).comp ψ := by
    refine RingHom.ext fun x => ?_
    simp only [g, αS, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hE, hf₀s]
    exact (IsScalarTower.algebraMap_apply D (Localization.AtPrime y)
      (logCompletion (Localization.AtPrime y)) (ψ x)).symm
  have hkg : RingHom.ker g = (RingHom.ker ψ).map αS := by
    ext x
    simp only [g, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, map_eq_zero_iff _ (RingEquiv.injective _),
      Ideal.Quotient.eq_zero_iff_mem, hkf₀, Ideal.map_map]
    exact Iff.rfl
  have hker : RingHom.ker ψ ≤ a.comap ψ := by
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker.1 hx]
    exact a.zero_mem
  have hcomap : (a.map (algebraMap D (logCompletion (Localization.AtPrime y)))).comap g =
      (a.comap ψ).map αS := by
    have h1 : ((a.comap ψ).map αS).map g =
        a.map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
      rw [Ideal.map_map, hgα, ← Ideal.map_map, Ideal.map_comap_of_surjective ψ hψ]
    rw [← h1, Ideal.comap_map_of_surjective g hg, ← RingHom.ker_eq_comap_bot, hkg]
    exact sup_eq_left.2 (Ideal.map_mono hker)
  have hW := Ideal.minimalPrimes_comap_of_surjective hg hP
  rw [hcomap] at hW
  have hb : ((a.comap ψ).map (algebraMap (MvPowerSeries (Fin k) C)
      (Localization.AtPrime (y.comap ψ)))).map (algebraMap (Localization.AtPrime (y.comap ψ))
        (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
          (Localization.AtPrime (y.comap ψ)))) = (a.comap ψ).map αS := Ideal.map_map _ _
  rw [← hb] at hW
  have hmin : ∀ M ∈ ((a.comap ψ).map (algebraMap (MvPowerSeries (Fin k) C)
      (Localization.AtPrime (y.comap ψ)))).minimalPrimes, M.height = ((k + 1 - c : ℕ) : ℕ∞) := by
    intro M hM
    have hMp : M.IsPrime := hM.1.1
    have hM'p : (M.comap (algebraMap (MvPowerSeries (Fin k) C)
        (Localization.AtPrime (y.comap ψ)))).IsPrime := Ideal.comap_isPrime _ _
    have hM'Q : M.comap (algebraMap (MvPowerSeries (Fin k) C)
        (Localization.AtPrime (y.comap ψ))) ≤ y.comap ψ := by
      intro x hx
      by_contra hxQ
      exact hMp.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (IsLocalization.map_units (Localization.AtPrime (y.comap ψ))
          (⟨x, hxQ⟩ : (y.comap ψ).primeCompl)))
    have hM'min : M.comap (algebraMap (MvPowerSeries (Fin k) C)
        (Localization.AtPrime (y.comap ψ))) ∈ (a.comap ψ).minimalPrimes := by
      refine ⟨⟨hM'p, Ideal.map_le_iff_le_comap.1 hM.1.2⟩, fun P₀ hP₀ hle => ?_⟩
      have hP₀p := hP₀.1
      have hdis : Disjoint ((y.comap ψ).primeCompl : Set (MvPowerSeries (Fin k) C))
          (P₀ : Set (MvPowerSeries (Fin k) C)) := by
        rw [Set.disjoint_left]
        intro x hx hxP
        exact hx (hM'Q (hle hxP))
      have hP₀m : (P₀.map (algebraMap (MvPowerSeries (Fin k) C)
          (Localization.AtPrime (y.comap ψ)))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint _ _ P₀ hP₀p hdis
      have hcm : (P₀.map (algebraMap (MvPowerSeries (Fin k) C)
          (Localization.AtPrime (y.comap ψ)))).comap (algebraMap (MvPowerSeries (Fin k) C)
            (Localization.AtPrime (y.comap ψ))) = P₀ :=
        IsLocalization.under_map_of_isPrime_disjoint _ _ hP₀p hdis
      have hMP : M ≤ P₀.map (algebraMap (MvPowerSeries (Fin k) C)
          (Localization.AtPrime (y.comap ψ))) :=
        hM.2 ⟨hP₀m, Ideal.map_mono hP₀.2⟩
          ((Ideal.map_mono hle).trans Ideal.map_comap_le)
      rw [← hcm]
      exact Ideal.comap_mono hMP
    have hmD := Ideal.minimalPrimes_map_of_surjective hψ (a.comap ψ)
    rw [Ideal.map_comap_of_surjective ψ hψ, sup_eq_left.2 hker] at hmD
    have hMD : (M.comap (algebraMap (MvPowerSeries (Fin k) C)
        (Localization.AtPrime (y.comap ψ)))).map ψ ∈ a.minimalPrimes := by
      rw [hmD]
      exact ⟨_, hM'min, rfl⟩
    have hcm2 : ((M.comap (algebraMap (MvPowerSeries (Fin k) C)
        (Localization.AtPrime (y.comap ψ)))).map ψ).comap ψ =
          M.comap (algebraMap (MvPowerSeries (Fin k) C) (Localization.AtPrime (y.comap ψ))) := by
      rw [Ideal.comap_map_of_surjective ψ hψ, ← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.2 (hker.trans hM'min.1.2)
    have hdimM := logSpecialStep_spst1_dimComap ψ hψ ((M.comap (algebraMap
      (MvPowerSeries (Fin k) C) (Localization.AtPrime (y.comap ψ)))).map ψ)
    rw [hcm2, hc _ hMD] at hdimM
    have hF := regularMixed_height_add_ringKrullDim hC k (M.comap (algebraMap
      (MvPowerSeries (Fin k) C) (Localization.AtPrime (y.comap ψ))))
    rw [hdimM] at hF
    obtain ⟨m, hm, hmc⟩ := logSpecialStep_spst1_natOf hF
    have hh := IsLocalization.height_under (y.comap ψ).primeCompl M
    rw [← hh]
    change (M.comap (algebraMap (MvPowerSeries (Fin k) C)
      (Localization.AtPrime (y.comap ψ)))).height = _
    rw [hm]
    congr 1
    omega
  have hH := logSpecialStep_spst1_height hcat _ _ hmin _ hW
  have hdT := IsLocalization.AtPrime.ringKrullDim_eq_height (y.comap ψ)
    (Localization.AtPrime (y.comap ψ))
  have hFQ := regularMixed_height_add_ringKrullDim hC k (y.comap ψ)
  rw [logSpecialStep_spst1_dimComap ψ hψ y, hdy] at hFQ
  obtain ⟨q, hq, hqd⟩ := logSpecialStep_spst1_natOf hFQ
  rw [hdT, hq] at hH
  have hH' : (((k + 1 - c : ℕ)) : WithBot ℕ∞) +
      ringKrullDim (AdicCompletion (maximalIdeal (Localization.AtPrime (y.comap ψ)))
        (Localization.AtPrime (y.comap ψ)) ⧸ P.comap g) = (q : WithBot ℕ∞) := by
    exact_mod_cast hH
  obtain ⟨z, hz, hzq⟩ := logSpecialStep_spst1_arith hH'
  have hck : c ≤ k + 1 := by
    obtain ⟨M₀, hM₀, -⟩ := Ideal.exists_minimalPrimes_le (J := y) hay
    have h1 := hc M₀ hM₀
    have h2 : ringKrullDim (D ⧸ M₀) ≤ ringKrullDim (MvPowerSeries (Fin k) C) :=
      ringKrullDim_le_of_surjective ((Ideal.Quotient.mk M₀).comp ψ)
        (Ideal.Quotient.mk_surjective.comp hψ)
    rw [h1, regularMixed_ringKrullDim hC k] at h2
    exact_mod_cast h2
  rw [← logSpecialStep_spst1_dimComap g hg P, hz]
  have hfin : z + dy = c := by omega
  exact_mod_cast hfin

private theorem logSpecialStep_spst1_sub {x : WithBot ℕ∞} {d c : ℕ}
    (h : x + (d : WithBot ℕ∞) = (c : WithBot ℕ∞)) : x = ((c - d : ℕ) : WithBot ℕ∞) ∧ d ≤ c := by
  induction x using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.bot_add] at h
    exact WithBot.bot_ne_coe h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add, ← WithBot.coe_natCast,
        WithBot.coe_inj] at h
      exact ENat.top_ne_natCast c h
    | coe z =>
      have hz : z + d = c := by exact_mod_cast h
      refine ⟨?_, by omega⟩
      have : z = c - d := by omega
      rw [this]
      rfl

private theorem logSpecialStep_spst1_mem_max [IsNoetherianRing D] (y : Ideal D) [y.IsPrime]
    {x : D} (hx : x ∈ y) :
    algebraMap D (logCompletion (Localization.AtPrime y)) x ∈
      maximalIdeal (logCompletion (Localization.AtPrime y)) := by
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  rw [IsScalarTower.algebraMap_apply D (Localization.AtPrime y), AdicCompletion.maximalIdeal_eq_map]
  exact Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ y x).2 hx)

private theorem logSpecialStep_spst1_dimTotal [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀)
    (y : Ideal D) [y.IsPrime] (n dy : ℕ) (hn : ∀ P ∈ minimalPrimes D, ringKrullDim (D ⧸ P) = n)
    (hdy : ringKrullDim (D ⧸ y) = dy) :
    (∀ P ∈ minimalPrimes (logCompletion (Localization.AtPrime y)),
      ringKrullDim (logCompletion (Localization.AtPrime y) ⧸ P) = ((n - dy : ℕ) : WithBot ℕ∞)) ∧
    ringKrullDim (logCompletion (Localization.AtPrime y)) = ((n - dy : ℕ) : WithBot ℕ∞) ∧
    dy ≤ n := by
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have : IsNoetherianRing (logCompletion (Localization.AtPrime y)) :=
    Excellent.completionFacts_isNoetherianRing _
  have hkey : ∀ P ∈ minimalPrimes (logCompletion (Localization.AtPrime y)),
      ringKrullDim (logCompletion (Localization.AtPrime y) ⧸ P) = ((n - dy : ℕ) : WithBot ℕ∞) ∧
        dy ≤ n := by
    intro P hP
    refine logSpecialStep_spst1_sub (logSpecialStep_spst1_key hD y dy hdy ⊥ n bot_le
      (fun M hM => hn M hM) P ?_)
    rw [Ideal.map_bot]
    exact hP
  have hne : (⊥ : Ideal (logCompletion (Localization.AtPrime y))) ≠ ⊤ := bot_ne_top
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal
    (logCompletion (Localization.AtPrime y)))) (J := maximalIdeal _) bot_le
  refine ⟨fun P hP => (hkey P hP).1, ?_, (hkey P₀ hP₀).2⟩
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)]
  exact logSpecialStep_spst1_dimQuot _ hne _ (fun P hP => (hkey P hP).1)

theorem logSpecialStep_isReduced [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] : IsReduced (logCompletion (Localization.AtPrime y)) := by
  classical
  have := hD.isAdicComplete
  have := hD.isReduced
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have : IsReduced (Localization.AtPrime y) := inferInstance
  have : IsNoetherianRing (logCompletion (Localization.AtPrime y)) :=
    Excellent.completionFacts_isNoetherianRing _
  refine ⟨fun z hz => ?_⟩
  by_contra hz0
  obtain ⟨Y, hY, hzY⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    (logCompletion (Localization.AtPrime y)) z hz0
  have hYp : Y.IsPrime := hY.isPrime
  obtain ⟨-, w, hw⟩ := hY
  have hzd : ∀ a ∈ Y, ∃ n : ℕ, a ^ n * w = 0 := by
    intro a ha
    rw [hw] at ha
    obtain ⟨n, hn⟩ := ha
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at hn
    exact ⟨n, hn⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply hYp.ne_top
    rw [hw, Ideal.radical_eq_top, eq_top_iff]
    intro a _
    rw [Submodule.mem_colon_singleton, smul_zero]
    exact Submodule.zero_mem _
  have hsub : (Y.comap (algebraMap (Localization.AtPrime y)
      (logCompletion (Localization.AtPrime y))) : Set (Localization.AtPrime y)) ⊆
        ⋃ P ∈ minimalPrimes (Localization.AtPrime y), ((id P : Ideal _) : Set _) := by
    intro t ht
    by_contra hnot
    simp only [Set.mem_iUnion, SetLike.mem_coe, id, not_exists, exists_prop, not_and] at hnot
    have hnzd : t ∈ nonZeroDivisors (Localization.AtPrime y) := by
      rw [mem_nonZeroDivisors_iff_right]
      intro u hu
      have hmem : u ∈ sInf (minimalPrimes (Localization.AtPrime y)) := by
        rw [Ideal.mem_sInf]
        intro P hP
        have hPp : P.IsPrime := hP.1.1
        exact (hPp.mem_or_mem (hu ▸ P.zero_mem)).resolve_right (fun h => hnot P hP h)
      rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
      obtain ⟨n, hn⟩ := hmem
      rw [Submodule.mem_bot] at hn
      exact IsReduced.eq_zero u ⟨n, hn⟩
    obtain ⟨n, hn⟩ := hzd _ ht
    have hreg : IsSMulRegular (logCompletion (Localization.AtPrime y)) (t ^ n) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem hnzd n)
    apply hw0
    apply hreg
    show t ^ n • w = t ^ n • 0
    rw [smul_zero, Algebra.smul_def, map_pow]
    exact hn
  obtain ⟨P, hP, hrP⟩ := (Ideal.subset_union_prime_finite
    (minimalPrimes.finite_of_isNoetherianRing (Localization.AtPrime y)) (f := id) ⊥ ⊥
    (fun P hP _ _ => hP.1.1)).1 hsub
  have hr'p : (Y.comap (algebraMap (Localization.AtPrime y)
      (logCompletion (Localization.AtPrime y)))).IsPrime := Ideal.comap_isPrime _ _
  have hr'min : Y.comap (algebraMap (Localization.AtPrime y)
      (logCompletion (Localization.AtPrime y))) ∈ minimalPrimes (Localization.AtPrime y) := by
    have h := le_antisymm hrP (hP.2 ⟨hr'p, bot_le⟩ hrP)
    rw [h]
    exact hP
  have hfib := gRingMixed_completedFibre_complete (C := D) (E := D) y Y
  have hbot : (Y.comap (algebraMap D (logCompletion (Localization.AtPrime y)))).map
      (algebraMap D (Localization.AtPrime Y)) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    rw [RingHom.mem_ker]
    have ha' : algebraMap D (Localization.AtPrime y) a ∈ Y.comap (algebraMap
        (Localization.AtPrime y) (logCompletion (Localization.AtPrime y))) := by
      rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact ha
    obtain ⟨t, htr, hta⟩ := logSpecialStep_spst1_annihilate hr'min ha'
    have hu : IsUnit (algebraMap (logCompletion (Localization.AtPrime y))
        (Localization.AtPrime Y) (algebraMap (Localization.AtPrime y)
          (logCompletion (Localization.AtPrime y)) t)) :=
      IsLocalization.map_units (Localization.AtPrime Y) (⟨_, htr⟩ : Y.primeCompl)
    have h0 : algebraMap (logCompletion (Localization.AtPrime y)) (Localization.AtPrime Y)
        (algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) t) *
          algebraMap D (Localization.AtPrime Y) a = 0 := by
      rw [IsScalarTower.algebraMap_apply D (logCompletion (Localization.AtPrime y))
        (Localization.AtPrime Y), IsScalarTower.algebraMap_apply D (Localization.AtPrime y)
          (logCompletion (Localization.AtPrime y)), ← map_mul, ← map_mul, hta, map_zero,
          map_zero]
    exact (hu.mul_right_eq_zero).1 h0
  have hreg0 : IsRegularLocalRing (Localization.AtPrime Y ⧸ (⊥ : Ideal (Localization.AtPrime Y))) :=
    hbot ▸ hfib
  have hregY : IsRegularLocalRing (Localization.AtPrime Y) :=
    IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _)
  have : IsDomain (Localization.AtPrime Y) := IsRegularLocalRing.isDomain _
  obtain ⟨n, hn⟩ := hz
  have hz1 : algebraMap (logCompletion (Localization.AtPrime y)) (Localization.AtPrime Y) z = 0 :=
    IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff Y.primeCompl _ z).1 hz1
  apply m.2
  apply hzY
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  exact hm

theorem logSpecialStep_equidim [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] : ∀ P ∈ minimalPrimes (logCompletion (Localization.AtPrime y)),
      ringKrullDim (logCompletion (Localization.AtPrime y) ⧸ P) =
        ringKrullDim (logCompletion (Localization.AtPrime y)) := by
  obtain ⟨n, -, -, hmin⟩ := hD.equidimensional
  have : Nontrivial (D ⧸ y) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have : IsLocalRing (D ⧸ y) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk y) Ideal.Quotient.mk_surjective
  obtain ⟨dy, hdy⟩ := logSpecialStep_spst1_natDim (D ⧸ y)
  obtain ⟨h1, h2, -⟩ := logSpecialStep_spst1_dimTotal hD y n dy hmin hdy
  intro P hP
  rw [h1 P hP, h2]

theorem logSpecialStep_dimQuotient [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] :
    ringKrullDim (logCompletion (Localization.AtPrime y) ⧸
        Ideal.span (Set.range (logSubFamily e y))) + ((logSupportIn e y).card : WithBot ℕ∞) =
      ringKrullDim (logCompletion (Localization.AtPrime y)) := by
  classical
  obtain ⟨n, -, hn, hmin⟩ := hD.equidimensional
  have : Nontrivial (D ⧸ y) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have : IsLocalRing (D ⧸ y) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk y) Ideal.Quotient.mk_surjective
  obtain ⟨dy, hdy⟩ := logSpecialStep_spst1_natDim (D ⧸ y)
  obtain ⟨-, h2, -⟩ := logSpecialStep_spst1_dimTotal hD y n dy hmin hdy
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have : IsNoetherianRing (logCompletion (Localization.AtPrime y)) :=
    Excellent.completionFacts_isNoetherianRing _
  set J := logSupportIn e y with hJ
  have hay : Ideal.span (e '' (J : Set (Fin s))) ≤ y := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.1 hj).2
  have hc : ∀ M ∈ (Ideal.span (e '' (J : Set (Fin s)))).minimalPrimes,
      ringKrullDim (D ⧸ M) = ((n - J.card : ℕ) : WithBot ℕ∞) ∧ J.card ≤ n := by
    intro M hM
    have h := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hM
    rw [hn] at h
    exact logSpecialStep_spst1_sub h
  obtain ⟨M₀, hM₀, -⟩ := Ideal.exists_minimalPrimes_le hay
  have hJn := (hc M₀ hM₀).2
  have hrange : Ideal.span (Set.range (logSubFamily e y)) =
      (Ideal.span (e '' (J : Set (Fin s)))).map
        (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Finset.range_orderEmbOfFin J rfl, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hle : (Ideal.span (e '' (J : Set (Fin s)))).map
      (algebraMap D (logCompletion (Localization.AtPrime y))) ≤
        maximalIdeal (logCompletion (Localization.AtPrime y)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact logSpecialStep_spst1_mem_max y (hay hx)
  have hne := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle
  have hkey : ∀ P ∈ ((Ideal.span (e '' (J : Set (Fin s)))).map
      (algebraMap D (logCompletion (Localization.AtPrime y)))).minimalPrimes,
      ringKrullDim (logCompletion (Localization.AtPrime y) ⧸ P) =
        ((n - J.card - dy : ℕ) : WithBot ℕ∞) ∧ dy ≤ n - J.card := fun P hP =>
    logSpecialStep_spst1_sub (logSpecialStep_spst1_key hD y dy hdy _ (n - J.card) hay
      (fun M hM => (hc M hM).1) P hP)
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hdyn := (hkey P₀ hP₀).2
  rw [hrange, logSpecialStep_spst1_dimQuot _ hne _ (fun P hP => (hkey P hP).1), h2]
  have h3 : n - J.card - dy + J.card = n - dy := by omega
  exact_mod_cast h3

private theorem logSpecial_residueEquiv (O : Type u) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] : Nonempty (ResidueField O ≃+* ResidueField (logCompletion O)) := by
  have hL := LocalInvariant.isLocalCompletion_adicCompletion O
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hL
  refine ⟨RingEquiv.ofBijective (ResidueField.map (algebraMap O (logCompletion O)))
    ⟨RingHom.injective _, fun c => ?_⟩⟩
  obtain ⟨a, ha⟩ := LocalInvariant.baseChange_residue_surjective_of_isLocalCompletion hL c
  exact ⟨residue O a, by rw [ResidueField.map_residue]; exact ha⟩

theorem logSpecial_isLogGerm [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) :
    IsLogGerm (logCompletion (Localization.AtPrime y)) (logSubFamily e y) p₀ N₀ := by
  classical
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have : IsNoetherianRing (logCompletion (Localization.AtPrime y)) :=
    Excellent.completionFacts_isNoetherianRing (Localization.AtPrime y)
  have hL := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y)
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hL
  obtain ⟨φ⟩ := logSpecial_residueEquiv (Localization.AtPrime y)
  have hp : (ringChar (ResidueField D)).Prime := hD.prime_residueChar
  have hpy : ((ringChar (ResidueField D) : ℕ) : D) ∈ y := by
    obtain ⟨j, hj⟩ := hJ
    rcases hD.vertical with h0 | ⟨-, hpe⟩
    · rw [h0]; exact zero_mem _
    · exact (Ideal.span_singleton_le_iff_mem y).mpr hj (hpe j)
  have hcharAy : ringChar (ResidueField (Localization.AtPrime y)) = ringChar (ResidueField D) := by
    have h0 : ((ringChar (ResidueField D) : ℕ) : ResidueField (Localization.AtPrime y)) = 0 := by
      rw [← map_natCast (residue (Localization.AtPrime y)), residue_eq_zero_iff,
        ← map_natCast (algebraMap D (Localization.AtPrime y))]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y _).mpr hpy
    rcases hp.eq_one_or_self_of_dvd _ (ringChar.dvd h0) with h1 | h1
    · exact absurd h1 CharP.ringChar_ne_one
    · exact h1
  have hchar : ringChar (ResidueField (logCompletion (Localization.AtPrime y))) =
      ringChar (ResidueField D) := by
    have : CharP (ResidueField (Localization.AtPrime y)) (ringChar (ResidueField D)) :=
      hcharAy ▸ ringChar.charP _
    have : CharP (ResidueField (logCompletion (Localization.AtPrime y)))
        (ringChar (ResidueField D)) :=
      charP_of_injective_ringHom (f := φ.toRingHom) φ.injective _
    exact ringChar.eq _ _
  have hinf : Infinite (D ⧸ y) := by
    by_cases hmax : y.IsMaximal
    · have hym : y = maximalIdeal D := IsLocalRing.eq_maximalIdeal hmax
      have := hD.infinite_residueField
      rw [hym]
      exact this
    · by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hmax (Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (D ⧸ y)))
  have hcomap : (maximalIdeal (Localization.AtPrime y)).comap
      (algebraMap D (Localization.AtPrime y)) = y :=
    IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime y) y
  have hinfAy : Infinite (ResidueField (Localization.AtPrime y)) :=
    Infinite.of_injective
      (Ideal.quotientMap (maximalIdeal (Localization.AtPrime y))
        (algebraMap D (Localization.AtPrime y)) hcomap.ge)
      (Ideal.quotientMap_injective' hcomap.le)
  have hmem : ∀ k, e ((logSupportIn e y).orderEmbOfFin rfl k) ∈ y := fun k => by
    have := (logSupportIn e y).orderEmbOfFin_mem rfl k
    simpa [logSupportIn] using this
  refine ⟨inferInstance, hL.isAdicComplete, logSpecialStep_isReduced hD y,
    Infinite.of_injective φ φ.injective, ?_, ?_, ?_, ?_, fun k => ?_,
    logSpecialStep_dimQuotient hD y⟩
  · obtain ⟨n, hn⟩ := Excellent.unmixed_exists_nat_dim (logCompletion (Localization.AtPrime y))
    obtain ⟨n₀, hn₀, hdimD, -⟩ := hD.equidimensional
    refine ⟨n, ?_, hn, fun P hP => by rw [logSpecialStep_equidim hD y P hP, hn]⟩
    have h1 : ringKrullDim (logCompletion (Localization.AtPrime y)) =
        ringKrullDim (Localization.AtPrime y) :=
      Excellent.completionFacts_ringKrullDim (Localization.AtPrime y)
    have h2 : ringKrullDim (Localization.AtPrime y) = y.height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y)
    have h3 : (y.height : WithBot ℕ∞) ≤ ringKrullDim D := Ideal.height_le_ringKrullDim_of_isPrime
    rw [← h2, ← h1, hn, hdimD] at h3
    have : n ≤ n₀ := by exact_mod_cast h3
    omega
  · rw [hchar]; exact hp
  · rw [hchar]; exact hD.le_residueChar
  · rw [hchar]
    by_cases h0 : ((ringChar (ResidueField D) : ℕ) : D) = 0
    · left
      rw [← map_natCast (algebraMap D (logCompletion (Localization.AtPrime y))), h0, map_zero]
    · right
      obtain ⟨-, hpe⟩ := hD.vertical.resolve_left h0
      obtain ⟨j, hj⟩ := hJ
      refine ⟨Finset.card_pos.mpr ⟨j, by simp [logSupportIn, hj]⟩, fun k => ?_⟩
      have := Ideal.mem_map_of_mem (algebraMap D (logCompletion (Localization.AtPrime y)))
        (hpe ((logSupportIn e y).orderEmbOfFin rfl k))
      rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  · show algebraMap D (logCompletion (Localization.AtPrime y)) _ ∈ _
    rw [IsScalarTower.algebraMap_apply D (Localization.AtPrime y)
      (logCompletion (Localization.AtPrime y))]
    exact map_nonunit (algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)))
      _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ y _).mpr (hmem k))

end SpecialBase

private theorem logTransfer_card_le {σ ι k : Type*} [Fintype σ] [Fintype ι] [Field k]
    (f : ι → MvPowerSeries σ k)
    (hf : maximalIdeal (MvPowerSeries σ k) = Ideal.span (Set.range f)) :
    Fintype.card σ ≤ Fintype.card ι := by
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R := MvPowerSeries σ k)
  rw [ringKrullDim_mvPowerSeries, hf] at h1
  have h2 : (Ideal.span (Set.range f)).spanFinrank ≤ (Set.range f).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)
  have h3 : (Set.range f).ncard ≤ Fintype.card ι := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have h4 : Fintype.card σ ≤ (Ideal.span (Set.range f)).spanFinrank := by exact_mod_cast h1
  omega

theorem logTransfer_vars {p N : ℕ} [Fact p.Prime] [NeZero N] {σ τ ι : Type*} [Fintype σ]
    [Fintype τ] [Finite ι] {κ κ' : Type u} [Field κ] [Field κ'] [CharP κ p] [CharP κ' p]
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N)
    (F : MonicSystem (MvPowerSeries σ κ) ι) (Z : Set σ)
    (θ : MvPowerSeries σ κ →+* MvPowerSeries τ κ')
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ')
      (Ideal.span (MvPowerSeries.X '' Z)) θ) :
    F.inv g ≤ (F.map θ).inv g := by
  classical
  let C : Centre σ κ := Centre.standard (Z.indicator 1)
    (fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) s)
  have hCplus : ∀ s, s ∈ C.plusIndices ↔ s ∈ Z := fun s => by
    simp only [C, Centre.plusIndices, Centre.standard, Set.indicator_apply]
    by_cases h : s ∈ Z <;> simp [h]
  have hCideal : C.plusIdeal = Ideal.span (MvPowerSeries.X '' Z) := by
    simp only [Centre.plusIdeal, C, Centre.standard]
    congr 1
    ext f
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, (hCplus s).1 hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, (hCplus s).2 hs, rfl⟩
  have : (Ideal.span (MvPowerSeries.X '' Z : Set (MvPowerSeries σ κ))).IsPrime := by
    rw [← hθ.1, seriesMaximalIdeal_eq]
    exact Ideal.comap_isPrime _ _
  obtain ⟨K, _, _, χ, hχY, hχmem, hχinv⟩ := LocalInvariant.plusChain_exists g hg C hσ
  rw [hCideal] at hχmem
  obtain ⟨β, hβθ, hβloc⟩ := LocalInvariant.primeCompletion_lift hθ χ
    (fun a ha => by rw [← seriesMaximalIdeal_eq]; exact (hχmem a).mp ha)
    (fun a ha => by
      by_contra h
      exact ha ((hχmem a).mpr (by
        rw [seriesMaximalIdeal_eq]; exact (IsLocalRing.mem_maximalIdeal _).mpr h)))
  have := hβloc
  have hmapθ := LocalInvariant.primeCompletion_map_eq hθ
  have hspanτ : maximalIdeal (MvPowerSeries τ κ') =
      Ideal.span (Set.range fun s : C.plusIndices => θ (MvPowerSeries.X (s : σ))) := by
    rw [← seriesMaximalIdeal_eq, ← hmapθ, Ideal.map_span]
    congr 1
    ext f
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨⟨s, (hCplus s).2 hs⟩, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨MvPowerSeries.X (s : σ), ⟨s, (hCplus s).1 s.2, rfl⟩, rfl⟩
  have hβMvPowerSeries.X : ∀ s : C.plusIndices, β (θ (MvPowerSeries.X (s : σ))) = MvPowerSeries.X s := fun s => by
    rw [← RingHom.comp_apply, hβθ]
    exact hχY s
  have hspanZ : maximalIdeal (MvPowerSeries C.plusIndices K) =
      Ideal.span (Set.range fun t : τ => β (MvPowerSeries.X t)) := by
    apply le_antisymm
    · rw [lengthBounds_maximalIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      rw [← hβMvPowerSeries.X s]
      have hm : θ (MvPowerSeries.X (s : σ)) ∈ Ideal.span (Set.range (MvPowerSeries.X : τ → MvPowerSeries τ κ')) := by
        rw [← lengthBounds_maximalIdeal_eq_span, hspanτ]
        exact Ideal.subset_span ⟨s, rfl⟩
      have := Ideal.mem_map_of_mem β hm
      rw [Ideal.map_span, ← Set.range_comp] at this
      exact this
    · rw [Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      apply map_nonunit β
      rw [lengthBounds_maximalIdeal_eq_span]
      exact Ideal.subset_span ⟨t, rfl⟩
  have hc1 := logTransfer_card_le _ hspanτ
  have hc2 := logTransfer_card_le _ hspanZ
  let e : τ ≃ C.plusIndices := Fintype.equivOfCardEq (le_antisymm hc1 hc2)
  let Z' : τ → MvPowerSeries τ κ' := fun t => θ (MvPowerSeries.X ((e t : C.plusIndices) : σ))
  have hZ' : Ideal.span (Set.range Z') = seriesMaximalIdeal τ κ' := by
    rw [seriesMaximalIdeal_eq, hspanτ]
    congr 1
    ext f
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨e t, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨e.symm s, by simp [Z']⟩
  have hβZ' : ∀ t, β (Z' t) = MvPowerSeries.X (e t) := fun t => hβMvPowerSeries.X (e t)
  have htr : ((F.map θ).map β).inv g ≤ (F.map θ).inv g := by
    refine le_iInf₂ fun c C' => le_iInf fun hC' => ?_
    obtain ⟨C'', h1, h2, -⟩ :=
      LocalInvariant.admissible_map_of_map_eq_X (F.map θ) β e Z' hZ' hβZ' hC'
    refine (((F.map θ).map β).inv_le g h1).trans (le_of_eq ?_)
    rw [h2]
    exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm C'.w)
  have hmm : (F.map θ).map β = F.map χ := by
    rw [MonicSystem.map_map, hβθ]
  rw [hmm] at htr
  exact (hχinv F).trans htr

section SeriesIdeal

variable {S : Type*} [CommRing S]

private def logSeriesJ (I : Ideal S) (k n : ℕ) : Ideal (MvPowerSeries (Fin k) S) where
  carrier := {f | ∀ a, MvPowerSeries.coeff a f ∈ I ^ (n - a.degree)}
  add_mem' := fun {f g} hf hg a => by rw [map_add]; exact add_mem (hf a) (hg a)
  zero_mem' := fun a => by rw [map_zero]; exact zero_mem _
  smul_mem' := fun c f hf a => by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hd : p.1.degree + p.2.degree = a.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hf p.2))

private theorem mem_logSeriesJ {I : Ideal S} {k n : ℕ} {f : MvPowerSeries (Fin k) S} :
    f ∈ logSeriesJ I k n ↔ ∀ a, MvPowerSeries.coeff a f ∈ I ^ (n - a.degree) := Iff.rfl

private theorem logSeriesJ_mul (I : Ideal S) (k m n : ℕ) :
    logSeriesJ I k m * logSeriesJ I k n ≤ logSeriesJ I k (m + n) := by
  classical
  rw [Ideal.mul_le]
  intro f hf g hg a
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  have hd : p.1.degree + p.2.degree = a.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  have h1 := Ideal.mul_mem_mul (hf p.1) (hg p.2)
  rw [← pow_add] at h1
  exact Ideal.pow_le_pow_right (by omega) h1

private def logSeriesM (I : Ideal S) (k : ℕ) : Ideal (MvPowerSeries (Fin k) S) :=
  I.map MvPowerSeries.C ⊔ Ideal.span (Set.range MvPowerSeries.X)

private theorem logSeriesM_le_J (I : Ideal S) (k : ℕ) : logSeriesM I k ≤ logSeriesJ I k 1 := by
  classical
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc a
    rw [MvPowerSeries.coeff_C]
    split_ifs with h
    · subst h; simpa using hc
    · exact zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩ a
    rw [MvPowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp
    · exact zero_mem _

private theorem logSeriesM_pow_le (I : Ideal S) (k n : ℕ) : logSeriesM I k ^ n ≤ logSeriesJ I k n := by
  induction n with
  | zero => intro f _ a; simp
  | succ n ih =>
    rw [pow_succ]
    calc logSeriesM I k ^ n * logSeriesM I k ≤ logSeriesJ I k n * logSeriesJ I k 1 :=
          Ideal.mul_mono ih (logSeriesM_le_J I k)
      _ ≤ logSeriesJ I k (n + 1) := logSeriesJ_mul I k n 1

private def logSeriesPart {k : ℕ} (f : MvPowerSeries (Fin k) S) (i : Fin k) :
    MvPowerSeries (Fin k) S :=
  fun m => if ∀ j < i, m j = 0 then MvPowerSeries.coeff (m + Finsupp.single i 1) f else 0

private theorem logSeriesPart_coeff {k : ℕ} (f : MvPowerSeries (Fin k) S) (i : Fin k) (m : Fin k →₀ ℕ) :
    MvPowerSeries.coeff m (logSeriesPart f i) =
      if ∀ j < i, m j = 0 then MvPowerSeries.coeff (m + Finsupp.single i 1) f else 0 := rfl

private theorem logSeries_eq_sum_X_mul {k : ℕ} (f : MvPowerSeries (Fin k) S)
    (hf : MvPowerSeries.constantCoeff f = 0) :
    f = ∑ i, MvPowerSeries.X i * logSeriesPart f i := by
  classical
  ext a
  rw [map_sum]
  simp_rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul, logSeriesPart_coeff]
  by_cases ha : a = 0
  · subst ha
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [if_neg]
    rw [Finsupp.single_le_iff]
    simp
  · have hne : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha
    set i₀ := a.support.min' hne with hi₀
    have hi₀mem : a i₀ ≠ 0 := Finsupp.mem_support_iff.mp (a.support.min'_mem hne)
    have hlt : ∀ j < i₀, a j = 0 := fun j hj => by
      by_contra h
      exact absurd (a.support.min'_le j (Finsupp.mem_support_iff.mpr h)) (not_le.mpr hj)
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ a := by
        rw [Finsupp.single_le_iff]; omega
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro j hj
      rw [Finsupp.tsub_apply, hlt j hj, zero_tsub]
    · intro i _ hi
      split_ifs with h1 h2
      · exfalso
        have hai : a i ≠ 0 := by
          rw [Finsupp.single_le_iff] at h1; omega
        have hle : i₀ ≤ i := a.support.min'_le i (Finsupp.mem_support_iff.mpr hai)
        have hlt' : i₀ < i := lt_of_le_of_ne hle (Ne.symm hi)
        have := h2 i₀ hlt'
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hi] at this
        exact hi₀mem (by simpa using this)
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ i₀) h

private theorem logSeries_mem_pow_span_X {k : ℕ} (n : ℕ) (f : MvPowerSeries (Fin k) S)
    (hf : ∀ a : Fin k →₀ ℕ, a.degree < n → MvPowerSeries.coeff a f = 0) :
    f ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin k → MvPowerSeries (Fin k) S)) ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h0 : MvPowerSeries.constantCoeff f = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [logSeries_eq_sum_X_mul f h0, pow_succ']
    refine Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ fun a ha => ?_)
    rw [logSeriesPart_coeff]
    split_ifs
    · exact hf _ (by rw [map_add, Finsupp.degree_single]; omega)
    · rfl

private theorem logSeriesJ_le_M_pow (I : Ideal S) (k n : ℕ) : logSeriesJ I k n ≤ logSeriesM I k ^ n := by
  classical
  intro f hf
  let Sn : Finset (Fin k →₀ ℕ) := (Finset.univ.image fun v : Fin k → Fin n =>
    Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)).filter fun a => a.degree < n
  have hSn : ∀ a : Fin k →₀ ℕ, a ∈ Sn ↔ a.degree < n := fun a => by
    simp only [Sn, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro h
    refine ⟨fun i => ⟨a i, lt_of_le_of_lt (Finsupp.le_degree i a) h⟩, ?_⟩
    ext i
    simp
  let T : MvPowerSeries (Fin k) S :=
    ∑ a ∈ Sn, MvPowerSeries.monomial a (MvPowerSeries.coeff a f)
  have hTc : ∀ b, MvPowerSeries.coeff b T = if b.degree < n then MvPowerSeries.coeff b f else 0 :=
    fun b => by
      simp only [T, map_sum, MvPowerSeries.coeff_monomial]
      rw [Finset.sum_ite_eq Sn b]
      exact if_congr (hSn b) rfl rfl
  have hmono : ∀ a ∈ Sn, MvPowerSeries.monomial a (MvPowerSeries.coeff a f) ∈
      logSeriesM I k ^ n := fun a ha => by
    have had := (hSn a).mp ha
    have e1 : MvPowerSeries.monomial a (MvPowerSeries.coeff a f) =
        MvPowerSeries.C (MvPowerSeries.coeff a f) * MvPowerSeries.monomial a 1 := by
      ext b
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
      split_ifs <;> simp
    have h1 : MvPowerSeries.C (MvPowerSeries.coeff a f) ∈ logSeriesM I k ^ (n - a.degree) := by
      refine Ideal.pow_right_mono le_sup_left _ ?_
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (hf a)
    have h2 : MvPowerSeries.monomial a (1 : S) ∈ logSeriesM I k ^ a.degree := by
      refine Ideal.pow_right_mono le_sup_right _ (logSeries_mem_pow_span_X _ _ fun b hb => ?_)
      rw [MvPowerSeries.coeff_monomial, if_neg]
      rintro rfl
      exact lt_irrefl _ hb
    rw [e1]
    have := Ideal.mul_mem_mul h1 h2
    rwa [← pow_add, Nat.sub_add_cancel had.le] at this
  have hT : T ∈ logSeriesM I k ^ n := Ideal.sum_mem _ hmono
  have hR : f - T ∈ logSeriesM I k ^ n := by
    refine Ideal.pow_right_mono le_sup_right n (logSeries_mem_pow_span_X _ _ fun a ha => ?_)
    rw [map_sub, hTc, if_pos ha, sub_self]
  have := add_mem hT hR
  rwa [add_sub_cancel] at this

private theorem logSeriesM_pow_eq (I : Ideal S) (k n : ℕ) : logSeriesM I k ^ n = logSeriesJ I k n :=
  le_antisymm (logSeriesM_pow_le I k n) (logSeriesJ_le_M_pow I k n)

end SeriesIdeal

section SeriesCompletion

private theorem logSeriesM_mem_iff {S : Type*} [CommRing S] (I : Ideal S) (k : ℕ)
    (f : MvPowerSeries (Fin k) S) :
    f ∈ logSeriesM I k ↔ MvPowerSeries.constantCoeff f ∈ I := by
  constructor
  · intro h
    have := logSeriesM_le_J I k h 0
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using this
  · intro h
    have e : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
        (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by ring
    rw [e]
    refine add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h)) (Ideal.mem_sup_right ?_)
    have := logSeries_mem_pow_span_X 1 (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f))
      fun a ha => by
        have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by omega)
        subst ha0
        rw [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C, sub_self]
    simpa using this

private def logSeriesLow (k n : ℕ) : Finset (Fin k →₀ ℕ) :=
  (Finset.univ.image fun v : Fin k → Fin n =>
    Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)).filter fun a => a.degree < n

private theorem mem_logSeriesLow {k n : ℕ} (a : Fin k →₀ ℕ) : a ∈ logSeriesLow k n ↔ a.degree < n := by
  classical
  simp only [logSeriesLow, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro h
  refine ⟨fun i => ⟨a i, lt_of_le_of_lt (Finsupp.le_degree i a) h⟩, ?_⟩
  ext i
  simp

private theorem logSeries_loc_mem_pow_iff {R : Type*} [CommRing R] (q : Ideal R) [q.IsPrime] (j : ℕ)
    (c : R) :
    algebraMap R (Localization.AtPrime q) c ∈ maximalIdeal (Localization.AtPrime q) ^ j ↔
      ∃ t ∉ q, t * c ∈ q ^ j := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  constructor
  · intro h
    obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).mp h
    rw [← map_mul] at hxs
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)).mp hxs
    refine ⟨u * s, q.primeCompl.mul_mem u.2 s.2, ?_⟩
    have e : (↑u * ↑s) * c = ↑u * (x : R) := by rw [← hu]; ring
    rw [e]
    exact Ideal.mul_mem_left _ _ x.2
  · rintro ⟨t, ht, htc⟩
    have h1 := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime q)) htc
    rwa [map_mul, Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units (Localization.AtPrime q) (⟨t, ht⟩ : q.primeCompl))] at h1

end SeriesCompletion

section SeriesCompletionMain

private theorem logCompletion_mvPowerSeries_aux {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (y : Ideal A) [y.IsPrime] (k : ℕ) [(logSeriesM y k).IsPrime] :
    ∃ Φ : logCompletion (Localization.AtPrime (logSeriesM y k)) ≃+*
      MvPowerSeries (Fin k) (logCompletion (Localization.AtPrime y)),
      (∀ i, Φ (algebraMap (Localization.AtPrime (logSeriesM y k))
          (logCompletion (Localization.AtPrime (logSeriesM y k)))
          (algebraMap (MvPowerSeries (Fin k) A) (Localization.AtPrime (logSeriesM y k))
            (MvPowerSeries.X i))) = MvPowerSeries.X i) ∧
      ∀ c : A, Φ (algebraMap (Localization.AtPrime (logSeriesM y k))
          (logCompletion (Localization.AtPrime (logSeriesM y k)))
          (algebraMap (MvPowerSeries (Fin k) A) (Localization.AtPrime (logSeriesM y k))
            (MvPowerSeries.C c))) =
        MvPowerSeries.C (algebraMap (Localization.AtPrime y)
          (logCompletion (Localization.AtPrime y)) (algebraMap A (Localization.AtPrime y) c)) := by
  classical
  set P := logSeriesM y k with hPdef
  let R := MvPowerSeries (Fin k) A
  let L := Localization.AtPrime P
  let Ay := Localization.AtPrime y
  have : IsNoetherianRing Ay := IsLocalization.isNoetherianRing y.primeCompl Ay inferInstance
  let Ah := logCompletion Ay
  have hA := LocalInvariant.isLocalCompletion_adicCompletion Ay
  have : IsAdicComplete (maximalIdeal Ah) Ah := hA.isAdicComplete
  let ι : Ay →+* Ah := algebraMap Ay Ah
  let lam : A →+* Ay := algebraMap A Ay
  let ψ₀ : R →+* MvPowerSeries (Fin k) Ah := MvPowerSeries.map (ι.comp lam)
  have hcoeffψ₀ : ∀ a f, MvPowerSeries.coeff a (ψ₀ f) = ι (lam (MvPowerSeries.coeff a f)) :=
    fun a f => MvPowerSeries.coeff_map _ _ _
  have hPmem : ∀ f : R, f ∈ P ↔ MvPowerSeries.constantCoeff f ∈ y := logSeriesM_mem_iff y k
  have hlamunit : ∀ c : A, c ∉ y → IsUnit (lam c) := fun c hc =>
    IsLocalization.map_units Ay (⟨c, hc⟩ : y.primeCompl)
  have hunit : ∀ s : P.primeCompl, IsUnit (ψ₀ s) := fun s => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hcoeffψ₀, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ((hlamunit _ fun h => s.2 ((hPmem s).mpr h))).map ι
  let ψ : L →+* MvPowerSeries (Fin k) Ah := IsLocalization.lift (M := P.primeCompl) hunit
  have hψ : ∀ f : R, ψ (algebraMap R L f) = ψ₀ f := fun f => IsLocalization.lift_eq _ _

  have hmB : maximalIdeal (MvPowerSeries (Fin k) Ah) = logSeriesM (maximalIdeal Ah) k := by
    ext f
    rw [logSeriesM_mem_iff, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  have hmBn : ∀ n, maximalIdeal (MvPowerSeries (Fin k) Ah) ^ n =
      logSeriesJ (maximalIdeal Ah) k n := fun n => by rw [hmB, logSeriesM_pow_eq]

  have hψ₀mem : ∀ n (f : R), ψ₀ f ∈ maximalIdeal (MvPowerSeries (Fin k) Ah) ^ n ↔
      ∀ a, lam (MvPowerSeries.coeff a f) ∈ maximalIdeal Ay ^ (n - a.degree) := fun n f => by
    rw [hmBn, mem_logSeriesJ]
    refine forall_congr' fun a => ?_
    rw [hcoeffψ₀, ← Ideal.mem_comap, hA.comap_pow]
  have hLmem : ∀ n (f : R), algebraMap R L f ∈ maximalIdeal L ^ n ↔
      ∀ a, lam (MvPowerSeries.coeff a f) ∈ maximalIdeal Ay ^ (n - a.degree) := fun n f => by
    rw [logSeries_loc_mem_pow_iff P n f]
    constructor
    · rintro ⟨t, ht, htf⟩ a
      rw [logSeriesM_pow_eq] at htf

      let μ : R →+* MvPowerSeries (Fin k) Ay := MvPowerSeries.map lam
      have hμ : μ (t * f) ∈ logSeriesJ (maximalIdeal Ay) k n := fun b => by
        rw [MvPowerSeries.coeff_map, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ (htf b)
      have htu : IsUnit (μ t) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hlamunit _ fun h => ht ((hPmem t).mpr h)
      rw [map_mul, Ideal.unit_mul_mem_iff_mem _ htu] at hμ
      have := hμ a
      rwa [MvPowerSeries.coeff_map] at this
    · intro h
      have h' : ∀ a, ∃ t ∉ y, t * MvPowerSeries.coeff a f ∈ y ^ (n - a.degree) := fun a =>
        (logSeries_loc_mem_pow_iff y _ _).mp (h a)
      choose t ht htc using h'
      let T : A := ∏ a ∈ logSeriesLow k n, t a
      have hT : T ∉ y := by
        intro hT
        obtain ⟨a, -, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp hT
        exact ht a ha
      refine ⟨MvPowerSeries.C T, fun hC => hT ?_, ?_⟩
      · rw [hPmem, MvPowerSeries.constantCoeff_C] at hC; exact hC
      · rw [logSeriesM_pow_eq, mem_logSeriesJ]
        intro a
        rw [MvPowerSeries.coeff_C_mul]
        by_cases ha : a.degree < n
        · have hmem := (mem_logSeriesLow a).mpr ha
          rw [show T = t a * ∏ b ∈ (logSeriesLow k n).erase a, t b from
            (Finset.mul_prod_erase _ _ hmem).symm, mul_comm (t a), mul_assoc]
          exact Ideal.mul_mem_left _ _ (htc a)
        · rw [show n - a.degree = 0 by omega, pow_zero, Ideal.one_eq_top]
          exact Submodule.mem_top
  have hLC : LocalInvariant.IsLocalCompletion ψ := by
    refine ⟨regularMixed_isAdicComplete k, fun n => ?_, fun n => ?_⟩
    · ext z
      obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      have e1 : ψ₀ f = ψ₀ s * ψ (IsLocalization.mk' L f s) :=
        (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
      have e2 : algebraMap R L f = algebraMap R L s * IsLocalization.mk' L f s := by
        rw [mul_comm, IsLocalization.mk'_spec]
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (hunit s), ← e1, hψ₀mem,
        ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units L s), ← e2, hLmem]
    · intro w
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hc : ∀ a, ∃ c : Ay, ι c - MvPowerSeries.coeff a g ∈ maximalIdeal Ah ^ n := fun a => by
        obtain ⟨c, hc⟩ := hA.surjective_mod_pow n (Ideal.Quotient.mk _ (MvPowerSeries.coeff a g))
        exact ⟨c, Ideal.Quotient.eq.mp hc⟩
      choose c hc using hc
      have hxs : ∀ a, ∃ q : A × y.primeCompl, IsLocalization.mk' Ay q.1 q.2 = c a := fun a =>
        IsLocalization.mk'_surjective y.primeCompl (c a)
      choose xs hxs using hxs
      let x : (Fin k →₀ ℕ) → A := fun a => (xs a).1
      let s : (Fin k →₀ ℕ) → y.primeCompl := fun a => (xs a).2
      have hCs : ∀ a, MvPowerSeries.C (s a : A) ∈ P.primeCompl := fun a hC => by
        have hC' : MvPowerSeries.C ((s a : A)) ∈ P := hC
        rw [hPmem, MvPowerSeries.constantCoeff_C] at hC'
        exact (s a).2 hC'
      let z : L := ∑ a ∈ logSeriesLow k n,
        IsLocalization.mk' L (MvPowerSeries.monomial a (x a)) (⟨_, hCs a⟩ : P.primeCompl)
      have hterm : ∀ a, ψ (IsLocalization.mk' L (MvPowerSeries.monomial a (x a))
          (⟨_, hCs a⟩ : P.primeCompl)) = MvPowerSeries.monomial a (ι (c a)) := fun a => by
        rw [IsLocalization.lift_mk'_spec]
        ext b
        simp only [ψ₀, MvPowerSeries.map_monomial, MvPowerSeries.map_C, RingHom.comp_apply,
          MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
        split_ifs
        · rw [← map_mul, ← hxs a, IsLocalization.mk'_spec']
        · rw [mul_zero]
      refine ⟨z, ?_⟩
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq, hmBn, mem_logSeriesJ]
      intro a
      simp only [z, map_sum, hterm, map_sub, MvPowerSeries.coeff_monomial]
      rw [Finset.sum_ite_eq]
      by_cases ha : a.degree < n
      · rw [if_pos ((mem_logSeriesLow a).mpr ha)]
        exact Ideal.pow_le_pow_right (Nat.sub_le _ _) (hc a)
      · rw [show n - a.degree = 0 by omega, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
  obtain ⟨χ, hχ⟩ := excGeneric_exists_equiv hLC
  have hof : ∀ z : L, algebraMap L (logCompletion L) z = AdicCompletion.of (maximalIdeal L) L z :=
    fun z => by rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨χ, fun i => ?_, fun c => ?_⟩
  · rw [hof, hχ, hψ]
    exact MvPowerSeries.map_X _ _
  · rw [hof, hχ, hψ]
    exact MvPowerSeries.map_C _ _

end SeriesCompletionMain

def logSeriesPrime {A : Type u} [CommRing A] (y : Ideal A) (k : ℕ) :
    Ideal (MvPowerSeries (Fin k) A) :=
  y.map (MvPowerSeries.C (σ := Fin k)) ⊔ Ideal.span (Set.range MvPowerSeries.X)

theorem logCompletion_mvPowerSeries {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (y : Ideal A) [y.IsPrime] (k : ℕ) [(logSeriesPrime y k).IsPrime] :
    ∃ Φ : logCompletion (Localization.AtPrime (logSeriesPrime y k)) ≃+*
      MvPowerSeries (Fin k) (logCompletion (Localization.AtPrime y)),
      (∀ i, Φ (algebraMap (Localization.AtPrime (logSeriesPrime y k))
          (logCompletion (Localization.AtPrime (logSeriesPrime y k)))
          (algebraMap (MvPowerSeries (Fin k) A) (Localization.AtPrime (logSeriesPrime y k))
            (MvPowerSeries.X i))) = MvPowerSeries.X i) ∧
      ∀ c : A, Φ (algebraMap (Localization.AtPrime (logSeriesPrime y k))
          (logCompletion (Localization.AtPrime (logSeriesPrime y k)))
          (algebraMap (MvPowerSeries (Fin k) A) (Localization.AtPrime (logSeriesPrime y k))
            (MvPowerSeries.C c))) =
        MvPowerSeries.C (algebraMap (Localization.AtPrime y)
          (logCompletion (Localization.AtPrime y)) (algebraMap A (Localization.AtPrime y) c)) := by
  have : (logSeriesM y k).IsPrime := ‹(logSeriesPrime y k).IsPrime›
  exact logCompletion_mvPowerSeries_aux y k

end LargeCharacteristic.Mixed

end

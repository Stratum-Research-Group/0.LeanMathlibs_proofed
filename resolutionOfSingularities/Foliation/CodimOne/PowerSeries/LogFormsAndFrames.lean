import Mathlib
import ResolutionCharZero.ForMathlib.Derivation

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

noncomputable section

abbrev FormalMeromorphic (K : Type*) [Field K] (σ : Type*) : Type _ := FractionRing (MvPowerSeries σ K)

instance instIsDomainMvPowerSeries (K : Type*) [Field K] (σ : Type*) : IsDomain (MvPowerSeries σ K) :=
  NoZeroDivisors.to_isDomain _

noncomputable def fractionRingDerivation {k A : Type*} [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]
    (D : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  D.localizationMap (nonZeroDivisors A)

noncomputable def logFrameDerivation (K : Type*) [Field K] {σ : Type*} [DecidableEq σ] (B : Finset σ) (j : σ) :
    Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  if j ∈ B then (X j : MvPowerSeries σ K) • MvPowerSeries.pderiv (R := K) j else MvPowerSeries.pderiv (R := K) j

noncomputable def meromorphicLogFrameDerivation (K : Type*) [Field K] {σ : Type*} [DecidableEq σ] (B : Finset σ) (j : σ) :
    Derivation K (FormalMeromorphic K σ) (FormalMeromorphic K σ) :=
  fractionRingDerivation (logFrameDerivation K B j)

section Local

variable (k : Type*) [Field k] (O : Type*) [CommRing O] [Algebra k O] {ι : Type*}

def logDerivations (x : ι → O) : Submodule O (Derivation k O O) where
  carrier := {D | ∀ i, D (x i) ∈ Ideal.span {x i}}
  add_mem' {D E} hD hE i := by
    simpa using Ideal.add_mem _ (hD i) (hE i)
  zero_mem' i := by simp
  smul_mem' r D hD i := by
    simpa using Ideal.mul_mem_left _ r (hD i)

abbrev LogForms (x : ι → O) : Type _ := Module.Dual O (logDerivations k O x)

variable {k O} {x : ι → O}

def valueIdeal (ω : LogForms k O x) : Ideal O := LinearMap.range ω

def differentialValueIdeal (ω : LogForms k O x) : Ideal O :=
  Ideal.span {a | ∃ V V' W : logDerivations k O x,
    (W : Derivation k O O) = ⁅(V : Derivation k O O), (V' : Derivation k O O)⁆ ∧
      a = (V : Derivation k O O) (ω V') - (V' : Derivation k O O) (ω V) - ω W}

def IsNonvanishing (ω : LogForms k O x) : Prop := valueIdeal ω = ⊤

def IsSingularUnitDifferential [IsLocalRing O] (ω : LogForms k O x) : Prop :=
  valueIdeal ω ≤ IsLocalRing.maximalIdeal O ∧ differentialValueIdeal ω = ⊤

def IsSimpleAlongBoundary [IsLocalRing O] [Fintype ι] (ω : LogForms k O x) : Prop :=
  IsNonvanishing ω ∨ (IsSingularUnitDifferential ω ∧ ∃ N : ℕ, (∏ i, x i) ^ N ∈ valueIdeal ω)

def tangentLogDerivations (ω : LogForms k O x) : Submodule O (logDerivations k O x) := LinearMap.ker ω

def IsInvariantElement (ω : LogForms k O x) (f : O) : Prop :=
  ∀ V ∈ tangentLogDerivations ω, (V : Derivation k O O) f ∈ Ideal.span {f}

def firstIntegrals [IsDomain O] (ω : LogForms k O x) : Set (FractionRing O) :=
  {a | ∀ V V' : logDerivations k O x,
    fractionRingDerivation (V : Derivation k O O) a * algebraMap O (FractionRing O) (ω V') -
      fractionRingDerivation (V' : Derivation k O O) a * algebraMap O (FractionRing O) (ω V) = 0}

noncomputable def kaehlerFormApply [IsDomain O] {K : Type*} [Field K] [Algebra k K] (ιK : K →+* FractionRing O)
    (hk : ∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c) (ω₀ : Ω[K⁄k])
    (V : Derivation k O O) : FractionRing O :=
  letI : Algebra K (FractionRing O) := ιK.toAlgebra
  haveI : IsScalarTower k K (FractionRing O) := IsScalarTower.of_algebraMap_eq fun c => (hk c).symm
  ((fractionRingDerivation V).compAlgebraMap K).liftKaehlerDifferential ω₀

def IsProportionalToKaehlerForm [IsDomain O] {K : Type*} [Field K] [Algebra k K] (ιK : K →+* FractionRing O)
    (hk : ∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c) (ω₀ : Ω[K⁄k])
    (ω : LogForms k O x) : Prop :=
  ∃ c : FractionRing O, ∀ V : logDerivations k O x,
    algebraMap O (FractionRing O) (ω V) = c * kaehlerFormApply ιK hk ω₀ (V : Derivation k O O)

def IsSaturatedGenerator [IsDomain O] {K : Type*} [Field K] [Algebra k K] (ιK : K →+* FractionRing O)
    (hk : ∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c) (ω₀ : Ω[K⁄k])
    (ω : LogForms k O x) : Prop :=
  ω ≠ 0 ∧ IsProportionalToKaehlerForm ιK hk ω₀ ω ∧ ∀ ω' : LogForms k O x, IsProportionalToKaehlerForm ιK hk ω₀ ω' → ∃ a : O, ω' = a • ω

def IsDerivationExtension {O' : Type*} [CommRing O'] [Algebra k O'] (f : O →+* O') (V : Derivation k O O)
    (W : Derivation k O' O') : Prop :=
  ∀ a : O, W (f a) = f (V a)

end Local

abbrev coeffFieldLogDerivations (K : Type*) [Field K] {σ : Type*} (B : Finset σ) :
    Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :=
  logDerivations K (MvPowerSeries σ K) fun i : B => (X (i : σ) : MvPowerSeries σ K)

abbrev CoeffFieldLogForms (K : Type*) [Field K] {σ : Type*} (B : Finset σ) : Type _ :=
  LogForms K (MvPowerSeries σ K) fun i : B => (X (i : σ) : MvPowerSeries σ K)

noncomputable def coeffFieldLogFrameComponents (K : Type*) [Field K] {σ : Type*} [DecidableEq σ] (B : Finset σ)
    (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : σ → FormalMeromorphic K σ :=
  fun j => if j ∈ B then
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (D (X j)) / algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)
    else algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (D (X j))

def IsFormalCoordinateSystem {K : Type*} [Field K] {σ : Type*} (z' : σ → MvPowerSeries σ K) : Prop :=
  Ideal.span (Set.range z') = IsLocalRing.maximalIdeal (MvPowerSeries σ K)

noncomputable def splitVariables {K : Type*} [Field K] {σ τ : Type*} (f : MvPowerSeries (σ ⊕ τ) K) :
    MvPowerSeries τ (MvPowerSeries σ K) :=
  fun e => fun d => MvPowerSeries.coeff (Finsupp.sumElim d e) f

abbrev FrameForm (σ A : Type*) (p : ℕ) : Type _ := (Fin p → σ) → A

variable {σ A : Type*}

def IsAlternating [CommRing A] {p : ℕ} (ω : FrameForm σ A p) : Prop :=
  (∀ J : Fin p → σ, ¬ Function.Injective J → ω J = 0) ∧
    ∀ (J : Fin p → σ) (τ : Equiv.Perm (Fin p)), ω (J ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : A) * ω J

def ofCoeffs (a : σ → A) : FrameForm σ A 1 := fun J => a (J 0)

def coeffs (ω : FrameForm σ A 1) : σ → A := fun j => ω (fun _ => j)

def mapCoeffs {A' : Type*} (f : A → A') {p : ℕ} (ω : FrameForm σ A p) : FrameForm σ A' p := fun J => f (ω J)

def coeffIdeal [CommRing A] {p : ℕ} (ω : FrameForm σ A p) : Ideal A := Ideal.span (Set.range ω)

variable [Fintype σ] [DecidableEq σ]

def differential {k : Type*} [CommRing k] [CommRing A] [Algebra k A] (δ : σ → Derivation k A A) (f : A) : FrameForm σ A 1 :=
  fun J => δ (J 0) f

def logDifferential {k F : Type*} [CommRing k] [Field F] [Algebra k F] (δ : σ → Derivation k F F) (f : F) : FrameForm σ F 1 :=
  fun J => δ (J 0) f / f

def exteriorDeriv {k : Type*} [CommRing k] [CommRing A] [Algebra k A] (δ : σ → Derivation k A A) {p : ℕ}
    (ω : FrameForm σ A p) : FrameForm σ A (p + 1) :=
  fun J => ∑ i : Fin (p + 1), (-1 : A) ^ (i : ℕ) * δ (J i) (ω (J ∘ i.succAbove))

def IsClosedForm {k : Type*} [CommRing k] [CommRing A] [Algebra k A] (δ : σ → Derivation k A A) {p : ℕ}
    (ω : FrameForm σ A p) : Prop :=
  exteriorDeriv δ ω = 0

def shuffles (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun τ =>
    (∀ i j : Fin p, i < j → τ (Fin.castAdd q i) < τ (Fin.castAdd q j)) ∧
      ∀ i j : Fin q, i < j → τ (Fin.natAdd p i) < τ (Fin.natAdd p j)

def wedge [CommRing A] {p q : ℕ} (ω : FrameForm σ A p) (η : FrameForm σ A q) : FrameForm σ A (p + q) :=
  fun J => ∑ τ ∈ shuffles p q,
    ((Equiv.Perm.sign τ : ℤ) : A) * (ω (J ∘ τ ∘ Fin.castAdd q) * η (J ∘ τ ∘ Fin.natAdd p))

def IsIntegrableForm {k : Type*} [CommRing k] [CommRing A] [Algebra k A] (δ : σ → Derivation k A A)
    (ω : FrameForm σ A 1) : Prop :=
  wedge ω (exteriorDeriv δ ω) = 0

def interiorProduct [CommRing A] (v : σ → A) {p : ℕ} (ω : FrameForm σ A (p + 1)) : FrameForm σ A p :=
  fun J => ∑ j, v j * ω (Fin.cons j J)

def pairing [CommRing A] (ω : FrameForm σ A 1) (v : σ → A) : A := ∑ j, coeffs ω j * v j

def evalForm [CommRing A] {p : ℕ} (ω : FrameForm σ A p) (v : Fin p → σ → A) : A :=
  ∑ J : Fin p → σ, ω J * ∏ i, v i (J i)

def lieDerivative {k : Type*} [CommRing k] [CommRing A] [Algebra k A] (δ : σ → Derivation k A A) (v : σ → A) {p : ℕ}
    (ω : FrameForm σ A (p + 1)) : FrameForm σ A (p + 1) :=
  interiorProduct v (exteriorDeriv δ ω) + exteriorDeriv δ (interiorProduct v ω)

def pullbackByMatrix {τ A' : Type*} [CommRing A'] (f : A → A') (M : σ → τ → A') {p : ℕ} (ω : FrameForm σ A p) :
    FrameForm τ A' p :=
  fun J' => ∑ J : Fin p → σ, f (ω J) * ∏ i, M (J i) (J' i)

def castForm {p q : ℕ} (h : p = q) (ω : FrameForm σ A p) : FrameForm σ A q := fun J => ω (J ∘ Fin.cast h)

def firstCoordinatesBoundary (l c : ℕ) : Finset (Fin l ⊕ Fin c) := Finset.univ.map Function.Embedding.inl

noncomputable def logFrameToCoordFrame (K : Type*) [Field K] (B : Finset σ) {p : ℕ} (ω : FrameForm σ (FormalMeromorphic K σ) p) :
    FrameForm σ (FormalMeromorphic K σ) p :=
  fun J => ω J / ∏ i, (if J i ∈ B then algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X (J i)) else 1)

noncomputable def coordFrameToLogFrame (K : Type*) [Field K] (B : Finset σ) {p : ℕ} (ω : FrameForm σ (FormalMeromorphic K σ) p) :
    FrameForm σ (FormalMeromorphic K σ) p :=
  fun J => (∏ i, (if J i ∈ B then algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X (J i)) else 1)) * ω J

noncomputable def coeffFieldPullbackMatrix (K : Type*) [Field K] {τ : Type*} [DecidableEq τ] (B : Finset σ) (B' : Finset τ)
    (w : σ → FormalMeromorphic K τ) : σ → τ → FormalMeromorphic K τ :=
  fun i j' => meromorphicLogFrameDerivation K B' j' (w i) / (if i ∈ B then w i else 1)

noncomputable def coeffFieldPullback (K : Type*) [Field K] {τ : Type*} [Fintype τ] [DecidableEq τ] (B : Finset σ)
    (B' : Finset τ) (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) {p : ℕ} (ω : FrameForm σ (MvPowerSeries σ K) p) :
    FrameForm τ (FormalMeromorphic K τ) p :=
  pullbackByMatrix (fun a => algebraMap (MvPowerSeries τ K) (FormalMeromorphic K τ) (φ a))
    (coeffFieldPullbackMatrix K B B' fun i => algebraMap (MvPowerSeries τ K) (FormalMeromorphic K τ) (φ (X i))) ω

noncomputable def coeffFieldMeromorphicMap (K : Type*) [Field K] {σ τ : Type*} (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (hφ : Function.Injective φ) : FormalMeromorphic K σ →+* FormalMeromorphic K τ :=
  IsFractionRing.lift (g := (algebraMap (MvPowerSeries τ K) (FormalMeromorphic K τ)).comp φ.toRingHom)
    ((IsFractionRing.injective (MvPowerSeries τ K) (FormalMeromorphic K τ)).comp hφ)

noncomputable def coeffFieldMeromorphicPullback (K : Type*) [Field K] {τ : Type*} [Fintype τ] [DecidableEq τ] (B : Finset σ)
    (B' : Finset τ) (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) (hφ : Function.Injective φ) {p : ℕ}
    (ω : FrameForm σ (FormalMeromorphic K σ) p) : FrameForm τ (FormalMeromorphic K τ) p :=
  pullbackByMatrix (coeffFieldMeromorphicMap K φ hφ)
    (coeffFieldPullbackMatrix K B B' fun i => algebraMap (MvPowerSeries τ K) (FormalMeromorphic K τ) (φ (X i))) ω

noncomputable def formalKaehlerPullback {k K' : Type*} [Field k] [Field K'] [Algebra k K'] (ιK : K' →+* FormalMeromorphic k σ)
    (hk : ∀ c : k, ιK (algebraMap k K' c) = algebraMap k (FormalMeromorphic k σ) c) (ω : Ω[K'⁄k]) :
    FrameForm σ (FormalMeromorphic k σ) 1 :=
  fun J => kaehlerFormApply ιK hk ω (logFrameDerivation k (∅ : Finset σ) (J 0))

end

noncomputable section

section CoeffDer

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {σ : Type*}

def coeffwiseDerivationLinear (D : Derivation k A A) : MvPowerSeries σ A →ₗ[k] MvPowerSeries σ A where
  toFun f := fun n => D (MvPowerSeries.coeff n f)
  map_add' f g := by
    ext n
    exact map_add D (MvPowerSeries.coeff n f) (MvPowerSeries.coeff n g)
  map_smul' c f := by
    ext n
    exact D.map_smul c (MvPowerSeries.coeff n f)

def coeffwiseDerivation (D : Derivation k A A) : Derivation k (MvPowerSeries σ A) (MvPowerSeries σ A) :=
  Derivation.mk' (coeffwiseDerivationLinear D) fun f g => by
    classical
    ext n
    change D (MvPowerSeries.coeff n (f * g)) =
      MvPowerSeries.coeff n (f * coeffwiseDerivationLinear D g + g * coeffwiseDerivationLinear D f)
    rw [MvPowerSeries.coeff_mul, map_sum, map_add, mul_comm g, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show _ = MvPowerSeries.coeff p.1 f * D (MvPowerSeries.coeff p.2 g) +
      D (MvPowerSeries.coeff p.1 f) * MvPowerSeries.coeff p.2 g
    ring

end CoeffDer

structure TranscendenceFrame (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] (τ : Type w) where

  transcendenceBasis : τ → K

  dualDerivation : τ → Derivation k K K
  isTranscendenceBasis : IsTranscendenceBasis k transcendenceBasis
  dualDerivation_self : ∀ s, dualDerivation s (transcendenceBasis s) = 1
  dualDerivation_of_ne : ∀ s r, s ≠ r → dualDerivation s (transcendenceBasis r) = 0

section KFrame

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K] {σ τ : Type*}

def baseFieldLogFrame [DecidableEq σ] (B : Finset σ) (cf : TranscendenceFrame k K τ) :
    σ ⊕ τ → Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  Sum.elim (fun j => (logFrameDerivation K B j).restrictScalars k) fun s => coeffwiseDerivation (cf.dualDerivation s)

def baseFieldMeromorphicLogFrame [DecidableEq σ] (B : Finset σ) (cf : TranscendenceFrame k K τ) (a : σ ⊕ τ) :
    Derivation k (FormalMeromorphic K σ) (FormalMeromorphic K σ) :=
  fractionRingDerivation (baseFieldLogFrame k K B cf a)

def baseFieldLogFrameCoordComponents [DecidableEq σ] (B : Finset σ) (E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) :
    σ → FormalMeromorphic K σ :=
  fun j => if j ∈ B then
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (E (X j)) / algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)
    else algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (E (X j))

def baseFieldLogFrameComponents [DecidableEq σ] (B : Finset σ) (cf : TranscendenceFrame k K τ)
    (E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) : σ ⊕ τ → FormalMeromorphic K σ :=
  Sum.elim (baseFieldLogFrameCoordComponents k K B E) fun s =>
    algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (E (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s)))

abbrev baseFieldLogDerivations (B : Finset σ) :
    Submodule (MvPowerSeries σ K) (Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) :=
  logDerivations k (MvPowerSeries σ K) fun i : B => (X (i : σ) : MvPowerSeries σ K)

abbrev BaseFieldLogForms (B : Finset σ) : Type _ :=
  LogForms k (MvPowerSeries σ K) fun i : B => (X (i : σ) : MvPowerSeries σ K)

def baseFieldPullbackMatrix {K' : Type*} [Field K'] [Algebra k K'] {σ' τ' : Type*} [DecidableEq σ] [DecidableEq σ'] (B : Finset σ)
    (B' : Finset σ') (cf' : TranscendenceFrame k K' τ') (w : σ → FormalMeromorphic K' σ') (wt : τ → FormalMeromorphic K' σ') :
    σ ⊕ τ → σ' ⊕ τ' → FormalMeromorphic K' σ' :=
  fun a b => Sum.elim (fun i => baseFieldMeromorphicLogFrame k K' B' cf' b (w i) / (if i ∈ B then w i else 1))
    (fun s => baseFieldMeromorphicLogFrame k K' B' cf' b (wt s)) a

def baseFieldPullback {K' : Type*} [Field K'] [Algebra k K'] {σ' τ' : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] [DecidableEq σ'] (B : Finset σ) (cf : TranscendenceFrame k K τ) (B' : Finset σ')
    (cf' : TranscendenceFrame k K' τ') (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K') {p : ℕ}
    (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) p) : FrameForm (σ' ⊕ τ') (FormalMeromorphic K' σ') p :=
  pullbackByMatrix (fun a => algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ') (φ a))
    (baseFieldPullbackMatrix k B B' cf' (fun i => algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ') (φ (X i)))
      fun s => algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ') (φ (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s)))) ω

def baseFieldMeromorphicMap {K' : Type*} [Field K'] [Algebra k K'] {σ' : Type*}
    (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K') (hφ : Function.Injective φ) : FormalMeromorphic K σ →+* FormalMeromorphic K' σ' :=
  IsFractionRing.lift (g := (algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ')).comp φ.toRingHom)
    ((IsFractionRing.injective (MvPowerSeries σ' K') (FormalMeromorphic K' σ')).comp hφ)

def baseFieldMeromorphicPullback {K' : Type*} [Field K'] [Algebra k K'] {σ' τ' : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] [DecidableEq σ'] (B : Finset σ) (cf : TranscendenceFrame k K τ) (B' : Finset σ')
    (cf' : TranscendenceFrame k K' τ') (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K') (hφ : Function.Injective φ)
    {p : ℕ} (ω : FrameForm (σ ⊕ τ) (FormalMeromorphic K σ) p) : FrameForm (σ' ⊕ τ') (FormalMeromorphic K' σ') p :=
  pullbackByMatrix (baseFieldMeromorphicMap k K φ hφ)
    (baseFieldPullbackMatrix k B B' cf' (fun i => algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ') (φ (X i)))
      fun s => algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ') (φ (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s)))) ω

end KFrame

section LocalInt

variable {k O : Type*} [Field k] [CommRing O] [Algebra k O] {ι : Type*} {x : ι → O}

def IsIntegrableIntrinsic (ω : LogForms k O x) : Prop :=
  ∀ V₁ V₂ V₃ W₁₂ W₁₃ W₂₃ : logDerivations k O x,
    (W₁₂ : Derivation k O O) = ⁅(V₁ : Derivation k O O), (V₂ : Derivation k O O)⁆ →
    (W₁₃ : Derivation k O O) = ⁅(V₁ : Derivation k O O), (V₃ : Derivation k O O)⁆ →
    (W₂₃ : Derivation k O O) = ⁅(V₂ : Derivation k O O), (V₃ : Derivation k O O)⁆ →
    let dω := fun V V' W : logDerivations k O x => (V : Derivation k O O) (ω V') - (V' : Derivation k O O) (ω V) - ω W
    ω V₁ * dω V₂ V₃ W₂₃ - ω V₂ * dω V₁ V₃ W₁₃ + ω V₃ * dω V₁ V₂ W₁₂ = 0

def OmegaNoCommonFactor (ω : LogForms k O x) : Prop :=
  ∀ g : O, (∀ V, g ∣ ω V) → IsUnit g

end LocalInt

end

end Foliation.CodimOne.PowerSeries

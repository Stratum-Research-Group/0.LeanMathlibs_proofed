import LargeCharacteristic.Mixed.LogStage.Defs
import LargeCharacteristic.Mixed.ValuativeLevel
import LargeCharacteristic.LocalInvariant.Defs

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section LogGerm

variable (D : Type u) [CommRing D] [IsLocalRing D] {s : ℕ} (e : Fin s → D)

structure IsLogGerm (p₀ N₀ : ℕ) : Prop where
  isNoetherianRing : IsNoetherianRing D
  isAdicComplete : IsAdicComplete (maximalIdeal D) D
  isReduced : IsReduced D
  infinite_residueField : Infinite (ResidueField D)
  equidimensional : ∃ n : ℕ, n + 1 ≤ N₀ ∧ ringKrullDim D = n ∧
    ∀ P ∈ minimalPrimes D, ringKrullDim (D ⧸ P) = n
  prime_residueChar : (ringChar (ResidueField D)).Prime
  le_residueChar : p₀ ≤ ringChar (ResidueField D)
  vertical : ((ringChar (ResidueField D) : ℕ) : D) = 0 ∨
    (0 < s ∧ ∀ j, ((ringChar (ResidueField D) : ℕ) : D) ∈ Ideal.span {e j})
  mem_maximalIdeal : ∀ j, e j ∈ maximalIdeal D
  dim_quotient : ringKrullDim (D ⧸ Ideal.span (Set.range e)) + (s : WithBot ℕ∞) = ringKrullDim D

abbrev logStratum : Type u := D ⧸ (Ideal.span (Set.range e)).radical

instance logStratum.isLocalRing [Nontrivial (logStratum D e)] : IsLocalRing (logStratum D e) :=
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

abbrev logStratumMk : D →+* logStratum D e := Ideal.Quotient.mk _

def logInv1 {N : ℕ} (g : Gauge N) : ℝ≥0∞ :=
  if h : Nontrivial (logStratum D e) then (haveI := h; ClassDD.inv (logStratum D e) g) else ⊤

def logMuRanks : Set ℕ :=
  {r | ∃ (j : Fin s) (κ : Type u) (_ : Field κ) (n : ℕ)
      (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j}),
    ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞) ∧ Function.Injective ψ ∧ ψ.Finite ∧
    (∀ y : D ⧸ Ideal.span {e j}, ∃! c : κ,
      y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
    (∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
    (∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k)) ∧
    (∃ t : Fin n → D, (∀ i, Ideal.Quotient.mk _ (t i) = ψ (MvPowerSeries.X (Sum.inl i))) ∧
      ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
        Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
          (maximalIdeal D).map (logStratumMk D e) ^ M) ∧
    r = (letI := ψ.toModule; genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ)
      (D ⧸ Ideal.span {e j}))}

def logMu : ℕ :=
  if s = 0 then ClassDD.mu D else sInf (logMuRanks D e)

variable {D e}

def IsLogGermLift {N : ℕ} (g : Gauge N) {m a f : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (u : Fin f → D) (w : Fin a → ℚ) : Prop :=
  Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D ∧
    ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞) ∧
    (∀ j, 0 < w j ∧ w j ≤ 1) ∧
    ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = logInv1 D e g ∧
    ∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y j)) (fun j => (w j : ℝ)) 1

def logOmega {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) : Set (Fin s → ℝ) :=
  {ε | (∀ j, 0 ≤ ε j) ∧
    ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1}

def logFiltration {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (r : ℝ) : Ideal D :=
  Ideal.span {g | ∃ (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ),
    r ≤ ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j ∧
      g = (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j}

variable (D e)

def logOmegaStar {N : ℕ} (g : Gauge N) : Set (Fin s → ℝ) :=
  {ε | ∃ (m a f : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) (w : Fin a → ℚ),
    IsLogGermLift (e := e) g x Y u w ∧ ε ∈ logOmega (e := e) x Y w}

def logInv2 {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) : ℝ≥0∞ :=
  ⨅ ε ∈ logOmegaStar D e g, ENNReal.ofReal (g₂.psi ε)

def logVal {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) : LogValue :=
  toLex (logInv1 D e g, logInv2 D e g g₂)

def logEpStar {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) : Fin s → ℚ :=
  if h : ∃ ε : Fin s → ℚ, (fun j => (ε j : ℝ)) ∈ logOmegaStar D e g ∧
      ENNReal.ofReal (g₂.psi fun j => (ε j : ℝ)) = logInv2 D e g g₂ then h.choose
  else 0

def logDIdeal {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) (r : ℝ) : Ideal D :=
  ⨅ (m : ℕ) (a : ℕ) (f : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (_ : IsLogGermLift (e := e) g x Y u w) (_ : ε ∈ logOmega (e := e) x Y w)
    (_ : ENNReal.ofReal (g₂.psi ε) = logInv2 D e g g₂),
    logFiltration (e := e) x Y w ε r

def logPStar {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) : Ideal D :=
  (logDIdeal D e g g₂ 1 ⊔ Ideal.span {y | ∃ j, 0 < logEpStar D e g g₂ j ∧ y = e j}).radical

def logTau {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ) :
    ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t) (_ : t⁻¹ • ε ∈ logOmega (e := e) x Y w), ENNReal.ofReal t

end LogGerm

end LargeCharacteristic.Mixed

end

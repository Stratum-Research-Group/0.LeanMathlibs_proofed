import LargeCharacteristic.Mixed.LogGerm.Defs

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section OLevel

variable {Ng : ℕ} (g : Gauge Ng)

abbrev logCompletion (O : Type u) [CommRing O] [IsLocalRing O] : Type u :=
  AdicCompletion (maximalIdeal O) O

def logOFamily (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) :
    Fin (Fintype.card ι) → logCompletion O :=
  fun k => algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm k))

def logOMu (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) : ℕ :=
  if h : IsNoetherianRing O then (haveI := h; logMu (logCompletion O) (logOFamily O e)) else 0

def logOVal (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) :
    LogValue :=
  if h : IsNoetherianRing O then (haveI := h; logVal (logCompletion O) (logOFamily O e) g g)
  else toLex (⊤, ⊤)

def logOIdeal (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O)
    (r : ℝ) : Ideal O :=
  if h : IsNoetherianRing O then
    (haveI := h; (logDIdeal (logCompletion O) (logOFamily O e) g g r).comap
      (algebraMap O (logCompletion O)))
  else ⊤

def logOCentre (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) :
    Ideal O :=
  if h : IsNoetherianRing O then
    (haveI := h; (logPStar (logCompletion O) (logOFamily O e) g g).comap
      (algebraMap O (logCompletion O)))
  else ⊤

def logOWeights (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) :
    ι → ℚ :=
  if h : IsNoetherianRing O then
    (haveI := h; fun j => logEpStar (logCompletion O) (logOFamily O e) g g (Fintype.equivFin ι j))
  else 0

def LogODenProp (p₀ d : ℕ) (v : LogValue) (n : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights g O e ≠ 0 → logOVal g O e = v →
      (∀ j, ∃ z : ℤ, (n : ℚ) * logOWeights g O e j = z) ∧
      ∀ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ),
        IsLogLift (logOIdeal g O e) (logOCentre g O e) e (logOWeights g O e) x Y u w →
          IsIndependentModulo e x Y u → ∀ j, ∃ z : ℤ, (n : ℚ) * w j = z

def logODen (p₀ d : ℕ) (v : LogValue) : ℕ :=
  if h : ∃ n : ℕ, 0 < n ∧ LogODenProp.{u} g p₀ d v n then Nat.find h else 1

def LogOBoundProp (p₀ d : ℕ) (v : LogValue) (n : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → logOVal g O e = v → ∀ j, logOWeights g O e j ≤ n

def logOBound (p₀ d : ℕ) (v : LogValue) : ℕ :=
  if h : ∃ n : ℕ, LogOBoundProp.{u} g p₀ d v n then Nat.find h else 0

end OLevel

end LargeCharacteristic.Mixed

end

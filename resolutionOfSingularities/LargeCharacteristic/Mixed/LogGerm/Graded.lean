import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Invariant.Defs

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Graded

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

abbrev logGr : Type u :=
  logVertexAlgebra x Y e N nY nE ⧸ Ideal.span {logVertexT x Y e N nY nE}

def logConeKer : Ideal D :=
  RingHom.ker (algebraMap D (logGr x Y e N nY nE))

abbrev logConeBase : Type u :=
  D ⧸ RingHom.ker (algebraMap D (logGr x Y e N nY nE))

abbrev LogConeVar (a : ℕ) {s : ℕ} (nE : Fin s → ℕ) : Type := Fin a ⊕ {j : Fin s // 0 < nE j}

def logConeGen : LogConeVar a nE → logGr x Y e N nY nE
  | Sum.inl j => Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)
  | Sum.inr j => Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j.1)

def logConeMap : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
    logGr x Y e N nY nE :=
  MvPolynomial.eval₂Hom (RingHom.kerLift (algebraMap D (logGr x Y e N nY nE)))
    (logConeGen x Y e N nY nE)

def logConeX (i : Fin m) : logGr x Y e N nY nE :=
  Ideal.Quotient.mk _ (logVertexX x Y e N nY nE i)

def logConeCharpoly [IsDomain (logConeBase x Y e N nY nE)] (z : logGr x Y e N nY nE) :
    Polynomial (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  exact if h : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) then
    (haveI := h; genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) z) else 1

structure IsLogConeSystem [IsDomain (logConeBase x Y e N nY nE)]
    (f : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)) :
    Prop where
  deg_eq : f.deg = (letI := (logConeMap x Y e N nY nE).toModule;
    genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE))
  map_eq : ∀ i, (f.f i).map (algebraMap _ (FractionRing _)) =
    logConeCharpoly x Y e N nY nE (logConeX x Y e N nY nE i)

end Graded

section SystemInv

def logSystemInv {N : ℕ} (g : Gauge N) {A : Type u} [CommRing A] {σ ι : Type}
    (f : MonicSystem (MvPowerSeries σ A) ι) : ℝ≥0∞ :=
  ⨅ (κ : Type u) (_ : Field κ) (τ : Type) (_ : Fintype τ)
    (Φ : MvPowerSeries σ A ≃+* MvPowerSeries τ κ), (f.map Φ.toRingHom).inv g

end SystemInv

section Solvable

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a : ℕ} {e : Fin s → D}

def IsLogSolvable {Ng : ℕ} (g : Gauge Ng) (x : Fin m → D) (Y : Fin a → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) : Prop :=
  ∃ (_ : IsDomain (logConeBase x Y e N nY nE))
    (f : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)),
    IsLogConeSystem x Y e N nY nE f ∧
      logSystemInv g (f.map (MvPolynomial.coeToMvPowerSeries.ringHom)) ≤ logInv1 D e g

def IsLogSolvableAt {Ng : ℕ} (g : Gauge Ng) (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) : Prop :=
  ∃ (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ), 0 < N ∧ (∀ j, w j = (nY j : ℚ) / N) ∧
    (∀ j, ε j = (nE j : ℝ) / N) ∧ IsLogSolvable (e := e) g x Y N nY nE

def logConePoints (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) [IsDomain (logConeBase x Y e N nY nE)]
    (f : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)) :
    Set (Fin s → ℝ) :=
  {q | ∃ (i : Fin m) (l : ℕ) (b : LogConeVar a nE →₀ ℕ), 1 ≤ l ∧ l ≤ f.deg ∧
    b ∈ ((f.f i).coeff (f.deg - l)).support ∧
    (∃ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) ≠ 0) ∧
    ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) < l ∧
    ∀ j : Fin s, q j = if h : 0 < nE j then
      (b (Sum.inr ⟨j, h⟩) : ℝ) / ((l : ℝ) - ∑ k, (b (Sum.inl k) : ℝ) * (w k : ℝ)) else 0}

end Solvable

end LargeCharacteristic.Mixed

end

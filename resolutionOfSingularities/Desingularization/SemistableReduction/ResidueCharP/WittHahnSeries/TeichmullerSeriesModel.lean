import Mathlib

open scoped Pointwise

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

structure TeichmullerSeries (p : ℕ) (e : ℝ) (R : Type u) [Zero R] where ofH ::
  toH : HahnSeries ℝ R

namespace TeichmullerSeries

section
variable {p : ℕ} {e : ℝ} {R : Type u} [Zero R]

def coeff (x : TeichmullerSeries p e R) (g : ℝ) : R := x.toH.coeff g

def support (x : TeichmullerSeries p e R) : Set ℝ := Function.support x.coeff

theorem ext {x y : TeichmullerSeries p e R} (h : ∀ g, x.coeff g = y.coeff g) : x = y := by
  cases x; cases y; congr 1; exact HahnSeries.ext (funext h)

theorem isPWO_support (x : TeichmullerSeries p e R) : x.support.IsPWO := x.toH.isPWO_support

theorem isWF_support (x : TeichmullerSeries p e R) : x.support.IsWF := x.isPWO_support.isWF

def mk (f : ℝ → R) (hf : (Function.support f).IsWF) : TeichmullerSeries p e R := ⟨⟨f, hf.isPWO⟩⟩

@[simp] theorem coeff_mk (f : ℝ → R) (hf : (Function.support f).IsWF) (g : ℝ) : (mk f hf : TeichmullerSeries p e R).coeff g = f g := rfl

def zeroSeries : TeichmullerSeries p e R := ⟨0⟩

noncomputable def order (x : TeichmullerSeries p e R) : ℝ := x.toH.order

noncomputable def leadingCoeff (x : TeichmullerSeries p e R) : R := x.coeff x.order

noncomputable def single (g : ℝ) (a : R) : TeichmullerSeries p e R := ⟨HahnSeries.single g a⟩

noncomputable def teichmuller (a : R) : TeichmullerSeries p e R := single 0 a

open Classical in
noncomputable def trunc (x : TeichmullerSeries p e R) (l : ℝ) : TeichmullerSeries p e R :=
  mk (fun g => if g < l then x.coeff g else 0) (x.isWF_support.mono fun g hg => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hg
    exact hg.2)

def mapCoeffs {R' : Type u} [Zero R'] (f : ZeroHom R R') (x : TeichmullerSeries p e R) : TeichmullerSeries p e R' := ⟨x.toH.map f⟩

@[simp] theorem coeff_mapCoeffs {R' : Type u} [Zero R'] (f : ZeroHom R R') (x : TeichmullerSeries p e R) (g : ℝ) : (mapCoeffs f x).coeff g = f (x.coeff g) := rfl

end

section
variable {p : ℕ} {e : ℝ} {R : Type u} [CommRing R]

def map {R' : Type u} [CommRing R'] (f : R →+* R') (x : TeichmullerSeries p e R) : TeichmullerSeries p e R' := mapCoeffs (f : ZeroHom R R') x

@[simp] theorem coeff_map {R' : Type u} [CommRing R'] (f : R →+* R') (x : TeichmullerSeries p e R) (g : ℝ) : (map f x).coeff g = f (x.coeff g) := rfl

def twist (χ : ℝ → R) (x : TeichmullerSeries p e R) : TeichmullerSeries p e R :=
  mk (fun g => x.coeff g * χ g) (x.isWF_support.mono fun g hg h => hg (by
    change x.coeff g * χ g = 0
    rw [show x.coeff g = 0 from h, zero_mul]))

@[simp] theorem coeff_twist (χ : ℝ → R) (x : TeichmullerSeries p e R) (g : ℝ) : (twist χ x).coeff g = x.coeff g * χ g := rfl

def coeffSupportSet (G : AddSubgroup ℝ) (A : Subring R) : Set (TeichmullerSeries p e R) := {x | ∀ g, x.coeff g ∈ A ∧ (x.coeff g ≠ 0 → g ∈ G)}

end

abbrev WittHahnSeries (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] := HahnSeries ℝ (WittVector p R)

noncomputable def teichmullerSeries {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R] (x : TeichmullerSeries p e R) : WittHahnSeries p R :=
  x.toH.map (⟨WittVector.teichmuller p, WittVector.teichmuller_zero p⟩ : ZeroHom R (WittVector p R))

def MemNullIdeal {p : ℕ} [Fact p.Prime] (e : ℝ) {R : Type u} [CommRing R] (α : WittHahnSeries p R) : Prop :=
  ∀ g : ℝ, (∀ n : ℕ, 0 < n → α.coeff (g - n * e) = 0) →
    ∀ M : ℕ, (p : WittVector p R) ^ M ∣ ∑ n ∈ Finset.range M, α.coeff (g + n * e) * (p : WittVector p R) ^ n

class RingModel (p : ℕ) [Fact p.Prime] (e : ℝ) (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] extends CommRing (TeichmullerSeries p e R) where
  red : WittHahnSeries p R →+* TeichmullerSeries p e R
  red_teichmullerSeries : ∀ x : TeichmullerSeries p e R, red (teichmullerSeries x) = x
  ker_red : ∀ α : WittHahnSeries p R, red α = 0 ↔ MemNullIdeal e α

open Classical in
class NormedFieldModel (p : ℕ) [Fact p.Prime] (e : ℝ) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] extends NormedField (TeichmullerSeries p e κ) where
  red : WittHahnSeries p κ →+* TeichmullerSeries p e κ
  red_teichmullerSeries : ∀ x : TeichmullerSeries p e κ, red (teichmullerSeries x) = x
  ker_red : ∀ α : WittHahnSeries p κ, red α = 0 ↔ MemNullIdeal e α
  norm_def : ∀ x : TeichmullerSeries p e κ, ‖x‖ = if x = 0 then 0 else Real.exp (-x.order)

instance NormedFieldModel.instRingModelOfNormedFieldModel (p : ℕ) [Fact p.Prime] (e : ℝ) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [m : NormedFieldModel p e κ] :
    RingModel p e κ where
  red := m.red
  red_teichmullerSeries := m.red_teichmullerSeries
  ker_red := m.ker_red

def IsWFAddAndFiniteAntidiagonal : Prop :=
  ∀ S T : Set ℝ, S.IsWF → T.IsWF → (S + T).IsWF ∧ ∀ g : ℝ, {q : ℝ × ℝ | q.1 ∈ S ∧ q.2 ∈ T ∧ q.1 + q.2 = g}.Finite

def IsWFAddSubmonoidClosure : Prop :=
  ∀ S : Set ℝ, S.IsWF → (∀ s ∈ S, 0 < s) → ((AddSubmonoid.closure S : AddSubmonoid ℝ) : Set ℝ).IsWF ∧
    ∀ g : ℝ, {n : ℕ | ∃ l : List ℝ, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ l.sum = g}.Finite

def WittVectorPRegularAndDvdIff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] (w : WittVector p R),
    ((p : WittVector p R) * w = 0 → w = 0) ∧ ((p : WittVector p R) ∣ w ↔ w.coeff 0 = 0)

def WittVectorPAdicSeparatedComplete : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p],
    (∀ w : WittVector p R, (∀ M : ℕ, (p : WittVector p R) ^ M ∣ w) → w = 0) ∧
    ∀ c : ℕ → WittVector p R, ∃ w : WittVector p R, ∀ M : ℕ, (p : WittVector p R) ^ M ∣ w - ∑ n ∈ Finset.range M, c n * (p : WittVector p R) ^ n

def TeichmullerExpansionExistsUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] (w : WittVector p R),
    ∃! a : ℕ → R, ∀ M : ℕ, (p : WittVector p R) ^ M ∣ w - ∑ n ∈ Finset.range M, WittVector.teichmuller p (a n) * (p : WittVector p R) ^ n

def TeichmullerAddDvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] (a b : R),
    (p : WittVector p R) ∣ WittVector.teichmuller p a + WittVector.teichmuller p b - WittVector.teichmuller p (a + b) ∧
    (p : WittVector p R) ∣ WittVector.teichmuller p a - WittVector.teichmuller p b - WittVector.teichmuller p (a - b)

def NullIdealIsIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p],
    ∃ N : Ideal (WittHahnSeries p R), ∀ α : WittHahnSeries p R, α ∈ N ↔ MemNullIdeal e α

def SingleSubPMemNullIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p],
    MemNullIdeal e (HahnSeries.single e (1 : WittVector p R) - HahnSeries.C (p : WittVector p R) : WittHahnSeries p R)

def ExistsUniqueTeichmullerRepresentative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] (α : WittHahnSeries p R),
    (∃! x : TeichmullerSeries p e R, MemNullIdeal e (α - teichmullerSeries x)) ∧
    ∀ x : TeichmullerSeries p e R, MemNullIdeal e (α - teichmullerSeries x) → ∀ g ∈ x.support, ∃ h ∈ α.support, ∃ n : ℕ, g = h + n * e

def RingModelExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p], Nonempty (RingModel p e R)

def RingModelSubsingleton : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p], Subsingleton (RingModel p e R)

def SupportReduceSubset : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (α : WittHahnSeries p R),
    ∀ g ∈ (RingModel.red (e := e) α).support, ∃ h ∈ α.support, ∃ n : ℕ, g = h + n * e

def ZeroAndOneEqSingle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R],
    (0 : TeichmullerSeries p e R) = zeroSeries ∧ (1 : TeichmullerSeries p e R) = single 0 1

def SingleMulSingle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R],
    (∀ (g h : ℝ) (a b : R), (single g a * single h b : TeichmullerSeries p e R) = single (g + h) (a * b)) ∧ (single e 1 : TeichmullerSeries p e R) = (p : TeichmullerSeries p e R)

def CoeffSingleMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
    (g h : ℝ) (a : R) (x : TeichmullerSeries p e R), (single g a * x).coeff (g + h) = a * x.coeff h

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

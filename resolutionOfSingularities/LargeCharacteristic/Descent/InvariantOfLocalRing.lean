import LargeCharacteristic.Descent.Localize
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.Descent.Step
import LargeCharacteristic.Descent.Induction
import LargeCharacteristic.Descent.Lift
import LargeCharacteristic.Descent.Generic
import LargeCharacteristic.Descent.Vertex
import LargeCharacteristic.Descent.Acc

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section Wrap

variable {N : ℕ} (g : Gauge N)

open Classical in

def muOf (O : Type u) [CommRing O] : ℕ :=
  if h : IsLocalRing O ∧ IsNoetherianRing O then
    haveI := h.1; haveI := h.2; mu O
  else 0

open Classical in

def invOf (O : Type u) [CommRing O] : ENNReal :=
  if h : IsLocalRing O ∧ IsNoetherianRing O then
    haveI := h.1; haveI := h.2; inv g O
  else 0

open Classical in

def idealOf (O : Type u) [CommRing O] (a : ℝ) : Ideal O :=
  if h : IsLocalRing O ∧ IsNoetherianRing O then
    haveI := h.1; haveI := h.2; ideal g O a
  else ⊥

open Classical in

def centreOf (O : Type u) [CommRing O] : Ideal O :=
  if h : IsLocalRing O ∧ IsNoetherianRing O then
    haveI := h.1; haveI := h.2; centre g O
  else ⊥

variable (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

theorem muOf_eq : muOf O = mu O := by
  rw [muOf, dif_pos ⟨inferInstance, inferInstance⟩]

theorem invOf_eq : invOf g O = inv g O := by
  rw [invOf, dif_pos ⟨inferInstance, inferInstance⟩]

theorem idealOf_eq : idealOf g O = ideal g O := by
  funext a
  rw [idealOf, dif_pos ⟨inferInstance, inferInstance⟩]

theorem centreOf_eq : centreOf g O = centre g O := by
  rw [centreOf, dif_pos ⟨inferInstance, inferInstance⟩]

end Wrap

theorem ioValue_eq_of_le {a a' : ℕ} {b b' : ENNReal} (h : ioValue a b ≤ ioValue a' b')
    (ha : a ≤ a') (hb : a = a' → b' ≤ b) : ioValue a b = ioValue a' b' := by
  unfold ioValue at h ⊢
  rw [Prod.Lex.toLex_le_toLex'] at h
  obtain ⟨h1, h2⟩ := h
  have haa : a = a' := le_antisymm ha (OrderDual.toDual_le_toDual.mp h1)
  subst haa
  have hbb : b = b' := le_antisymm (h2 rfl) (hb rfl)
  rw [hbb]

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem descentUpTo (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ) : DescentUpTo k d g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro O _ _ _ _ hO hdim
    exact descentAt_of_lower g hg n ih hO hdim

theorem descentAt (g : Gauge (d + 2)) (hg : g.Good p) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] (hO : EFTLocal k d O) : DescentAt g O :=
  descentUpTo g hg (d + 1) O hO hO.dim_le

end Descent

end LargeCharacteristic

end

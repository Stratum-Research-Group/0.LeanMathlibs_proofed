import Mathlib
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

structure ThetaDynamics (Pt S : Type u) [AddCommGroup S] where
  Lev : ℕ → Set Pt
  lev_anti : ∀ l, Lev (l+1) ⊆ Lev l
  small : AddSubgroup S
  tiny : AddSubgroup S
  tiny_le : tiny ≤ small
  Θ : S → Pt → Pt
  Θi : S → Pt → Pt
  Θ_lev : ∀ l < 6, ∀ s ∈ small, ∀ Q ∈ Lev (l+1), Θ s Q ∈ Lev l
  Θi_lev : ∀ l < 6, ∀ s ∈ small, ∀ Q ∈ Lev (l+1), Θi s Q ∈ Lev l
  Θi_Θ : ∀ s ∈ small, ∀ Q ∈ Lev 2, Θi s (Θ s Q) = Q
  Θ_Θi : ∀ s ∈ small, ∀ Q ∈ Lev 2, Θ s (Θi s Q) = Q
  Close : Pt → Pt → Prop
  close_symm : ∀ Q Q', Close Q Q' → Close Q' Q
  close_add : ∀ s ∈ small, ∀ c ∈ small, ∀ Q ∈ Lev 3, Close (Θ c (Θ s Q)) (Θ (s + c) Q)
  E0 : Pt → Prop
  E1 : Pt → Prop
  E0_lev : ∀ P, E0 P → P ∈ Lev 6
  Gen : Pt → S → Prop
  gen_small : ∀ P s, Gen P s → s ∈ small
  gen_cls : ∀ P s s', Gen P s → s - s' ∈ tiny → Gen P s'
  gen_E1 : ∀ P s, E0 P → Gen P s → E1 (Θ s P)
  gen_E1' : ∀ Q c, E1 Q → Gen Q c → E1 (Θ c Q)
  gen_third : ∀ P s s', E0 P → Gen P s → Gen P s' → ∃ t, Gen P t ∧ Gen (Θ s P) (t - s) ∧
    Gen (Θ s' P) (t - s') ∧ Gen (Θ t P) (s - t)
  b1 : Pt → Pt → Prop
  b1_equiv : Equivalence b1
  b1_lev : ∀ Q Q', E1 Q → b1 Q Q' → Q' ∈ Lev 6
  b1_ball : ∀ Q Q' Q'', E1 Q → b1 Q Q' → Close Q' Q'' → b1 Q Q''
  ball_translate_mapsTo : ∀ Q c c' Q', E1 Q → Gen Q c → c - c' ∈ tiny → b1 Q Q' → b1 (Θ c Q) (Θ c' Q')
  ball_translate_surjOn : ∀ Q c c' Q'', E1 Q → Gen Q c → c - c' ∈ tiny → b1 (Θ c Q) Q'' → ∃ Q', b1 Q Q' ∧ Θ c' Q' = Q''

variable {Pt S : Type u} [AddCommGroup S]

def ThetaDynamics.domain (X : ThetaDynamics Pt S) (P : Pt) (s : S) : Set Pt := X.Θi s '' {Q | X.b1 (X.Θ s P) Q}

def DomainIndependence : Prop := ∀ (Pt S : Type u) [AddCommGroup S] (X : ThetaDynamics Pt S),
  (∀ P s s', X.E0 P → X.Gen P s → X.Gen P s' → X.domain P s = X.domain P s') ∧
  (∀ P s s' P', X.E0 P → X.Gen P s → s - s' ∈ X.tiny → P' ∈ X.domain P s → X.b1 (X.Θ s P) (X.Θ s' P')) ∧
  (∀ P s s' P', X.E0 P → X.Gen P s → s - s' ∈ X.tiny → P' ∈ X.Lev 4 → X.b1 (X.Θ s P) (X.Θ s' P') → P' ∈ X.domain P s) ∧
  ∀ P s P', X.E0 P → X.Gen P s → P' ∈ X.domain P s → P' ∈ X.Lev 5

structure SpecializationData (X : ThetaDynamics Pt S) (P : Pt) where
  lc : Pt → S
  lc_small : ∀ Q ∈ X.Lev 1, lc Q ∈ X.small
  lc_Θ : ∀ s ∈ X.small, ∀ Q ∈ X.Lev 1, lc (X.Θ s Q) = lc Q
  lc_Θi : ∀ s ∈ X.small, ∀ Q ∈ X.Lev 1, lc (X.Θi s Q) = lc Q
  V : Set Pt
  V_self : X.Θ (lc P) P ∈ V
  v_lev : ∀ Q ∈ V, Q ∈ X.Lev 6
  lc_V : ∀ Q ∈ V, lc Q - lc P ∈ X.tiny
  lc_b1 : ∀ s Q, X.Gen P s → X.b1 (X.Θ s P) Q → lc Q - lc P ∈ X.tiny
  c' : S
  c'_small : c' ∈ X.small
  c'_gen : X.Gen P (lc P + c')
  v_into : ∀ Q ∈ V, X.b1 (X.Θ c' (X.Θ (lc P) P)) (X.Θ c' Q)
  v_onto : ∀ Q'', X.b1 (X.Θ c' (X.Θ (lc P) P)) Q'' → ∃ Q ∈ V, X.Θ c' Q = Q''

def DomainEqImageOfSpecialization : Prop := ∀ (Pt S : Type u) [AddCommGroup S] (X : ThetaDynamics Pt S) (P : Pt) (Y : SpecializationData X P),
  X.E0 P → ∀ s, X.Gen P s → (fun Q => X.Θi (Y.lc Q) Q) '' Y.V = X.domain P s

structure CompatibleFamily (X : ThetaDynamics Pt S) where
  φ : Pt → Pt
  φi : Pt → Pt
  φ_lev : ∀ l < 6, ∀ Q ∈ X.Lev (l+1), φ Q ∈ X.Lev l ∧ φi Q ∈ X.Lev l
  φi_φ : ∀ Q ∈ X.Lev 2, φi (φ Q) = Q ∧ φ (φi Q) = Q
  Psi : Pt → S → S → Prop
  close : ∀ Q ∈ X.Lev 3, ∀ s ∈ X.small, ∀ t ∈ X.small, Psi Q s t → X.Close (X.Θ s (φ Q)) (φ (X.Θ t Q))
  φ_E0 : ∀ P, X.E0 P → X.E0 (φ P) ∧ X.E0 (φi P)
  φ_E1 : ∀ Q, X.E1 Q → X.E1 (φ Q) ∧ X.E1 (φi Q)
  gsφ : ∀ Q Q', X.E1 Q → X.b1 Q Q' → X.b1 (φ Q) (φ Q') ∧ X.b1 (φi Q) (φi Q')
  solve : ∀ P, X.E0 P → ∃ s t₀, X.Gen (φ P) s ∧ X.Gen P t₀ ∧ Psi P s t₀ ∧
    ∀ P' ∈ X.domain P t₀, ∃ t, Psi P' s t ∧ t₀ - t ∈ X.tiny
  solve_inv : ∀ Q, X.E0 Q → ∃ s₀ t, X.Gen Q s₀ ∧ X.Gen (φi Q) t ∧ Psi (φi Q) s₀ t ∧
    ∀ Q' ∈ X.domain Q s₀, ∃ s, Psi (φi Q') s t ∧ s₀ - s ∈ X.tiny

def DomainStableUnderFamily : Prop := ∀ (Pt S : Type u) [AddCommGroup S] (X : ThetaDynamics Pt S) (Y : CompatibleFamily X) P s P', X.E0 P → X.Gen P s →
  P' ∈ X.domain P s → (∀ s', X.Gen (Y.φ P) s' → Y.φ P' ∈ X.domain (Y.φ P) s') ∧
    ∀ s', X.Gen (Y.φi P) s' → Y.φi P' ∈ X.domain (Y.φi P) s'

def DescentForConstant : Prop := ∀ (Pt S : Type u) [AddCommGroup S] (X : ThetaDynamics Pt S) (A : Pt → Pt) (P : Pt) (s : S) (Q : Pt),
  X.E0 P → X.Gen P s → Q ∈ X.domain P s → A Q ∈ X.Lev 4 → X.Close (X.Θ s (A Q)) (A (X.Θ s Q)) →
  (A Q ∈ X.domain P s ↔ X.b1 (X.Θ s P) (A (X.Θ s Q)))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

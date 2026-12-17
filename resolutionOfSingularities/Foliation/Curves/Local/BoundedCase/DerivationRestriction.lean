import Foliation.Curves.Local.BoundedCase.SnocCharts

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def restrictDerivation {L : IntermediateField k Ω} (hL : L ≤ algClosureInCompletion K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) :
    Derivation k L Ω where
  toFun a := ((D ⟨(a : Ω), hL a.2⟩ : algClosureInCompletion K) : Ω)
  map_add' a b := by
    have e := congrArg (fun x : algClosureInCompletion K => (x : Ω)) (map_add D ⟨(a : Ω), hL a.2⟩ ⟨(b : Ω), hL b.2⟩)
    exact e
  map_smul' c a := by
    have e := congrArg (fun x : algClosureInCompletion K => (x : Ω)) (D.map_smul c ⟨(a : Ω), hL a.2⟩)
    exact e
  map_one_eq_zero' := by
    have e := congrArg (fun x : algClosureInCompletion K => (x : Ω)) D.map_one_eq_zero
    exact e
  leibniz' a b := by
    have e := congrArg (fun x : algClosureInCompletion K => (x : Ω)) (D.leibniz ⟨(a : Ω), hL a.2⟩ ⟨(b : Ω), hL b.2⟩)
    rw [Algebra.smul_def, Algebra.smul_def]
    exact e

theorem restrictDerivation_apply {L : IntermediateField k Ω} (hL : L ≤ algClosureInCompletion K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (a : L) : restrictDerivation hL D a = derivationToFun D (a : Ω) := by
  classical
  simp only [derivationToFun, dif_pos (hL a.2)]
  rfl

noncomputable def scaledDerivation {L : IntermediateField k Ω} (hL : L = algClosureInCompletion K) (g : Ω) (hg : g ∈ algClosureInCompletion K)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Derivation k L L := by
  subst hL
  exact (⟨g, hg⟩ : algClosureInCompletion K) • D

theorem scaledDerivation_apply {L : IntermediateField k Ω} (hL : L = algClosureInCompletion K) (g : Ω) (hg : g ∈ algClosureInCompletion K)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (h : L) :
    ((scaledDerivation hL g hg D h : L) : Ω) = g * derivationToFun D (h : Ω) := by
  classical
  subst hL
  simp only [scaledDerivation, derivationToFun, dif_pos h.2, Derivation.smul_apply, smul_eq_mul,
    IntermediateField.coe_mul]

theorem derivationOrderOn_congr {L L' : IntermediateField k Ω} (h : L = L') {f : L → Ω} {f' : L' → Ω}
    (hf : ∀ a : L, f a = f' ⟨(a : Ω), h ▸ a.2⟩) : derivationOrderOn L f = derivationOrderOn L' f' := by
  subst h
  have : f = f' := funext fun a => hf a
  rw [this]

def IsBoundedDerivation (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop :=
  ⊥ < derivationOrderOn (algClosureInCompletion K) (fun a => ((D a : algClosureInCompletion K) : Ω))

end Foliation.Curves.Local.BoundedCase

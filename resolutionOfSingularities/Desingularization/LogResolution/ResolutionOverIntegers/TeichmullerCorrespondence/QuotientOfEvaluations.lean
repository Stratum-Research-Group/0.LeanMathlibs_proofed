import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem toFun_zero (w : LocalSeminorm kb Kb) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isUnitIn_of_toFun_ne_zero (w : LocalSeminorm kb Kb) {x : Kb} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hc
  exact h ((w.supp x hx).2 hc)

theorem toFun_ne_zero_of_isUnitIn (w : LocalSeminorm kb Kb) {x : Kb} (h : IsUnitIn w.R x) : w.v x ≠ 0 := fun h0 =>
  ((w.supp x h.1).1 h0) h

theorem isUnitIn_inv {R : Subalgebra kb Kb} {x : Kb} (h : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩
end

section
variable {p : ℕ} [Fact p.Prime] {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p]

noncomputable def evalZMod {N : ℕ} (b : Fin N → Kb) : MvPolynomial (Fin N) (ZMod p) →+* Kb :=
  MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) Kb) b

theorem evalZMod_X {N : ℕ} (b : Fin N → Kb) (i : Fin N) : evalZMod (p := p) b (MvPolynomial.X i) = b i := by
  simp [evalZMod]

theorem castHom_eq_algebraMap_val (c : ZMod p) : ZMod.castHom (dvd_refl p) Kb c = algebraMap kb Kb (c.val : kb) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [map_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [map_natCast]

theorem evalZMod_C {N : ℕ} (b : Fin N → Kb) (c : ZMod p) :
    evalZMod (p := p) b (MvPolynomial.C c) = algebraMap kb Kb (c.val : kb) := by
  rw [← castHom_eq_algebraMap_val]; simp [evalZMod]

theorem evalZMod_mem (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R)
    (f : MvPolynomial (Fin N) (ZMod p)) : evalZMod (p := p) b f ∈ w.R := by
  refine MvPolynomial.induction_on (motive := fun f => evalZMod (p := p) b f ∈ w.R) f ?_ ?_ ?_
  · intro c; rw [evalZMod_C (kb := kb)]; exact w.R.algebraMap_mem _
  · intro f g hf hg; rw [map_add]; exact w.R.add_mem hf hg
  · intro f i hf; rw [map_mul, evalZMod_X]; exact w.R.mul_mem hf (hb i)

def IsQuotientOfEvals (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (x : Kb) : Prop :=
  ∃ f g : MvPolynomial (Fin N) (ZMod p), w.v (evalZMod (p := p) b g) ≠ 0 ∧ x = evalZMod (p := p) b f / evalZMod (p := p) b g

theorem evalZMod_ne_zero_of_toFun_ne_zero (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} {g : MvPolynomial (Fin N) (ZMod p)}
    (h : w.v (evalZMod (p := p) b g) ≠ 0) : evalZMod (p := p) b g ≠ 0 := fun h0 => h (by rw [h0, toFun_zero])

theorem toFun_evalZMod_mul (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) (g g' : MvPolynomial (Fin N) (ZMod p)) :
    w.v (evalZMod (p := p) b (g * g')) = w.v (evalZMod (p := p) b g) * w.v (evalZMod (p := p) b g') := by
  rw [map_mul, w.mul _ (evalZMod_mem w b hb g) _ (evalZMod_mem w b hb g')]
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm

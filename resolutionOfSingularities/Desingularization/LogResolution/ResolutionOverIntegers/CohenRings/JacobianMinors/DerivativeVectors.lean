import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LeibnizMaps
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

section

variable {S : Type u} [CommRing S] (FF : S) {n : ℕ} (D : Fin n → Derivation ℤ S S)

def derivVector (s : S) : Fin n → S ⧸ Ideal.span {FF} := fun k => Ideal.Quotient.mk _ (D k s)

variable {FF D}

theorem derivVector_add (a b : S) : derivVector FF D (a + b) = derivVector FF D a + derivVector FF D b := by
  funext k; simp [derivVector]

theorem derivVector_sub (a b : S) : derivVector FF D (a - b) = derivVector FF D a - derivVector FF D b := by
  funext k; simp [derivVector]

theorem derivVector_one : derivVector FF D 1 = 0 := by
  funext k; simp [derivVector]

theorem derivVector_mul (a b : S) : derivVector FF D (a * b) =
    Ideal.Quotient.mk (Ideal.span {FF}) a • derivVector FF D b + Ideal.Quotient.mk (Ideal.span {FF}) b • derivVector FF D a := by
  funext k
  simp only [derivVector, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply]

theorem derivVector_self_mul (r : S) : derivVector FF D (FF * r) = Ideal.Quotient.mk (Ideal.span {FF}) r • derivVector FF D FF := by
  rw [derivVector_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self FF), zero_smul, zero_add]

variable (N : Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF}))

theorem derivVector_sub_mem_of_mk_eq (hFF : derivVector FF D FF ∈ N) {s s' : S}
    (h : Ideal.Quotient.mk (Ideal.span {FF}) s = Ideal.Quotient.mk (Ideal.span {FF}) s') :
    derivVector FF D s - derivVector FF D s' ∈ N := by
  rw [Ideal.Quotient.eq] at h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  rw [← derivVector_sub, ← hr, mul_comm, derivVector_self_mul]
  exact N.smul_mem _ hFF

def PowSmulDerivMem (w : S ⧸ Ideal.span {FF}) (a : ℕ) (q : S ⧸ Ideal.span {FF}) : Prop :=
  ∀ s : S, Ideal.Quotient.mk (Ideal.span {FF}) s = q → w ^ a • derivVector FF D s ∈ N

variable {N}

theorem powSmulDerivMem_mk_of_smul_mem (hFF : derivVector FF D FF ∈ N) {w : S ⧸ Ideal.span {FF}} {a : ℕ} (s : S)
    (hs : w ^ a • derivVector FF D s ∈ N) : PowSmulDerivMem (D := D) N w a (Ideal.Quotient.mk (Ideal.span {FF}) s) := by
  intro s' hs'
  have h := N.smul_mem (w ^ a) (derivVector_sub_mem_of_mk_eq N hFF hs')
  rw [smul_sub] at h
  have := N.add_mem h hs
  simpa using this

theorem powSmulDerivMem_mk_iff (hFF : derivVector FF D FF ∈ N) {w : S ⧸ Ideal.span {FF}} {a : ℕ} (s : S) :
    PowSmulDerivMem (D := D) N w a (Ideal.Quotient.mk (Ideal.span {FF}) s) ↔ w ^ a • derivVector FF D s ∈ N :=
  ⟨fun h => h s rfl, powSmulDerivMem_mk_of_smul_mem hFF s⟩

theorem powSmulDerivMem_of_le {w : S ⧸ Ideal.span {FF}} {a b : ℕ} (hab : a ≤ b) {q : S ⧸ Ideal.span {FF}}
    (h : PowSmulDerivMem (D := D) N w a q) : PowSmulDerivMem (D := D) N w b q := by
  intro s hs
  have := N.smul_mem (w ^ (b - a)) (h s hs)
  rwa [smul_smul, ← pow_add, Nat.sub_add_cancel hab] at this

def powSmulDerivMemSubring (hFF : derivVector FF D FF ∈ N) (w : S ⧸ Ideal.span {FF}) (a : ℕ) : Subring (S ⧸ Ideal.span {FF}) where
  carrier := {q | PowSmulDerivMem (D := D) N w a q}
  one_mem' := by
    show PowSmulDerivMem (D := D) N w a 1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {FF})), powSmulDerivMem_mk_iff hFF, derivVector_one, smul_zero]
    exact N.zero_mem
  mul_mem' := by
    intro q q' hq hq'
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective q'
    show PowSmulDerivMem (D := D) N w a _
    rw [← map_mul, powSmulDerivMem_mk_iff hFF, derivVector_mul, smul_add, smul_comm _ (Ideal.Quotient.mk _ s),
      smul_comm _ (Ideal.Quotient.mk _ s')]
    exact N.add_mem (N.smul_mem _ (hq' s' rfl)) (N.smul_mem _ (hq s rfl))
  add_mem' := by
    intro q q' hq hq'
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective q'
    show PowSmulDerivMem (D := D) N w a _
    rw [← map_add, powSmulDerivMem_mk_iff hFF, derivVector_add, smul_add]
    exact N.add_mem (hq s rfl) (hq' s' rfl)
  zero_mem' := by
    show PowSmulDerivMem (D := D) N w a 0
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span {FF})), powSmulDerivMem_mk_iff hFF]
    have h0 : derivVector FF D (0 : S) = 0 := by funext k; simp [derivVector]
    rw [h0, smul_zero]
    exact N.zero_mem
  neg_mem' := by
    intro q hq
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    show PowSmulDerivMem (D := D) N w a _
    rw [← map_neg, powSmulDerivMem_mk_iff hFF, ← zero_sub, derivVector_sub, smul_sub]
    have h0 : derivVector FF D (0 : S) = 0 := by funext k; simp [derivVector]
    rw [h0, smul_zero, zero_sub]
    exact N.neg_mem (hq s rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

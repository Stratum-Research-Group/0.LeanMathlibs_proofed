import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.UniformDerivativeBound
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

section

variable {S : Type u} [CommRing S] {FF : S} {n : ℕ} {D : Fin n → Derivation ℤ S S}
variable {N : Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF})}

theorem derivation_pow_eq_of_eq_mul (x : S) (c : Fin n → S) (hc : ∀ k, D k x = x * c k) (k : Fin n) :
    ∀ m : ℕ, D k (x ^ m) = x ^ m * ((m : S) * c k)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Derivation.leibniz, derivation_pow_eq_of_eq_mul x c hc k m, hc k, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem derivVector_pow_mul (x : S) (c : Fin n → S) (hc : ∀ k, D k x = x * c k) (m : ℕ) (y : S) :
    derivVector FF D (x ^ m * y) = (Ideal.Quotient.mk (Ideal.span {FF}) x) ^ m •
      (fun k => Ideal.Quotient.mk (Ideal.span {FF}) (D k y + y * ((m : S) * c k))) := by
  funext k
  simp only [derivVector, Derivation.leibniz, derivation_pow_eq_of_eq_mul x c hc k m, smul_eq_mul, Pi.smul_apply, map_add, map_mul, map_pow]
  ring

theorem pow_succ_smul_mem_of_forall_powSmulDerivMem (hFF : derivVector FF D FF ∈ N) [IsNoetherianRing (S ⧸ Ideal.span {FF})] (x : S)
    (hw : Ideal.Quotient.mk (Ideal.span {FF}) x ∈ (⊥ : Ideal (S ⧸ Ideal.span {FF})).jacobson)
    {A : Type v} [CommRing A] (ι : A →+* S ⧸ Ideal.span {FF}) (a1 : ℕ)
    (hgood : ∀ h : A, PowSmulDerivMem (D := D) N (Ideal.Quotient.mk (Ideal.span {FF}) x) a1 (ι h))
    (tt ν c : Fin n → S) (hDt : ∀ k j, D k (tt j) = if j = k then ν k else 0) (hν : ∀ k, ∃ u, x = ν k * u)
    (hDx : ∀ k, D k x = x * c k)
    (hdense : ∀ (m : ℕ) (s : S), ∃ h : A, ∃ y : S,
      Ideal.Quotient.mk (Ideal.span {FF}) s - ι h = Ideal.Quotient.mk (Ideal.span {FF}) (x ^ m * y))
    (v : Fin n → S ⧸ Ideal.span {FF}) : (Ideal.Quotient.mk (Ideal.span {FF}) x) ^ (a1 + 1) • v ∈ N := by
  set w := Ideal.Quotient.mk (Ideal.span {FF}) x with hwdef
  set I : Ideal (S ⧸ Ideal.span {FF}) := Ideal.span {w ^ (a1 + 1)} with hI
  set P : Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF}) := I • ⊤ with hP
  have hwI : w ^ (a1 + 1) ∈ I := Ideal.mem_span_singleton_self _
  have hek : ∀ k : Fin n, w ^ (a1 + 1) • (Pi.single k 1 : Fin n → S ⧸ Ideal.span {FF}) ∈ N ⊔ I • P := by
    intro k
    obtain ⟨h, y, hy⟩ := hdense (a1 + 1 + 1) (tt k)
    have hsub := derivVector_sub_mem_of_mk_eq N hFF (s := tt k) (s' := quotientSurjInv (ι h) + x ^ (a1 + 1 + 1) * y)
      (by rw [map_add, mk_quotientSurjInv, ← hy, add_sub_cancel])
    rw [derivVector_add, derivVector_pow_mul x c hDx] at hsub
    have htt : derivVector FF D (tt k) = Ideal.Quotient.mk (Ideal.span {FF}) (ν k) • Pi.single k 1 := by
      funext j
      by_cases hjk : j = k
      · subst hjk; simp [derivVector, hDt]
      · simp [derivVector, hDt, hjk, Ne.symm hjk]
    have hgh : w ^ a1 • derivVector FF D (quotientSurjInv (ι h)) ∈ N := hgood h _ (mk_quotientSurjInv _)
    obtain ⟨u, hu⟩ := hν k
    set z : Fin n → S ⧸ Ideal.span {FF} := fun k => Ideal.Quotient.mk (Ideal.span {FF})
      (D k y + y * (((a1 + 1 + 1 : ℕ) : S) * c k)) with hz
    have hn1 : w ^ a1 • derivVector FF D (tt k) - w ^ a1 • w ^ (a1 + 1 + 1) • z ∈ N := by
      have := N.add_mem (N.smul_mem (w ^ a1) hsub) hgh
      rw [smul_sub, smul_add] at this
      convert this using 1
      abel
    have hfin : w ^ (a1 + 1) • (Pi.single k 1 : Fin n → S ⧸ Ideal.span {FF}) =
        Ideal.Quotient.mk (Ideal.span {FF}) u • (w ^ a1 • derivVector FF D (tt k) - w ^ a1 • w ^ (a1 + 1 + 1) • z) +
        Ideal.Quotient.mk (Ideal.span {FF}) u • (w ^ (a1 + 1) • w ^ (a1 + 1) • z) := by
      have e1 : w ^ a1 • w ^ (a1 + 1 + 1) • z = w ^ (a1 + 1) • w ^ (a1 + 1) • z := by
        rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
        congr 2
        omega
      rw [htt, ← e1, ← smul_add, sub_add_cancel, smul_smul, smul_smul]
      have hw' : w = Ideal.Quotient.mk (Ideal.span {FF}) (ν k) * Ideal.Quotient.mk (Ideal.span {FF}) u := by
        rw [hwdef, hu, map_mul]
      rw [hw']
      congr 1
      ring
    rw [hfin]
    refine Submodule.add_mem_sup (N.smul_mem _ hn1) (Submodule.smul_mem _ _ ?_)
    exact Submodule.smul_mem_smul hwI (Submodule.smul_mem_smul hwI Submodule.mem_top)
  have hall : ∀ v : Fin n → S ⧸ Ideal.span {FF}, w ^ (a1 + 1) • v ∈ N ⊔ I • P := by
    intro v
    rw [← Finset.univ_sum_single v, Finset.smul_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have : (Pi.single k (v k) : Fin n → S ⧸ Ideal.span {FF}) = v k • Pi.single k 1 := by
      funext j
      rcases eq_or_ne j k with rfl | hjk <;> simp [*]
    rw [this, smul_comm (w ^ (a1 + 1)) (v k)]
    exact Submodule.smul_mem _ _ (hek k)
  have hPle : P ≤ N ⊔ I • P := by
    rw [hP, Submodule.smul_le]
    intro r hr m _
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [mul_smul]
    exact Submodule.smul_mem _ _ (hall m)
  have hjac : I ≤ (⊥ : Ideal (S ⧸ Ideal.span {FF})).jacobson :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ hw _ (Nat.succ_pos _))
  have hfg : P.FG := IsNoetherian.noetherian P
  have hPN := Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hPle
  exact hPN (Submodule.smul_mem_smul hwI Submodule.mem_top)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

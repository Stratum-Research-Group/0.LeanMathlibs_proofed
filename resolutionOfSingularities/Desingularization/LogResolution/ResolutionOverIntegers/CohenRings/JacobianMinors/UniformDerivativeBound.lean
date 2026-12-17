import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PAdicDerivativeBounds
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

section

variable {S : Type u} [CommRing S] {FF : S} {n : ℕ} {D : Fin n → Derivation ℤ S S}
variable {N : Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF})}

theorem exists_forall_powSmulDerivMem (hFF : derivVector FF D FF ∈ N) {A : Type v} [CommRing A] (ι : A →+* S ⧸ Ideal.span {FF})
    (w : S ⧸ Ideal.span {FF}) (ϖA : A) (hϖ : ι ϖA = w) (img : Subring A)
    (himg : ∀ z ∈ img, PowSmulDerivMem (D := D) N w 0 (ι z)) (gs : Finset A)
    (hgen : Subring.closure ((img : Set A) ∪ (gs : Set A)) = ⊤)
    (hloc : ∀ h ∈ gs, ∀ q : Ideal A, q.IsPrime → ϖA ∉ q → ∃ G' ∈ img, G' ∉ q ∧ G' * h ∈ img) :
    ∃ a1 : ℕ, ∀ h : A, PowSmulDerivMem (D := D) N w a1 (ι h) := by
  classical
  have hex : ∀ h ∈ gs, ∃ a : ℕ, PowSmulDerivMem (D := D) N w a (ι h) := by
    intro h hh
    let J : Ideal A := Ideal.span {G' | G' ∈ img ∧ G' * h ∈ img}
    have hrad : ϖA ∈ J.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro q ⟨hJq, hq⟩
      by_contra hϖq
      obtain ⟨G', hG', hG'q, hGh⟩ := hloc h hh q hq hϖq
      exact hG'q (hJq (Ideal.subset_span ⟨hG', hGh⟩))
    obtain ⟨a, ha⟩ := hrad
    refine ⟨a, ?_⟩
    have hJ : ∀ x ∈ J, ι x • derivVector FF D (quotientSurjInv (ι h)) ∈ N := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨hG', hGh⟩ := hx
        have h1 : derivVector FF D (quotientSurjInv (ι x)) ∈ N := by simpa using himg x hG' _ (mk_quotientSurjInv _)
        have h2 : derivVector FF D (quotientSurjInv (ι (x * h))) ∈ N := by simpa using himg _ hGh _ (mk_quotientSurjInv _)
        have h3 := derivVector_sub_mem_of_mk_eq N hFF (s := quotientSurjInv (ι (x * h))) (s' := quotientSurjInv (ι x) * quotientSurjInv (ι h))
          (by rw [mk_quotientSurjInv, map_mul, map_mul, mk_quotientSurjInv, mk_quotientSurjInv])
        rw [derivVector_mul, mk_quotientSurjInv, mk_quotientSurjInv] at h3
        have h4 := N.sub_mem (N.sub_mem h2 h3) (N.smul_mem (ι h) h1)
        simpa using h4
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_smul]; exact N.add_mem hx hy
      | smul r x _ hx => rw [smul_eq_mul, map_mul, mul_smul]; exact N.smul_mem _ hx
    rw [← mk_quotientSurjInv (ι h), powSmulDerivMem_mk_iff hFF, ← hϖ, ← map_pow]
    exact hJ _ ha
  choose! f hf using hex
  refine ⟨gs.sup f, fun h => ?_⟩
  let R := (powSmulDerivMemSubring (D := D) (N := N) hFF w (gs.sup f)).comap ι
  have hle : Subring.closure ((img : Set A) ∪ (gs : Set A)) ≤ R := by
    rw [Subring.closure_le]
    rintro z (hz | hz)
    · exact powSmulDerivMem_of_le (Nat.zero_le _) (himg z hz)
    · exact powSmulDerivMem_of_le (Finset.le_sup hz) (hf z hz)
  have : h ∈ R := hle (hgen ▸ Subring.mem_top h)
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

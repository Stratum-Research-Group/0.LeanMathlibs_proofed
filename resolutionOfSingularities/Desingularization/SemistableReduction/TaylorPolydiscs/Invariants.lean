import Desingularization.SemistableReduction.TaylorPolydiscs.BinomialDegree
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

noncomputable def invariants (γ : A →ₐ[κ] A[X]) : Subalgebra κ A := AlgHom.equalizer γ (IsScalarTower.toAlgHom κ A A[X])

theorem mem_invariants_iff {x : A} : x ∈ invariants γ ↔ γ x = C x := by
  rw [invariants, AlgHom.mem_equalizer]; rfl

theorem natDegree_lt_of_coeff_eq_zero {P : A[X]} {d : ℕ} (hd : 0 < d) (hle : P.natDegree ≤ d) (hc : P.coeff d = 0) :
    P.natDegree < d := by
  refine lt_of_le_of_ne hle fun h => ?_
  have hlead : P.leadingCoeff = 0 := by rw [leadingCoeff, h, hc]
  rw [leadingCoeff_eq_zero] at hlead
  rw [hlead, natDegree_zero] at h
  omega

theorem mem_of_invariants_subset (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) (T : Subalgebra κ A) (hT : (invariants γ : Set A) ⊆ T) (hST : S ∈ T) :
    ∀ f, f ∈ T := by
  intro f
  induction h : (γ f).natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · refine hT (mem_invariants_iff.2 ?_)
      rw [eq_C_of_natDegree_eq_zero (h.trans hd0), h0]
    obtain ⟨k, hk⟩ := hdvd f
    rw [h] at hk
    set c := (γ f).coeff d
    have hc : c ∈ invariants γ := mem_invariants_iff.2 (apply_coeff_eq_C_of_natDegree_le h0 hH f h.le)
    have hpow : ((γ S) ^ k).natDegree = d := by rw [hS.natDegree_pow, hSd, hk, mul_comm]
    have hpowc : ((γ S) ^ k).coeff d = 1 := by
      have hl := (hS.pow k).leadingCoeff
      rwa [leadingCoeff, hpow] at hl
    have hγ : γ (f - c * S ^ k) = γ f - C c * (γ S) ^ k := by
      rw [map_sub, map_mul, map_pow, mem_invariants_iff.1 hc]
    have hlt : (γ (f - c * S ^ k)).natDegree < d := by
      refine natDegree_lt_of_coeff_eq_zero hdpos ?_ ?_
      · rw [hγ]
        refine (natDegree_sub_le _ _).trans (max_le h.le ?_)
        exact (natDegree_C_mul_le _ _).trans hpow.le
      · rw [hγ, coeff_sub, coeff_C_mul, hpowc, mul_one, sub_self]
    have hmem := ih _ hlt (f - c * S ^ k) rfl
    have e : f = (f - c * S ^ k) + c * S ^ k := by ring
    rw [e]
    exact add_mem hmem (mul_mem (hT hc) (pow_mem hST k))

theorem apply_aeval_eq_comp {S : A} (P : (invariants γ)[X]) :
    γ (aeval S P) = (P.map (invariants γ).val.toRingHom).comp (γ S) := by
  rw [aeval_def, show γ (eval₂ (algebraMap (invariants γ) A) S P) = (γ : A →+* A[X]) (eval₂ (algebraMap (invariants γ) A) S P) from rfl,
    hom_eval₂, comp, eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  exact mem_invariants_iff.1 c.2

theorem eq_zero_of_aeval_eq_zero_of_monic {S : A} (hS : (γ S).Monic) (hSd : 0 < (γ S).natDegree) (P : (invariants γ)[X])
    (hP : aeval S P = 0) : P = 0 := by
  by_contra hP0
  have hm : P.map (invariants γ).val.toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := (invariants γ).val.toRingHom) Subtype.val_injective).2 hP0
  have hlc := leadingCoeff_comp (p := P.map (invariants γ).val.toRingHom) (q := γ S) hSd.ne'
  rw [hS.leadingCoeff, one_pow, mul_one] at hlc
  have hne : γ (aeval S P) ≠ 0 := by
    rw [apply_aeval_eq_comp]
    intro hz
    rw [hz, leadingCoeff_zero] at hlc
    exact leadingCoeff_ne_zero.2 hm hlc.symm
  exact hne (by rw [hP, map_zero])

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

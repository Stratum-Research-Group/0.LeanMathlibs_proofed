import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionDistinguished
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open MvPowerSeries

section

variable {R : Type*} [CommRing R] {σ : Type*}

def CoeffMemSpanPowSubDegree (q : R) (k : ℕ) (f : MvPowerSeries σ R) : Prop :=
  ∀ d : σ →₀ ℕ, coeff d f ∈ Ideal.span {q} ^ (k - d.degree)

theorem coeffMemSpanPowSubDegree_mul_left {q : R} {k : ℕ} (g : MvPowerSeries σ R) {f : MvPowerSeries σ R} (hf : CoeffMemSpanPowSubDegree q k f) :
    CoeffMemSpanPowSubDegree q k (g * f) := by
  classical
  intro d
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.2.degree ≤ d.degree := by rw [← hx, map_add]; omega
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hf x.2))

theorem coeffMemSpanPowSubDegree_mul_C {q : R} {k : ℕ} {f : MvPowerSeries σ R} (hf : CoeffMemSpanPowSubDegree q k f) : CoeffMemSpanPowSubDegree q (k + 1) (f * C q) := by
  intro d
  rw [coeff_mul_C]
  have h := Ideal.mul_mem_mul (hf d) (Ideal.mem_span_singleton_self q)
  rw [← pow_succ] at h
  exact Ideal.pow_le_pow_right (by omega) h

theorem coeffMemSpanPowSubDegree_mul_of_constantCoeff_eq_zero {q : R} {k : ℕ} {f e : MvPowerSeries σ R} (hf : CoeffMemSpanPowSubDegree q k f) (he : constantCoeff e = 0) :
    CoeffMemSpanPowSubDegree q (k + 1) (f * e) := by
  classical
  intro d
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h2 : x.2 = 0
  · rw [h2, coeff_zero_eq_constantCoeff_apply, he, mul_zero]; exact Ideal.zero_mem _
  · have h2' : 1 ≤ x.2.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      exact h2 ((Finsupp.degree_eq_zero_iff _).1 h)
    have : x.1.degree + x.2.degree = d.degree := by rw [← hx, map_add]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hf x.1))

theorem coeffMemSpanPowSubDegree_of_mem_pow (q : R) : ∀ (k : ℕ) (f : MvPowerSeries σ R),
    f ∈ (Ideal.span {C q} ⊔ RingHom.ker (constantCoeff (σ := σ) (R := R))) ^ k → CoeffMemSpanPowSubDegree q k f
  | 0, f, _ => fun d => by simp
  | k + 1, f, hf => by
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun f => CoeffMemSpanPowSubDegree q (k + 1) f) hf ?_ ?_
    · intro a ha b hb
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      have h1 : CoeffMemSpanPowSubDegree q (k + 1) (c * a * C q) := coeffMemSpanPowSubDegree_mul_C (coeffMemSpanPowSubDegree_mul_left c (coeffMemSpanPowSubDegree_of_mem_pow q k a ha))
      have h2 : CoeffMemSpanPowSubDegree q (k + 1) (a * z) := coeffMemSpanPowSubDegree_mul_of_constantCoeff_eq_zero (coeffMemSpanPowSubDegree_of_mem_pow q k a ha) hz
      intro d
      rw [show a * (c * C q + z) = c * a * C q + a * z by ring, map_add]
      exact Ideal.add_mem _ (h1 d) (h2 d)
    · intro a b ha hb d
      rw [map_add]; exact Ideal.add_mem _ (ha d) (hb d)

theorem isHausdorff_span_C_sup_ker_constantCoeff (q : R) (hq : ∀ x : R, (∀ m : ℕ, x ∈ Ideal.span {q} ^ m) → x = 0) :
    IsHausdorff (Ideal.span {C q} ⊔ RingHom.ker (constantCoeff (σ := σ) (R := R))) (MvPowerSeries σ R) := by
  refine ⟨fun f hf => ?_⟩
  have hk : ∀ k : ℕ, f ∈ (Ideal.span {C q} ⊔ RingHom.ker (constantCoeff (σ := σ) (R := R))) ^ k := fun k => by
    have := hf k
    rw [SModEq.sub_mem, sub_zero] at this
    simpa [Ideal.smul_eq_mul, Ideal.mul_top] using this
  ext d
  rw [map_zero]
  apply hq
  intro m
  have := coeffMemSpanPowSubDegree_of_mem_pow q (m + d.degree) f (hk _) d
  rwa [Nat.add_sub_cancel] at this

end

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem wittVector_eq_zero_of_forall_mem_span_p_pow : ∀ x : WittVector p O, (∀ m : ℕ, x ∈ Ideal.span {(p : WittVector p O)} ^ m) → x = 0 := by
  intro x hx
  refine (WittVector.isAdicCompleteIdealSpanP (p := p) (k := O)).toIsHausdorff.haus x fun m => ?_
  rw [SModEq.sub_mem, sub_zero]
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hx m

theorem ringHom_ext_mvPowerSeries_of_coord {n m : ℕ} {S : Type w} [CommRing S] (Ch : StrictLogChart p n S)
    (f g : S →+* MvPowerSeries (Fin m) (WittVector p O)) (ht : ∀ i, f (Ch.coord i) = g (Ch.coord i))
    (h0 : ∀ s, constantCoeff (f s) = constantCoeff (g s)) : f = g := by
  have hH := isHausdorff_span_C_sup_ker_constantCoeff (σ := Fin m) (p : WittVector p O) wittVector_eq_zero_of_forall_mem_span_p_pow
  have hp : ((p : ℕ) : MvPowerSeries (Fin m) (WittVector p O)) ^ 1 ∈
      Ideal.span {C (p : WittVector p O)} ⊔ RingHom.ker (constantCoeff (σ := Fin m) (R := WittVector p O)) := by
    rw [pow_one, ← map_natCast (C (σ := Fin m) (R := WittVector p O))]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hinj := NilpotentLifting.injective_toReductionWithLiftedGenerators (t := fun i => Ch.coord i)
    (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis (show NilpotentLifting.IsPAdicPBasisPair p (fun i => Ch.coord i) from Ch.fpair).2.2) _ hp
    (RingHom.ker (constantCoeff (σ := Fin m) (R := WittVector p O))) le_sup_right
  apply hinj
  refine Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr ?_) (funext ht))
  rw [RingHom.mem_ker, map_sub, h0 s, sub_self]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

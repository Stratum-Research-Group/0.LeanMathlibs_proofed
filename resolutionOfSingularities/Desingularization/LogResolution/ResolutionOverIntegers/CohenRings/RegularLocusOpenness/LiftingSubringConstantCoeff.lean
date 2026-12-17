import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FrobeniusTeichmullerSubring
open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {e : ℕ} {s : Fin e → R}

theorem exists_mem_liftingSubring_eq_mul_p_of_coeff_zero [IsReduced R] (hK : ConstantCoeffZeroDivisibleByP (p := p) s) {x : WittVector p R} (hx : x ∈ liftingSubring p s)
    (h0 : x.coeff 0 = 0) : ∃ z ∈ liftingSubring p s, x = z * p := by
  have hstep : ∀ n, ∃ z ∈ frobeniusTeichmullerSubring p s n, x - z * p ∈ verschiebungIdeal p R (n + 2) := by
    intro n
    obtain ⟨b, hb, hxb⟩ := (mem_liftingSubring_iff s).1 hx (n + 1)
    have hb0 : b.coeff 0 = 0 := by rw [← coeff_zero_eq_of_sub_mem_verschiebungIdeal hxb, h0]
    obtain ⟨z, hz, rfl⟩ := hK n b hb hb0
    exact ⟨z, hz, hxb⟩
  choose z hz hxz using hstep
  have hcauchy : ∀ n m, n ≤ m → z m - z n ∈ verschiebungIdeal p R (n + 1) := by
    intro n m hnm
    apply mem_verschiebungIdeal_of_mul_p_mem_succ
    have : (z m - z n) * p = (x - z n * p) - (x - z m * p) := by ring
    rw [this]
    exact sub_mem (hxz n) (verschiebungIdeal_le_of_le (by omega) (hxz m))
  obtain ⟨L, hL⟩ := exists_sub_mem_verschiebungIdeal_of_cauchy z hcauchy
  refine ⟨L, (mem_liftingSubring_iff s).2 (fun n => ⟨z n, hz n, hL n⟩), ?_⟩
  have : x - L * (p : WittVector p R) = 0 := by
    have h := eq_of_forall_sub_mem_verschiebungIdeal (x := x - L * (p : WittVector p R)) (y := 0) (fun k => ?_)
    · exact h
    · rw [sub_zero]
      have hk : x - L * (p : WittVector p R) =
          (x - z k * (p : WittVector p R)) - (L - z k) * (p : WittVector p R) := by ring
      rw [hk]
      exact verschiebungIdeal_le_of_le (by omega) (sub_mem (hxz k) (mul_p_mem_verschiebungIdeal_succ (hL k)))
  exact sub_eq_zero.1 this

theorem exists_eq_mul_p_pow_of_mem_verschiebungIdeal [IsReduced R] (hK : ConstantCoeffZeroDivisibleByP (p := p) s) :
    ∀ n, ∀ x ∈ liftingSubring p s, x ∈ verschiebungIdeal p R n → ∃ z ∈ liftingSubring p s, x = z * (p : WittVector p R) ^ n := by
  intro n
  induction n with
  | zero => intro x hx _; exact ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx hxv
    have h0 : x.coeff 0 = 0 := mem_verschiebungIdeal_iff.1 hxv 0 (Nat.succ_pos n)
    obtain ⟨z, hz, rfl⟩ := exists_mem_liftingSubring_eq_mul_p_of_coeff_zero hK hx h0
    obtain ⟨w, hw, rfl⟩ := ih z hz (mem_verschiebungIdeal_of_mul_p_mem_succ hxv)
    exact ⟨w, hw, by ring⟩

theorem mem_span_p_pow_smul_top_iff_mem_verschiebungIdeal [IsReduced R] (hK : ConstantCoeffZeroDivisibleByP (p := p) s) (n : ℕ) (x : liftingSubring p s) :
    x ∈ (Ideal.span {(p : liftingSubring p s)} ^ n • ⊤ : Submodule (liftingSubring p s) (liftingSubring p s)) ↔
      (x : WittVector p R) ∈ verschiebungIdeal p R n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, rfl⟩
    have : ((b * (p : liftingSubring p s) ^ n : liftingSubring p s) : WittVector p R) =
        (b : WittVector p R) * (p : WittVector p R) ^ n := by
      push_cast; rfl
    rw [this]
    exact mul_p_pow_mem_verschiebungIdeal _ n
  · intro hx
    obtain ⟨z, hz, hxz⟩ := exists_eq_mul_p_pow_of_mem_verschiebungIdeal hK n x x.2 hx
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    rw [hxz]; push_cast; rfl

theorem eq_zero_of_p_mul_eq_zero [IsReduced R] (a : liftingSubring p s) (h : (p : liftingSubring p s) * a = 0) : a = 0 := by
  have h1 := congrArg (fun z : liftingSubring p s => (z : WittVector p R)) h
  have h3 : (a : WittVector p R) * p = 0 := by
    have : (p : WittVector p R) * a = 0 := by simpa using h1
    rw [mul_comm]; exact this
  exact Subtype.ext (eq_zero_of_mul_p_eq_zero h3)

theorem isAdicComplete_span_p [IsReduced R] (hK : ConstantCoeffZeroDivisibleByP (p := p) s) : IsAdicComplete (Ideal.span {(p : liftingSubring p s)}) (liftingSubring p s) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have : (x : WittVector p R) = 0 := eq_of_forall_sub_mem_verschiebungIdeal (x := (x : WittVector p R)) (y := 0) (fun n => by
      have h := (SModEq.sub_mem.1 (hx n))
      rw [mem_span_p_pow_smul_top_iff_mem_verschiebungIdeal hK] at h
      simpa using h)
    exact Subtype.ext this
  · intro f hf
    have hf' : ∀ m n, m ≤ n → ((f n : liftingSubring p s) : WittVector p R) - f m ∈ verschiebungIdeal p R m := by
      intro m n hmn
      have h := SModEq.sub_mem.1 (hf hmn)
      rw [mem_span_p_pow_smul_top_iff_mem_verschiebungIdeal hK] at h
      have : ((f n : liftingSubring p s) : WittVector p R) - f m = -(((f m - f n : liftingSubring p s)) : WittVector p R) := by
        push_cast; ring
      rw [this]; exact neg_mem h
    let g : ℕ → WittVector p R := fun k => (f (k + 1) : WittVector p R)
    obtain ⟨L, hL⟩ := exists_sub_mem_verschiebungIdeal_of_cauchy g (fun n m hnm => hf' (n + 1) (m + 1) (by omega))
    have hLO : L ∈ liftingSubring p s := by
      refine (mem_liftingSubring_iff s).2 (fun n => ?_)
      obtain ⟨b, hb, hfb⟩ := (mem_liftingSubring_iff s).1 (f (n + 1)).2 n
      refine ⟨b, hb, ?_⟩
      have : L - b = (L - g n) + ((f (n + 1) : WittVector p R) - b) := by simp only [g]; ring
      rw [this]; exact add_mem (hL n) hfb
    refine ⟨⟨L, hLO⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_span_p_pow_smul_top_iff_mem_verschiebungIdeal hK]
    have : ((f n - ⟨L, hLO⟩ : liftingSubring p s) : WittVector p R) =
        -(((f (n + 1) : liftingSubring p s) : WittVector p R) - f n) - (L - g n) := by
      simp only [g]; push_cast; ring
    rw [this]
    exact sub_mem (neg_mem (hf' n (n + 1) (by omega))) (verschiebungIdeal_le_of_le (by omega) (hL n))

variable (p s) in
noncomputable def constantCoeff : liftingSubring p s →+* R := (WittVector.constantCoeff).comp (liftingSubring p s).subtype

theorem constantCoeff_apply (x : liftingSubring p s) : constantCoeff p s x = (x : WittVector p R).coeff 0 := by
  simp [constantCoeff, WittVector.constantCoeff_apply]

theorem constantCoeff_surjective (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) : Function.Surjective (constantCoeff p s) := fun c => by
  obtain ⟨x, hx, hc⟩ := exists_mem_liftingSubring_coeff_zero_eq hC c
  exact ⟨⟨x, hx⟩, by rw [constantCoeff_apply]; exact hc⟩

theorem ker_constantCoeff_eq_span_p [IsReduced R] (hK : ConstantCoeffZeroDivisibleByP (p := p) s) : RingHom.ker (constantCoeff p s) = Ideal.span {(p : liftingSubring p s)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton', constantCoeff_apply]
  constructor
  · intro h
    obtain ⟨z, hz, hxz⟩ := exists_mem_liftingSubring_eq_mul_p_of_coeff_zero hK x.2 h
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    rw [hxz]; push_cast; rfl
  · rintro ⟨b, rfl⟩
    have := (constantCoeff p s).map_mul b p
    rw [constantCoeff_apply] at this
    rw [this, map_natCast, CharP.cast_eq_zero, mul_zero]

noncomputable def quotientSpanPEquiv [IsReduced R] (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (hK : ConstantCoeffZeroDivisibleByP (p := p) s) :
    liftingSubring p s ⧸ Ideal.span {(p : liftingSubring p s)} ≃+* R :=
  (Ideal.quotEquivOfEq (ker_constantCoeff_eq_span_p hK).symm).trans (RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective hC))

theorem quotientSpanPEquiv_mk [IsReduced R] (hC : ConstantCoeffSurjectiveOnSubrings (p := p) s) (hK : ConstantCoeffZeroDivisibleByP (p := p) s) (x : liftingSubring p s) :
    quotientSpanPEquiv hC hK (Ideal.Quotient.mk _ x) = (x : WittVector p R).coeff 0 := by
  rw [← constantCoeff_apply]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

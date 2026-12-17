import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointLiftRadius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem mk_mem_span_mk_iff (ξ z y : WittVector p O) :
    Ideal.Quotient.mk (Ideal.span {ξ}) y ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) z} ↔
      y ∈ Ideal.span ({z, ξ} : Set (WittVector p O)) := by
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc' : c * z - y ∈ Ideal.span {ξ} := by
      rw [← Ideal.Quotient.eq, map_mul]; exact hc
    have : y = c * z - (c * z - y) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.span_mono (Set.subset_insert _ _) hc')
  · intro hy
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hy
    refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ c, ?_⟩
    rw [← map_mul, ← hcd, map_add, map_mul (Ideal.Quotient.mk _) d,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ), mul_zero, add_zero]

theorem sub_mem_span_of_coord_sub_mem_span (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (C : StrictLogChart p n S) (f g : S →+* WittVector p O)
    (ht : ∀ i, f (C.coord i) - g (C.coord i) ∈ Ideal.span {ξ}) (c : O) (hc : V.v c < 1)
    (hpc : (p : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)))
    (hs : ∀ s, f s - g s ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    ∀ s, f s - g s ∈ Ideal.span {ξ} := by
  obtain ⟨hT, -, -, hle, hzero, -⟩ := hN ξ hξ
  set mk : WittVector p O →+* WittVector p O ⧸ Ideal.span {ξ} := Ideal.Quotient.mk _ with hmk
  set dd : Ideal (WittVector p O ⧸ Ideal.span {ξ}) := Ideal.span {mk (WittVector.teichmuller p c)} with hdd
  have hpow : ∀ (y : WittVector p O) (k : ℕ), mk y ∈ dd ^ k → untiltNorm V ξ y ≤ V.v c ^ k := by
    intro y k hy
    rw [hdd, Ideal.span_singleton_pow, ← map_pow, ← map_pow, mk_mem_span_mk_iff] at hy
    rw [← map_pow]; exact (hle _ _).2 hy
  have hH : IsHausdorff dd (WittVector p O ⧸ Ideal.span {ξ}) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hk : ∀ k : ℕ, Ideal.Quotient.mk _ y ∈ dd ^ k := fun k => by
      have := hx k
      rw [SModEq.sub_mem, sub_zero] at this
      simpa [Ideal.smul_eq_mul, Ideal.mul_top] using this
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hzero]
    by_contra hne
    obtain ⟨k, hk'⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hc
    exact absurd hk' (not_lt.2 (hpow y k (hk k)))
  have hp : ((p : ℕ) : WittVector p O ⧸ Ideal.span {ξ}) ^ 1 ∈ dd := by
    rw [pow_one, ← map_natCast mk, hdd, mk_mem_span_mk_iff]; exact hpc
  have hinj := NilpotentLifting.injective_toReductionWithLiftedGenerators (t := fun i => C.coord i)
    (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis (show NilpotentLifting.IsPAdicPBasisPair p (fun i => C.coord i) from C.fpair).2.2) dd hp dd le_rfl
  have hFG : mk.comp f = mk.comp g := by
    apply hinj
    refine Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr ?_) (funext fun i => ?_))
    · show mk (f s) - mk (g s) ∈ dd
      rw [← map_sub, hdd, mk_mem_span_mk_iff]; exact hs s
    · show mk (f (C.coord i)) = mk (g (C.coord i))
      exact Ideal.Quotient.eq.mpr (ht i)
  intro s
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun hFG s)

theorem natCast_mem_span_teichmuller_of_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (a : O) (w : WittVector p O) (hw : IsUnit w)
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) (c : O) (hac : V.v a ≤ V.v c) :
    (p : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  obtain ⟨d, hd⟩ := V.dvd_of_le a c hac
  obtain ⟨u, hu⟩ := hw.exists_left_inv
  refine Ideal.mem_span_pair.2 ⟨-(u * WittVector.teichmuller p d), u, ?_⟩
  rw [hξ, hd, map_mul]
  linear_combination (p : WittVector p O) * hu

theorem exists_sub_mem_span_of_isNear {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j j' : S →+* WittVector p O} (h : IsNear V C j j') :
    ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s, j' s - j s ∈
      Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O)) := by
  obtain ⟨ϖ, hϖ, hs⟩ := h
  refine ⟨ϖ, hϖ, fun s => ?_⟩
  have := hs s
  rw [RingHom.comp_apply, ← map_sub, mk_mem_span_mk_iff] at this
  exact this

theorem isNear_of_sub_mem_span {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j j' : S →+* WittVector p O} (ϖ : O)
    (hϖ : V.v ϖ < 1) (hs : ∀ s, j' s - j s ∈
      Ideal.span ({WittVector.teichmuller p ϖ, j' (C.definingEquation p)} : Set (WittVector p O))) : IsNear V C j j' := by
  refine ⟨ϖ, hϖ, fun s => ?_⟩
  rw [RingHom.comp_apply, ← map_sub, mk_mem_span_mk_iff]
  exact hs s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

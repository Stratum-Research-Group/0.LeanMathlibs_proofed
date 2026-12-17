import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.WittVectorTeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace HasTeichmullerApproximation

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation WittVector NNReal

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def realValuationNorm (V : PerfectCompleteValuation p O) : ValuationRingNorm O where
  v := fun x => (V.v x : ℝ)
  nonneg := fun x => (V.v x).2
  le_one := fun x => by exact_mod_cast V.le_one x
  mul := fun x y => by simp [map_mul]
  add := fun x y => by rw [← NNReal.coe_max]; exact_mod_cast V.v.map_add x y
  neg := fun x => by simp [Valuation.map_neg]
  dvd := fun x y h => V.dvd_of_le y x (by exact_mod_cast h)

theorem isDomain_of_perfectCompleteValuation (V : PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one hp.out.one_lt.ne'
  have : NoZeroDivisors O := ⟨fun {a b} h => by
    have h' := congrArg V.v h
    rw [map_mul, map_zero] at h'
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl (V.eq_zero _ h1)
    · exact Or.inr (V.eq_zero _ h1)⟩
  exact NoZeroDivisors.to_isDomain O

variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_le_of_mem_span {ξ x : WittVector p O} {c : O}
    (h : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    untiltNorm V ξ x ≤ V.v c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, h, rfl⟩

theorem valuation_image_mem_span_nonempty (ξ x : WittVector p O) :
    ((fun c => V.v c) '' {c : O | x ∈ Ideal.span
      ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}).Nonempty := by
  refine ⟨V.v 1, 1, ?_, rfl⟩
  have h1 : WittVector.teichmuller p (1 : O) ∈
      Ideal.span ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have := Ideal.mul_mem_left _ x h1
  simpa using this

theorem untiltNorm_add_mul (ξ x s : WittVector p O) : untiltNorm V ξ (x + ξ * s) = untiltNorm V ξ x := by
  unfold untiltNorm
  congr 2
  ext c
  have hξ : ξ * s ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact (Submodule.add_mem_iff_left _ hξ)

theorem untiltNorm_p_mul_le_of_teichmuller_dvd (ξ D : WittVector p O) (b : O)
    (hb : WittVector.teichmuller p b ∣ D) :
    untiltNorm V ξ ((p : WittVector p O) * D) ≤ untiltNorm V ξ (p : WittVector p O) * V.v b := by
  obtain ⟨s, rfl⟩ := hb
  have key : ∀ c : O, (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) →
      (p : WittVector p O) * (WittVector.teichmuller p b * s) ∈
        Ideal.span ({WittVector.teichmuller p (c * b), ξ} : Set (WittVector p O)) := by
    intro c hc
    obtain ⟨α, β, h⟩ := Ideal.mem_span_pair.mp hc
    refine Ideal.mem_span_pair.mpr ⟨α * s, β * (WittVector.teichmuller p b * s), ?_⟩
    rw [map_mul, ← h]; ring
  by_cases hb0 : V.v b = 0
  · have : b = 0 := V.eq_zero _ hb0
    subst this
    have hz : (p : WittVector p O) * (WittVector.teichmuller p (0 : O) * s) ∈
        Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) := by
      simp
    have := untiltNorm_le_of_mem_span V hz
    rw [hb0, mul_zero]; simpa [teichmuller_zero] using this
  · have hpos : 0 < V.v b := pos_iff_ne_zero.mpr hb0
    rw [← div_le_iff₀ hpos]
    refine le_csInf (valuation_image_mem_span_nonempty V ξ _) ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [div_le_iff₀ hpos, ← map_mul]
    exact untiltNorm_le_of_mem_span V (key c hc)

theorem untiltNorm_p_mul_le_mul_wittDigitNorm [IsDomain O] (ξ D : WittVector p O) :
    (untiltNorm V ξ ((p : WittVector p O) * D) : ℝ) ≤
      untiltNorm V ξ (p : WittVector p O) * wittDigitNorm p (realValuationNorm V) D := by
  apply le_mul_wittDigitNorm (untiltNorm V ξ (p : WittVector p O)).2
  intro a ha
  exact_mod_cast untiltNorm_p_mul_le_of_teichmuller_dvd V ξ D a ha

theorem approximationSeq_succ {R B : Type*} [CommRing R] [CommRing B] (S : TeichmullerDecomposition R B) (f : B) (G z0 : R) (n : ℕ) :
    S.approximationSeq f (-G) z0 n - S.approximationSeq f (-G) z0 (n + 1) = S.d (S.approximationSeq f (-G) z0 n) * (S.p - S.teich f * G) := by
  have hz := S.decomp (S.approximationSeq f (-G) z0 n)
  simp only [TeichmullerDecomposition.approximationSeq]
  linear_combination hz

theorem sub_approximationSeq_mem_span {R B : Type*} [CommRing R] [CommRing B] (S : TeichmullerDecomposition R B) (f : B) (G z0 : R) (n : ℕ) :
    z0 - S.approximationSeq f (-G) z0 n ∈ Ideal.span {S.p - S.teich f * G} := by
  induction n with
  | zero => simp [TeichmullerDecomposition.approximationSeq]
  | succ n ih =>
    have h : z0 - S.approximationSeq f (-G) z0 (n + 1)
        = (z0 - S.approximationSeq f (-G) z0 n) + (S.approximationSeq f (-G) z0 n - S.approximationSeq f (-G) z0 (n + 1)) := by ring
    rw [h, approximationSeq_succ]
    exact Ideal.add_mem _ ih (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

end HasTeichmullerApproximation

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation WittVector NNReal Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation in
theorem hasTeichmullerApproximation (V : PerfectCompleteValuation p O) : HasTeichmullerApproximation V := by
  intro Bb _ _ _ f G z m
  have := isDomain_of_perfectCompleteValuation V
  let S := wittTeichmullerDecomposition p (R := Bb)
  refine ⟨S.red (S.approximationSeq f (-G) z m), ?_⟩
  intro τ hτ
  set c := S.red (S.approximationSeq f (-G) z m) with hc
  set zm := S.approximationSeq f (-G) z m with hzm
  have hξ : WittVector.map τ ((p : WittVector p Bb) - teichmuller p f * G)
      = (p : WittVector p O) - WittVector.teichmuller p (τ f) * WittVector.map τ G := by
    rw [map_sub, map_mul, map_natCast, map_teichmuller]
  refine ⟨by rw [hξ]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V _ _ hτ, ?_⟩
  set ξ := WittVector.map τ ((p : WittVector p Bb) - teichmuller p f * G) with hξdef
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (sub_approximationSeq_mem_span S f G z m)
  have hdec := S.decomp zm
  have hFF : S.p - S.teich f * G = (p : WittVector p Bb) - teichmuller p f * G := rfl
  have hS : S.teich (S.red zm) = teichmuller p c := rfl
  have hSp : S.p = (p : WittVector p Bb) := rfl
  have hzc : z - teichmuller p c = ((p : WittVector p Bb) - teichmuller p f * G) * s
      + (p : WittVector p Bb) * S.d zm := by
    rw [← hFF, ← hS, ← hSp]; linear_combination hs.symm + hdec
  have himg : WittVector.map τ z - WittVector.teichmuller p (τ c)
      = (p : WittVector p O) * WittVector.map τ (S.d zm) + ξ * WittVector.map τ s := by
    have := congrArg (WittVector.map τ) hzc
    rw [map_sub, map_teichmuller, map_add, map_mul, map_mul, map_natCast] at this
    rw [this, hξdef]; ring
  rw [himg, untiltNorm_add_mul]
  let N := comapWittVectorNorms p (realValuationNorm V) τ
  have hb := N.norm_approximationSeq_le_max f (-G) z (V.v (τ f) : ℝ) (V.v (τ f)).2 (by exact_mod_cast hτ) le_rfl
    (wittDigitNorm_le_one _) (wittDigitNorm_le_one _) m
  have hd : N.nA (S.d zm) ≤ N.nA zm := N.nA_d zm
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_max, NNReal.coe_pow]
  calc (untiltNorm V ξ ((p : WittVector p O) * WittVector.map τ (S.d zm)) : ℝ)
      ≤ untiltNorm V ξ (p : WittVector p O) * wittDigitNorm p (realValuationNorm V) (WittVector.map τ (S.d zm)) :=
        untiltNorm_p_mul_le_mul_wittDigitNorm V ξ _
    _ ≤ untiltNorm V ξ (p : WittVector p O) * max (V.v (τ c) : ℝ) ((V.v (τ f) : ℝ) ^ m) := by
      apply mul_le_mul_of_nonneg_left _ (untiltNorm V ξ (p : WittVector p O)).2
      rw [max_comm]
      exact hd.trans hb

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

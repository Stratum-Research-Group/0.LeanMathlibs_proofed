import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltDomain

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have h10 : (0 : O) ≠ 1 := by
    intro h
    have := congrArg V.v h
    simp at this
  have : Nontrivial O := ⟨⟨0, 1, h10⟩⟩
  have : NoZeroDivisors O := ⟨fun {a b} h => by
    have := congrArg V.v h
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Or.inl (V.eq_zero _ h1)
    · exact Or.inr (V.eq_zero _ h1)⟩
  exact NoZeroDivisors.to_isDomain O

theorem v_le_of_dvd (V : PerfectCompleteValuation p O) {c d : O} (h : d ∣ c) : V.v c ≤ V.v d := by
  obtain ⟨k, rfl⟩ := h
  rw [map_mul]
  exact mul_le_of_le_one_right zero_le (V.le_one k)

theorem isUnit_coeff_zero {w : WittVector p O} (h : IsUnit w) : IsUnit (w.coeff 0) := by
  simpa [WittVector.constantCoeff_apply] using
    (WittVector.constantCoeff : WittVector p O →+* O).isUnit_map h

theorem v_le_of_teichmuller_mul_mem_of_le (V : PerfectCompleteValuation p O) {a d c : O} {u w : WittVector p O} (hw : IsUnit w)
    (hda : V.v a ≤ V.v d)
    (h : WittVector.teichmuller p c * w ∈ Ideal.span ({WittVector.teichmuller p d,
      WittVector.teichmuller p a + (p : WittVector p O) * u} : Set (WittVector p O))) :
    V.v c ≤ V.v d := by
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 h
  have h0 := congrArg (fun z : WittVector p O => z.coeff 0) hxy
  simp only [WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.teichmuller_coeff_zero, WittVector.coeff_p_zero, zero_mul, add_zero] at h0
  have hd : d ∣ a := V.dvd_of_le a d hda
  have h1 : d ∣ c * w.coeff 0 := h0 ▸ dvd_add (dvd_mul_left d _) (hd.mul_left _)
  exact v_le_of_dvd V ((isUnit_coeff_zero hw).dvd_mul_right.1 h1)

theorem exists_eq_teichmuller_mul_of_p_mul_eq (V : PerfectCompleteValuation p O) {a : O} (ha : a ≠ 0) {z m : WittVector p O}
    (h : (p : WittVector p O) * z = WittVector.teichmuller p a * m) :
    ∃ t, z = WittVector.teichmuller p a * t := by
  have := isDomain V
  have h0 := congrArg (fun x : WittVector p O => x.coeff 0) h
  simp only [WittVector.mul_coeff_zero, WittVector.coeff_p_zero, zero_mul,
    WittVector.teichmuller_coeff_zero] at h0
  have hm0 : m.coeff 0 = 0 := (mul_eq_zero.1 h0.symm).resolve_left ha
  obtain ⟨m', hm'⟩ :=
    Ideal.mem_span_singleton.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero m).2 hm0)
  refine ⟨m', ?_⟩
  have hp : (p : WittVector p O) ≠ 0 := WittVector.p_nonzero p O
  apply mul_left_cancel₀ hp
  rw [h, hm']
  ring

theorem teichmuller_mul_mem_span_of_teichmuller_mul_mem_span (V : PerfectCompleteValuation p O) {a c' d' : O} (ha : a ≠ 0) {u w : WittVector p O}
    (hu : IsUnit u)
    (h : WittVector.teichmuller p (a * c') * w ∈ Ideal.span ({WittVector.teichmuller p (a * d'),
      WittVector.teichmuller p a + (p : WittVector p O) * u} : Set (WittVector p O))) :
    WittVector.teichmuller p c' * w ∈ Ideal.span ({WittVector.teichmuller p d',
      WittVector.teichmuller p a + (p : WittVector p O) * u} : Set (WittVector p O)) := by
  have := isDomain V
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 h
  simp only [map_mul] at hxy
  have key : (p : WittVector p O) * (u * y) = WittVector.teichmuller p a *
      (WittVector.teichmuller p c' * w - x * WittVector.teichmuller p d' - y) := by
    linear_combination hxy
  obtain ⟨t, ht⟩ := exists_eq_teichmuller_mul_of_p_mul_eq V ha key
  obtain ⟨ui, hui⟩ := hu.exists_left_inv
  have hy : y = WittVector.teichmuller p a * (ui * t) := by
    calc y = (ui * u) * y := by rw [hui, one_mul]
      _ = ui * (u * y) := by ring
      _ = WittVector.teichmuller p a * (ui * t) := by rw [ht]; ring
  have hTa : WittVector.teichmuller p a ≠ 0 := by
    intro h0
    have := congrArg (fun z : WittVector p O => z.coeff 0) h0
    simp only [WittVector.teichmuller_coeff_zero, WittVector.zero_coeff] at this
    exact ha this
  rw [hy] at hxy
  refine Ideal.mem_span_pair.2 ⟨x, ui * t, ?_⟩
  apply mul_left_cancel₀ hTa
  linear_combination hxy

theorem v_le_of_teichmuller_mul_mem_of_pow_le (V : PerfectCompleteValuation p O) {a : O} {u : WittVector p O} (hu : IsUnit u) :
    ∀ n : ℕ, ∀ (c d : O) (w : WittVector p O), IsUnit w → V.v a ^ n ≤ V.v d →
      WittVector.teichmuller p c * w ∈ Ideal.span ({WittVector.teichmuller p d,
        WittVector.teichmuller p a + (p : WittVector p O) * u} : Set (WittVector p O)) →
      V.v c ≤ V.v d := by
  intro n
  induction n with
  | zero =>
    intro c d w hw hd h
    rw [pow_zero] at hd
    exact v_le_of_teichmuller_mul_mem_of_le V hw ((V.le_one a).trans hd) h
  | succ n ih =>
    intro c d w hw hd h
    by_cases hda : V.v a ≤ V.v d
    · exact v_le_of_teichmuller_mul_mem_of_le V hw hda h
    push Not at hda
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hda
      exact (not_lt.2 zero_le) hda
    have hapos : 0 < V.v a := pos_iff_ne_zero.2 (fun h0 => ha0 (V.eq_zero a h0))
    obtain ⟨d', rfl⟩ := V.dvd_of_le d a hda.le
    have hca : V.v c ≤ V.v a := by
      have h' : WittVector.teichmuller p c * w ∈ Ideal.span ({WittVector.teichmuller p a,
          WittVector.teichmuller p a + (p : WittVector p O) * u} : Set (WittVector p O)) := by
        obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 h
        exact Ideal.mem_span_pair.2
          ⟨x * WittVector.teichmuller p d', y, by rw [← hxy, map_mul]; ring⟩
      exact v_le_of_teichmuller_mul_mem_of_le V hw le_rfl h'
    obtain ⟨c', rfl⟩ := V.dvd_of_le c a hca
    have h2 := teichmuller_mul_mem_span_of_teichmuller_mul_mem_span V ha0 hu h
    have hd' : V.v a ^ n ≤ V.v d' := by
      rw [map_mul, pow_succ'] at hd
      exact le_of_mul_le_mul_left hd hapos
    have := ih c' d' w hw hd' h2
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left this zero_le

theorem exists_pow_v_le (V : PerfectCompleteValuation p O) {a d : O} (ha : V.v a < 1) (hd : d ≠ 0) :
    ∃ n : ℕ, V.v a ^ n ≤ V.v d := by
  have hpos : 0 < V.v d := pos_iff_ne_zero.2 (fun h => hd (V.eq_zero d h))
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos ha
  exact ⟨n, hn.le⟩

end UntiltDomain

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltDomain in
theorem valLeOfTeichmullerMulUnitMem (V : PerfectCompleteValuation p O) : ValLeOfTeichmullerMulUnitMem V := by
  rintro ξ ⟨a, u, ha1, hu, rfl⟩ c d w hw h
  by_cases hd0 : d = 0
  · subst hd0
    by_contra hlt
    push Not at hlt
    rw [map_zero] at hlt
    obtain ⟨e, he⟩ := V.exists_val (V.v c / 2) (half_pos hlt)
      ((NNReal.half_le_self (V.v c)).trans (V.le_one c))
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at he
      exact (half_pos hlt).ne' he.symm
    obtain ⟨n, hn⟩ := exists_pow_v_le V ha1 he0
    have h' : WittVector.teichmuller p c * w ∈ Ideal.span ({WittVector.teichmuller p e,
        WittVector.teichmuller p a + (p : WittVector p O) * u} : Set (WittVector p O)) := by
      obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 h
      refine Ideal.mem_span_pair.2 ⟨0, y, ?_⟩
      rw [← hxy, WittVector.teichmuller_zero]
      ring
    have := v_le_of_teichmuller_mul_mem_of_pow_le V hu n c e w hw hn h'
    rw [he] at this
    exact (not_le.2 (half_lt_self hlt)) this
  · obtain ⟨n, hn⟩ := exists_pow_v_le V ha1 hd0
    exact v_le_of_teichmuller_mul_mem_of_pow_le V hu n c d w hw hn h

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

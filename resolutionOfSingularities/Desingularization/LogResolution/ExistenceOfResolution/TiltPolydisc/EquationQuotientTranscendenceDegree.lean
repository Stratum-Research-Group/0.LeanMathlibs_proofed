import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DimensionFormula
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.RegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EquationQuotientTranscendenceDegree
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.trdeg_equationQuotient_eq (p : ℕ) [hp : Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TrdegPreservedAtBoundaryPrime.{u} p := by
  intro Λ _ M _ n S S' B _ _ _ _ _ _ _ C C' Φ β z hftS hftS' hΦFF hΦx hFFprime hpprime hpFF hp'prime hz hpz hxz
    _ hpside _ hβunit hβfrac hβker
  obtain ⟨v, hv, hvFF⟩ := hΦFF
  obtain ⟨w, hw, hwx⟩ := hΦx
  haveI := hz
  set q : Ideal S := z.comap Φ.toRingHom with hqdef
  haveI hqprime : q.IsPrime := Ideal.IsPrime.comap _
  have hpq : (p : S) ∈ q := by
    show Φ (p : S) ∈ z
    rw [map_natCast]; exact hpz
  have hxq : (∏ i, C.coord i ^ C.α i) ∈ q := by
    show Φ _ ∈ z
    rw [hwx]; exact z.mul_mem_right _ hxz
  have hFFq : C.equation p ∈ q := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.equation_mem_of_p_mem_of_monomial_mem C p q hpq hxq
  have hFF'z : C'.equation p ∈ z := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.equation_mem_of_p_mem_of_monomial_mem C' p z hpz hxz
  have hβp : β (p : S') ≠ 0 := by
    intro hβ0
    obtain ⟨m, hm, hmp⟩ := (hβker _).mp hβ0
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmp
    have hFF'p : ∃ m'' : S', m'' ∉ z ∧ m'' * C'.equation p ∈ Ideal.span {(p : S')} := by
      have hmem : a * C'.equation p ∈ Ideal.span {(p : S')} := by
        rw [ha]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      rcases hp'prime.mem_or_mem hmem with h | h
      · exfalso
        obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp h
        have h0 : (p : S') * (m - a' * C'.equation p) = 0 := by
          rw [mul_sub, mul_comm (p : S') m, ← ha, ← ha']; ring
        have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.eq_zero_of_p_mul_eq_zero M C' hftS' p _ h0
        rw [sub_eq_zero] at this
        exact hm (this ▸ z.mul_mem_left _ hFF'z)
      · exact ⟨1, fun h1 => hz.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by rw [one_mul]; exact h⟩
    obtain ⟨m'', hm'', hm''p⟩ := hFF'p
    have hFFp : C.equation p ∈ Ideal.span {(p : S)} := by
      apply hpside
      refine ⟨m'', hm'', ?_⟩
      rw [hvFF, mul_left_comm]
      exact Ideal.mul_mem_left _ _ hm''p
    obtain ⟨a0, ha0⟩ := Ideal.mem_span_singleton'.mp hFFp
    have hmem : a0 * (p : S) ∈ Ideal.span {C.equation p} := by
      rw [ha0]; exact Ideal.mem_span_singleton_self _
    rcases hFFprime.mem_or_mem hmem with h | h
    · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h
      have h0 : 1 * (C.equation p * (1 - b * p)) = 0 := by
        rw [one_mul, mul_sub, mul_one]
        nth_rewrite 1 [← ha0]
        rw [← hb]; ring
      obtain ⟨m1, hm1, hm1e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_mul_eq_zero_of_equation_mul M C hftS p q hxq _
        ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h1), h0⟩
      have h1 : 1 - b * p ∈ q :=
        ((Ideal.IsPrime.mem_or_mem ‹_› (hm1e ▸ q.zero_mem)).resolve_left hm1)
      have : (1 : S) ∈ q := by
        have := q.add_mem h1 (q.mul_mem_left b hpq)
        rwa [sub_add_cancel] at this
      exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr this)
    · exact hpFF (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hβunit' : ∀ m ∉ z, β m ≠ 0 := fun m hm => (hβunit m hm).ne_zero
  have hinjB := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraMap_injective_of_p_ne_zero M C' p z hpz hxz β (fun y hy => (hβker y).mp hy) hβp
  have htrB := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.trdeg_eq_dim_sub_one M C' hftS' p z hpz hxz β hβker hβunit' hβfrac hβp
  haveI : IsDomain (S ⧸ Ideal.span {C.equation p}) := Ideal.Quotient.isDomain _
  have hFFle : Ideal.span {C.equation p} ≤ q := (Ideal.span_singleton_le_iff_mem q).mpr hFFq
  have hkerS : ∀ y, Ideal.Quotient.mkₐ Λ (Ideal.span {C.equation p}) y = 0 ↔
      ∃ m ∉ q, m * y ∈ Ideal.span {C.equation p} := by
    intro y
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      exact ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h1),
        by rw [one_mul]; exact h⟩
    · rintro ⟨m, hm, hmy⟩
      exact (hFFprime.mem_or_mem hmy).resolve_left (fun h => hm (hFFle h))
  have hunitS : ∀ m ∉ q, Ideal.Quotient.mkₐ Λ (Ideal.span {C.equation p}) m ≠ 0 := by
    intro m hm h
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h
    exact hm (hFFle h)
  have hfracS : ∀ b : S ⧸ Ideal.span {C.equation p}, ∃ y m : S, m ∉ q ∧
      Ideal.Quotient.mkₐ Λ (Ideal.span {C.equation p}) m * b =
        Ideal.Quotient.mkₐ Λ (Ideal.span {C.equation p}) y := by
    intro b
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨y, 1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
  have hpS : Ideal.Quotient.mkₐ Λ (Ideal.span {C.equation p}) (p : S) ≠ 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk]; exact hpFF
  have htrS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.trdeg_eq_dim_sub_one M C hftS p q hpq hxq (Ideal.Quotient.mkₐ Λ (Ideal.span {C.equation p}))
    hkerS hunitS hfracS hpS
  exact ⟨hβp, hinjB, htrS.trans htrB.symm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EquationQuotientTranscendenceDegree

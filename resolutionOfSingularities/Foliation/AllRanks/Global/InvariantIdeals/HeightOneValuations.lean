import Foliation.AllRanks.Global.InvariantIdeals.InvertibleIdealsInvariant

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals
open Statement.CompleteModels

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1000000 in
theorem exists_heightOne_divisorial_not_mem [CharZero k] (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) {x : E} (hxF : x ∈ fractionFieldIn C) (hx : x ∉ C) :
    ∃ Q : Ideal C, Q.IsPrime ∧ Q.height = 1 ∧ ∃ ν : AddValuation (fractionFieldIn C) (WithTop ℤ),
      IsDivisorial k ν ∧ valuationRingIn (fractionFieldIn C) ν = (localizationAt C Q : Set E) ∧ x ∉ localizationAt C Q := by
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hAch := isChart_chartInFraction C hfg hnorm
  set A := chartInFraction C with hAdef
  set xK : fractionFieldIn C := ⟨x, hxF⟩ with hxK
  have hxA : xK ∉ A := hx
  obtain ⟨P, hP, hPh, hdvr, hxP⟩ := exists_heightOne_prime_not_mem_localizationAt hAch hxA
  haveI := hdvr
  have hfracL : ∀ y : fractionFieldIn C, ∃ p ∈ localizationAt A P, ∃ q ∈ localizationAt A P, q ≠ 0 ∧ y = p / q := by
    intro y
    obtain ⟨p, hp, q, hq, hq0, hy⟩ := hAch.2.1 y
    exact ⟨p, self_le_localizationAt A P hp, q, self_le_localizationAt A P hq, hq0, hy⟩
  obtain ⟨ν, hν⟩ := Curves.GlobalStep.exists_isNormalizedValuationOf_of_isDVR (localizationAt A P) hfracL
  have hAc := hb.chart hAch
  have hdiv : IsDivisorial k ν := ⟨Curves.GlobalStep.val_algebraMap_eq_zero_of_isNormalizedValuationOf hν, hν.2, A, hAch.1, hAc.2.2.1, hAch.2.1, P, hP, hPh,
    by rw [hν.1, Curves.GlobalStep.localizationSet_eq_localizationAt hP]⟩
  let e : A ≃+* C :=
    { toFun := fun z => ⟨((z : fractionFieldIn C) : E), z.2⟩
      invFun := fun w => ⟨⟨w, mem_fractionFieldIn_of_mem C w.2⟩, w.2⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  set Q : Ideal C := P.comap e.symm with hQ
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQh : Q.height = 1 := by rw [hQ, RingEquiv.height_comap]; exact hPh
  have hO' : valuationRingIn (fractionFieldIn C) ν = (localizationAt C Q : Set E) := by
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      have h1 : (⟨z, hz⟩ : fractionFieldIn C) ∈ localizationAt A P := by
        have : (⟨z, hz⟩ : fractionFieldIn C) ∈ {f : fractionFieldIn C | 0 ≤ ν f} := hv
        rw [hν.1] at this; exact this
      obtain ⟨p, q, hq, hpq⟩ := (mem_localizationAt_iff_div hP).1 h1
      rw [SetLike.mem_coe, mem_localizationAt_iff_div hQp]
      refine ⟨e p, e q, ?_, ?_⟩
      · intro h
        rw [hQ, Ideal.mem_comap, RingEquiv.symm_apply_apply] at h
        exact hq h
      · have := congrArg Subtype.val hpq
        show z = ((p : fractionFieldIn C) : E) / ((q : fractionFieldIn C) : E)
        simpa using this
    · intro hz
      rw [SetLike.mem_coe, mem_localizationAt_iff_div hQp] at hz
      obtain ⟨p, q, hq, rfl⟩ := hz
      have hzF : ((p : E) / q) ∈ fractionFieldIn C := div_mem (mem_fractionFieldIn_of_mem C p.2) (mem_fractionFieldIn_of_mem C q.2)
      refine ⟨hzF, ?_⟩
      have h1 : (⟨(p : E) / q, hzF⟩ : fractionFieldIn C) ∈ localizationAt A P := by
        rw [mem_localizationAt_iff_div hP]
        refine ⟨e.symm p, e.symm q, ?_, ?_⟩
        · intro h; exact hq (by rw [hQ, Ideal.mem_comap]; exact h)
        · apply Subtype.ext
          simp [e]
      have : (⟨(p : E) / q, hzF⟩ : fractionFieldIn C) ∈ {f : fractionFieldIn C | 0 ≤ ν f} := by rw [hν.1]; exact h1
      exact this
  refine ⟨Q, hQp, hQh, ν, hdiv, hO', fun hxQ => hxP ?_⟩
  have h2 : x ∈ valuationRingIn (fractionFieldIn C) ν := by rw [hO']; exact hxQ
  obtain ⟨h', hv⟩ := h2
  have : xK ∈ {f : fractionFieldIn C | 0 ≤ ν f} := hv
  rw [hν.1] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem mem_valuationLogDerivations_of_heightOne [CharZero k] (C : Subalgebra k E) (P : Set E) (hPC : P ⊆ C)
    (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (Q : Ideal C) (hQ : Q.IsPrime) (hPQ : ∀ f (hf : f ∈ C), f ∈ P → (⟨f, hf⟩ : C) ∈ Q)
    (hO : valuationRingIn (fractionFieldIn C) μ = (localizationAt C Q : Set E)) (hP0 : ∃ f ∈ P, f ≠ 0)
    (θ : Derivation k E E) (hθC : ∀ c ∈ C, θ c ∈ C) (hθP : ∀ x ∈ C, x ∈ spanIn C P → θ x ∈ spanIn C P) :
    θ ∈ valuationLogDerivations (fractionFieldIn C) μ := by
  classical
  have memO : ∀ x (hx : x ∈ fractionFieldIn C), 0 ≤ μ ⟨x, hx⟩ ↔ x ∈ localizationAt C Q := by
    intro x hx
    constructor
    · intro h
      have h' : x ∈ valuationRingIn (fractionFieldIn C) μ := ⟨hx, h⟩
      rw [hO] at h'; exact h'
    · intro h
      have h' : x ∈ (localizationAt C Q : Set E) := h
      rw [← hO] at h'
      obtain ⟨h'', hv⟩ := h'
      exact hv
  have hθO : ∀ x ∈ localizationAt C Q, θ x ∈ localizationAt C Q := derivation_mem_localizationAt hQ θ hθC
  have hDP : θ ∈ derivationsPreserving (fractionFieldIn C) := fun x hx => der_mem_fractionFieldIn C θ hθC hx
  set D := restrictDerivationFun (fractionFieldIn C) θ hDP with hDdef
  have hmulD : ∀ x y, D (x * y) = x * D y + y * D x := restrictDerivationFun_mul (fractionFieldIn C) θ hDP
  have hOD : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x) := by
    intro x hx
    rw [memO x.1 x.2] at hx
    exact (memO _ (hDP x.1 x.2)).2 (hθO _ hx)
  have hnat : ∀ n : ℕ, 0 < n → μ (n : fractionFieldIn C) = 0 := by
    intro n hn
    have := hdiv.1 (n : k) (by exact_mod_cast hn.ne')
    simpa using this
  obtain ⟨s, hs⟩ := hdiv.2.1 1
  have hPpos : ∀ p ∈ P, ∀ hp : p ∈ fractionFieldIn C, p ≠ 0 → 0 < μ ⟨p, hp⟩ := by
    intro p hpP hp hp0
    have hpO : 0 ≤ μ ⟨p, hp⟩ := (memO p hp).2 (self_le_localizationAt C Q (hPC hpP))
    rcases lt_or_eq_of_le hpO with h | h
    · exact h
    · exfalso
      have hinv' : 0 ≤ μ (⟨p, hp⟩ : fractionFieldIn C)⁻¹ := by rw [AddValuation.map_inv, ← h, neg_zero]
      have hpinvF : p⁻¹ ∈ fractionFieldIn C := inv_mem hp
      have : 0 ≤ μ ⟨p⁻¹, hpinvF⟩ := hinv'
      rw [memO] at this
      exact inv_not_mem_localizationAt (u := ⟨p, hPC hpP⟩) hQ (hPQ p (hPC hpP) hpP) hp0 this
  have hnn : ∀ p ∈ P, ∀ hp : p ∈ fractionFieldIn C, 0 ≤ μ ⟨p, hp⟩ := fun p hpP hp =>
    (memO p hp).2 (self_le_localizationAt C Q (hPC hpP))
  have hex : ∃ n : ℕ, ∃ f ∈ P, ∃ hf : f ∈ fractionFieldIn C, f ≠ 0 ∧ μ ⟨f, hf⟩ = ((n : ℤ) : WithTop ℤ) := by
    obtain ⟨f, hfP, hf0⟩ := hP0
    have hfF := mem_fractionFieldIn_of_mem C (hPC hfP)
    have hfK0 : (⟨f, hfF⟩ : fractionFieldIn C) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_val_eq_coe μ hfK0
    have hm0 : (0 : ℤ) ≤ m := by have := hnn _ hfP hfF; rw [hm] at this; exact_mod_cast this
    exact ⟨m.toNat, f, hfP, hfF, hf0, by rw [hm, Int.toNat_of_nonneg hm0]⟩
  obtain ⟨f, hfP, hfF, hf0, hfv⟩ := Nat.find_spec hex
  have hmin : ∀ p ∈ P, ∀ hp : p ∈ fractionFieldIn C, μ ⟨f, hfF⟩ ≤ μ ⟨p, hp⟩ := by
    intro p hpP hp
    by_cases hp0 : p = 0
    · have : (⟨p, hp⟩ : fractionFieldIn C) = 0 := Subtype.ext hp0
      rw [this, AddValuation.map_zero]; exact le_top
    have hpK0 : (⟨p, hp⟩ : fractionFieldIn C) ≠ 0 := fun h => hp0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_val_eq_coe μ hpK0
    have hm0 : (0 : ℤ) ≤ m := by have := hnn p hpP hp; rw [hm] at this; exact_mod_cast this
    have hle : Nat.find hex ≤ m.toNat := Nat.find_min' hex ⟨p, hpP, hp, hp0, by rw [hm, Int.toNat_of_nonneg hm0]⟩
    rw [hfv, hm]
    have : ((Nat.find hex : ℕ) : ℤ) ≤ m := by have := Int.toNat_of_nonneg hm0; omega
    exact_mod_cast this
  have hfK0 : (⟨f, hfF⟩ : fractionFieldIn C) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have hfpos : 0 < μ ⟨f, hfF⟩ := hPpos f hfP hfF hf0
  have hdivf : ∀ z ∈ spanIn C P, z / f ∈ localizationAt C Q := by
    intro z hz
    change z ∈ Submodule.span C P at hz
    induction hz using Submodule.span_induction with
    | mem p hp =>
      have hpF := mem_fractionFieldIn_of_mem C (hPC hp)
      have h1 := valuation_div_nonneg_of_le μ hfK0 (hmin p hp hpF)
      have : (⟨p, hpF⟩ / ⟨f, hfF⟩ : fractionFieldIn C) = ⟨p / f, div_mem hpF hfF⟩ := Subtype.ext (by simp)
      rw [this] at h1
      exact (memO _ _).1 h1
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
    | smul b z _ hz =>
      change ((b : E) * z) / f ∈ _
      rw [mul_div_assoc]; exact Subalgebra.mul_mem _ (self_le_localizationAt C Q b.2) hz
  have hDf : 0 ≤ μ (D ⟨f, hfF⟩ / ⟨f, hfF⟩) := by
    have h1 := hdivf (θ f) (hθP f (hPC hfP) (Submodule.subset_span hfP))
    have hF1 : θ f / f ∈ fractionFieldIn C := div_mem (hDP f hfF) hfF
    have : (D ⟨f, hfF⟩ / ⟨f, hfF⟩ : fractionFieldIn C) = ⟨θ f / f, hF1⟩ := Subtype.ext (by simp [hDdef, restrictDerivationFun])
    rw [this]
    exact (memO _ hF1).2 h1
  have hDs := dlog_uniformizer_nonneg μ D hmulD hOD hnat s hs ⟨f, hfF⟩ hfK0 hfpos hDf
  have hm := map_maximalIdeal_of_dlog_uniformizer μ D hmulD hOD s hs hDs
  refine ⟨hDP, ?_, ?_⟩
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hOD ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hm ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this

end Foliation.AllRanks.Global.InvariantIdeals

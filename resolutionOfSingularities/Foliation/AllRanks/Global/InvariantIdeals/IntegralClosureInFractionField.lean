import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicDerivationsExtended
import Foliation.Curves.GlobalStep.DerivationPreservesIntegralClosureIdeal

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Tr

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def chartInFraction (C : Subalgebra k E) : Subalgebra k (fractionFieldIn C) := C.comap (fractionFieldIn C).val

theorem mem_chartInFraction {C : Subalgebra k E} {y : fractionFieldIn C} : y ∈ chartInFraction C ↔ (y : E) ∈ C := Iff.rfl

theorem mem_fractionFieldIn_of_mem (C : Subalgebra k E) {x : E} (hx : x ∈ C) : x ∈ fractionFieldIn C :=
  IntermediateField.subset_adjoin k _ hx

theorem exists_div_of_mem_fractionFieldIn {C : Subalgebra k E} {x : E} (hx : x ∈ fractionFieldIn C) : ∃ r ∈ C, ∃ s ∈ C, x = r / s := by
  rw [fractionFieldIn, IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨r, hr, s, hs, rfl⟩ := hx
  rw [Algebra.adjoin_eq] at hr hs
  exact ⟨r, hr, s, hs, rfl⟩

theorem der_mem_fractionFieldIn (C : Subalgebra k E) (θ : Derivation k E E) (hθ : ∀ c ∈ C, θ c ∈ C) {x : E}
    (hx : x ∈ fractionFieldIn C) : θ x ∈ fractionFieldIn C := by
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_div_of_mem_fractionFieldIn hx
  by_cases h0 : s = 0
  · rw [h0, div_zero, map_zero]; exact (fractionFieldIn C).zero_mem
  · have e : θ r = r / s * θ s + s * θ (r / s) := by
      have : θ (r / s * s) = (r / s) • θ s + s • θ (r / s) := Derivation.leibniz θ _ _
      rw [div_mul_cancel₀ r h0, smul_eq_mul, smul_eq_mul] at this
      exact this
    have hq : θ (r / s) = (θ r - r / s * θ s) * s⁻¹ := by
      rw [e]; field_simp; ring
    rw [hq]
    have h1 : θ r ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (hθ r hr)
    have h2 : θ s ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (hθ s hs)
    have h3 : r / s ∈ fractionFieldIn C := div_mem (mem_fractionFieldIn_of_mem C hr) (mem_fractionFieldIn_of_mem C hs)
    have h4 : s⁻¹ ∈ fractionFieldIn C := inv_mem (mem_fractionFieldIn_of_mem C hs)
    exact mul_mem (sub_mem h1 (mul_mem h3 h2)) h4

def derivationOnFraction (C : Subalgebra k E) (θ : Derivation k E E) (hθ : ∀ c ∈ C, θ c ∈ C) : Derivation k (fractionFieldIn C) (fractionFieldIn C) where
  toFun y := ⟨θ y, der_mem_fractionFieldIn C θ hθ y.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' r x := by
    apply Subtype.ext
    simp
  map_one_eq_zero' := by
    apply Subtype.ext
    simp
  leibniz' x y := by
    apply Subtype.ext
    simp [Derivation.leibniz, smul_eq_mul]

theorem derivationOnFraction_coe (C : Subalgebra k E) (θ : Derivation k E E) (hθ : ∀ c ∈ C, θ c ∈ C) (y : fractionFieldIn C) :
    ((derivationOnFraction C θ hθ y : fractionFieldIn C) : E) = θ y := rfl

theorem mem_span_chartInFraction (C : Subalgebra k E) (S : Set (fractionFieldIn C)) (y : fractionFieldIn C) :
    y ∈ Submodule.span (chartInFraction C) S ↔ (y : E) ∈ Submodule.span C ((fractionFieldIn C).val '' S) := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      have := Submodule.add_mem _ ha hb
      simpa using this
    | smul b z _ hz =>
      have := Submodule.smul_mem _ (⟨((b : fractionFieldIn C) : E), b.2⟩ : C) hz
      simpa [Subalgebra.smul_def, smul_eq_mul] using this
  · intro hy
    have key : ∀ z ∈ Submodule.span C ((fractionFieldIn C).val '' S),
        ∃ w ∈ Submodule.span (chartInFraction C) S, (w : E) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨w, Submodule.subset_span hw, rfl⟩
      | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
      | add a b _ _ ha hb =>
        obtain ⟨wa, hwa, rfl⟩ := ha
        obtain ⟨wb, hwb, rfl⟩ := hb
        exact ⟨wa + wb, Submodule.add_mem _ hwa hwb, rfl⟩
      | smul c z _ hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        refine ⟨(⟨⟨(c : E), mem_fractionFieldIn_of_mem C c.2⟩, c.2⟩ : chartInFraction C) • w, Submodule.smul_mem _ _ hw, ?_⟩
        simp [Subalgebra.smul_def, smul_eq_mul]
    obtain ⟨w, hw, hwy⟩ := key _ hy
    have : w = y := Subtype.ext hwy
    rwa [this] at hw

theorem mem_pow_chartInFraction (C : Subalgebra k E) (S : Set (fractionFieldIn C)) (i : ℕ) (y : fractionFieldIn C) :
    y ∈ Submodule.span (chartInFraction C) S ^ i ↔ (y : E) ∈ Submodule.span C ((fractionFieldIn C).val '' S) ^ i := by
  rw [Submodule.span_pow, Submodule.span_pow, mem_span_chartInFraction, Set.image_pow]

theorem mem_of_mem_span_pow (C : Subalgebra k E) {I : Set E} (hI : I ⊆ C) :
    ∀ i, ∀ z ∈ Submodule.span C I ^ i, z ∈ C := by
  intro i
  induction i with
  | zero =>
    intro z hz
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨c, rfl⟩ := hz
    exact c.2
  | succ i ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => C.mul_mem (ih a ha) ?_) (fun a b ha hb => C.add_mem ha hb)
    induction hb using Submodule.span_induction with
    | mem z hz => exact hI hz
    | zero => exact C.zero_mem
    | add a b _ _ ha hb => exact C.add_mem ha hb
    | smul c z _ hz =>
      rw [Subalgebra.smul_def]
      exact C.mul_mem c.2 hz

theorem image_preimage_fractionFieldIn_val (C : Subalgebra k E) {I : Set E} (hI : I ⊆ C) :
    (fractionFieldIn C).val '' ((fractionFieldIn C).val ⁻¹' I) = I := by
  apply Set.image_preimage_eq_of_subset
  intro x hx
  exact ⟨⟨x, mem_fractionFieldIn_of_mem C (hI hx)⟩, rfl⟩

theorem icl_chartInFraction_iff (C : Subalgebra k E) {I : Set E} (hI : I ⊆ C) (x : fractionFieldIn C) :
    (x : E) ∈ Desingularization.LogRegularModels.integralClosureIdeal C I ↔ x ∈ Desingularization.LogRegularModels.integralClosureIdeal (chartInFraction C) ((fractionFieldIn C).val ⁻¹' I) := by
  have hpow : ∀ i (y : fractionFieldIn C), y ∈ Submodule.span (chartInFraction C) ((fractionFieldIn C).val ⁻¹' I) ^ i ↔
      (y : E) ∈ Submodule.span C I ^ i := by
    intro i y
    rw [mem_pow_chartInFraction, image_preimage_fractionFieldIn_val C hI]
  constructor
  · rintro ⟨n, c, hn, hc, heq⟩
    have hcF : ∀ i, c i ∈ fractionFieldIn C := fun i => mem_fractionFieldIn_of_mem C (mem_of_mem_span_pow C hI i _ (hc i))
    refine ⟨n, fun i => ⟨c i, hcF i⟩, hn, fun i => (hpow i _).2 (hc i), ?_⟩
    apply Subtype.ext
    simpa using heq
  · rintro ⟨n, c, hn, hc, heq⟩
    refine ⟨n, fun i => (c i : E), hn, fun i => (hpow i _).1 (hc i), ?_⟩
    have := congrArg (fun z : fractionFieldIn C => (z : E)) heq
    simpa using this

theorem isChart_chartInFraction (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) : IsAffineChart (chartInFraction C) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subalgebra.fg_of_fg_map (chartInFraction C) (fractionFieldIn C).val Subtype.val_injective
    have : (chartInFraction C).map (fractionFieldIn C).val = C := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, mem_fractionFieldIn_of_mem C hz⟩, hz, rfl⟩
    rw [this]
    exact hfg
  · intro x
    obtain ⟨r, hr, s, hs, hx⟩ := exists_div_of_mem_fractionFieldIn x.2
    by_cases h0 : s = 0
    · refine ⟨0, (chartInFraction C).zero_mem, 1, (chartInFraction C).one_mem, one_ne_zero, ?_⟩
      apply Subtype.ext
      simp [hx, h0]
    · refine ⟨⟨r, mem_fractionFieldIn_of_mem C hr⟩, hr, ⟨s, mem_fractionFieldIn_of_mem C hs⟩, hs, ?_, ?_⟩
      · intro h
        exact h0 (congrArg Subtype.val h)
      · apply Subtype.ext
        simpa using hx
  · intro x hx
    let φ : chartInFraction C →+* C :=
      { toFun := fun y => ⟨((y : fractionFieldIn C) : E), y.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hx' : IsIntegral C (x : E) :=
      IsIntegral.map_of_comp_eq φ (fractionFieldIn C).val.toRingHom (RingHom.ext fun _ => rfl) hx
    exact hnorm x x.2 hx'

theorem icl_derivation_stable [CharZero k] [Desingularization.PerfectBaseField k] (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (θ : Derivation k E E) (hθC : ∀ c ∈ C, θ c ∈ C)
    {I : Set E} (hIC : I ⊆ C) (hθI : ∀ y ∈ Submodule.span C I, θ y ∈ Submodule.span C I)
    {x : E} (hxC : x ∈ C) (hx : x ∈ Desingularization.LogRegularModels.integralClosureIdeal C I) : θ x ∈ Desingularization.LogRegularModels.integralClosureIdeal C I := by
  set xL : fractionFieldIn C := ⟨x, mem_fractionFieldIn_of_mem C hxC⟩
  have hxL := (icl_chartInFraction_iff C hIC xL).1 hx
  have hIB : (fractionFieldIn C).val ⁻¹' I ⊆ chartInFraction C := fun y hy => hIC hy
  have hθB : ∀ y ∈ chartInFraction C, derivationOnFraction C θ hθC y ∈ chartInFraction C := fun y hy => hθC _ hy
  have hθI' : ∀ y ∈ Submodule.span (chartInFraction C) ((fractionFieldIn C).val ⁻¹' I),
      derivationOnFraction C θ hθC y ∈ Submodule.span (chartInFraction C) ((fractionFieldIn C).val ⁻¹' I) := by
    intro y hy
    rw [mem_span_chartInFraction, image_preimage_fractionFieldIn_val C hIC] at hy ⊢
    exact hθI _ hy
  have := Foliation.Curves.GlobalStep.derivation_mem_integralClosureIdeal (isChart_chartInFraction C hfg hnorm) (derivationOnFraction C θ hθC) hθB hIB hθI' hxL
  exact (icl_chartInFraction_iff C hIC _).2 this

end Tr

end Foliation.AllRanks.Global.InvariantIdeals

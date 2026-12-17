import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness
import Foliation.Algebra.Seidenberg
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicLatticeCriterion

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Bl

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_div (θ : Derivation k E E) (x a : E) (ha : a ≠ 0) :
    θ (x / a) = θ x / a - x / a * (θ a / a) := by
  have e : θ x = x / a * θ a + a * θ (x / a) := by
    have : θ (x / a * a) = (x / a) • θ a + a • θ (x / a) := Derivation.leibniz θ _ _
    rw [div_mul_cancel₀ x ha, smul_eq_mul, smul_eq_mul] at this
    exact this
  rw [e]; field_simp; ring

theorem le_blowupChart (C : Subalgebra k E) (I : Set E) (a : E) : C ≤ blowupChart C I a :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem div_mem_blowupChart (C : Subalgebra k E) (I : Set E) (a : E) {z : E} (hz : z ∈ spanIn C I) :
    z / a ∈ blowupChart C I a := by
  change z ∈ Submodule.span C I at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => rw [zero_div]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
  | smul c z _ hz =>
    change ((c : E) * z) / a ∈ _
    rw [mul_div_assoc]
    exact Subalgebra.mul_mem _ (le_blowupChart C I a c.2) hz

theorem spanIn_sub (C : Subalgebra k E) {I : Set E} (hI : I ⊆ C) : spanIn C I ⊆ C := by
  intro z hz
  change z ∈ Submodule.span C I at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hI hx
  | zero => exact C.zero_mem
  | add x y _ _ hx hy => exact C.add_mem hx hy
  | smul c z _ hz =>
    rw [Subalgebra.smul_def]
    exact C.mul_mem c.2 hz

theorem derivation_mem_blowupChart (C : Subalgebra k E) (I : Set E) (a : E) (ha : a ∈ spanIn C I) (ha0 : a ≠ 0)
    (θ : Derivation k E E) (hθC : ∀ c ∈ C, θ c ∈ C) (hθI : ∀ x ∈ spanIn C I, θ x ∈ spanIn C I) :
    ∀ y ∈ blowupChart C I a, θ y ∈ blowupChart C I a := by
  intro y hy
  unfold blowupChart at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨x, hx, rfl⟩
    · exact le_blowupChart C I a (hθC x hx)
    · rw [derivation_div θ x a ha0]
      have hxs : x ∈ spanIn C I := Submodule.subset_span hx
      refine Subalgebra.sub_mem _ (div_mem_blowupChart C I a (hθI x hxs)) (Subalgebra.mul_mem _ ?_ ?_)
      · exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
      · exact div_mem_blowupChart C I a (hθI a ha)
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

theorem fractionFieldIn_blowupChart (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (a : E) (ha : a ∈ spanIn C I) :
    fractionFieldIn (blowupChart C I a) = fractionFieldIn C := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.2
    intro y hy
    have : blowupChart C I a ≤ (fractionFieldIn C).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro z (hz | ⟨x, hx, rfl⟩)
      · show z ∈ fractionFieldIn C
        exact mem_fractionFieldIn_of_mem C hz
      · show x / a ∈ fractionFieldIn C
        exact div_mem (mem_fractionFieldIn_of_mem C (hI hx)) (mem_fractionFieldIn_of_mem C (spanIn_sub C hI ha))
    exact this hy
  · exact IntermediateField.adjoin_le_iff.2 (fun y hy => mem_fractionFieldIn_of_mem _ (le_blowupChart C I a hy))

theorem derivation_mem_normalizationIn_seidenberg [CharZero k] (B : Subalgebra k E) (hB : B.FG) (θ : Derivation k E E)
    (hθ : ∀ b ∈ B, θ b ∈ B) : ∀ y ∈ normalizationIn B (fractionFieldIn B), θ y ∈ normalizationIn B (fractionFieldIn B) := by
  intro y hy
  letI := algebraOfLe (fractionFieldIn B) B (fun b hb => mem_fractionFieldIn_of_mem B hb)
  haveI := algebraOfLe_isFractionRing (fractionFieldIn B) B (fun b hb => mem_fractionFieldIn_of_mem B hb) exists_div_ne_zero_of_mem_fractionFieldIn
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  let vL : fractionFieldIn B →ₐ[B] E :=
    { toRingHom := (fractionFieldIn B).val.toRingHom
      commutes' := fun _ => rfl }
  have hvL : Function.Injective vL := Subtype.val_injective
  set yK : fractionFieldIn B := ⟨y, mem_field_of_mem_normalizationIn hy⟩
  have hyK : yK ∈ integralClosure B (fractionFieldIn B) := by
    show IsIntegral B yK
    rw [← isIntegral_algHom_iff vL hvL]
    exact isIntegral_of_mem_normalizationIn hy
  have hD : ∀ b : B, derivationOnFraction B θ hθ (algebraMap B (fractionFieldIn B) b) ∈ (algebraMap B (fractionFieldIn B)).range :=
    fun b => ⟨⟨θ b, hθ b b.2⟩, rfl⟩
  have h := (Algebra.seidenbergDerivationIntegralClosure.{u, u, u}).1 k B (fractionFieldIn B) (derivationOnFraction B θ hθ) hD yK hyK
  have hint : IsIntegral B (vL (derivationOnFraction B θ hθ yK)) := (isIntegral_algHom_iff vL hvL).2 h
  refine Algebra.mem_inf.2 ⟨hint, der_mem_fractionFieldIn B θ hθ (mem_field_of_mem_normalizationIn hy)⟩

theorem blowupChart_fg (C : Subalgebra k E) (hfg : C.FG) (I : Set E) (hI : I ⊆ C) (a : E) :
    (blowupChart C I a).FG := by
  classical
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (boundaryIdeal C I) : (boundaryIdeal C I).FG)
  set S : Set E := ((s.image Subtype.val : Finset E) : Set E) with hSdef
  have hSI : S ⊆ spanIn C I := by
    intro y hy
    rw [hSdef, Finset.coe_image] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have : c ∈ boundaryIdeal C I := by rw [← hs]; exact Ideal.subset_span hc
    exact (mem_boundaryIdeal_iff C I hI c).1 this
  have hIS : I ⊆ spanIn C S := by
    intro x hx
    have hmem : (⟨x, hI hx⟩ : C) ∈ boundaryIdeal C I := Ideal.subset_span hx
    rw [← hs] at hmem
    have h2 := Submodule.mem_map_of_mem (f := Algebra.linearMap C E) hmem
    rw [Submodule.map_span] at h2
    have himg : (Algebra.linearMap C E) '' (s : Set C) = S := by
      rw [hSdef, Finset.coe_image]; rfl
    rw [himg] at h2
    exact h2
  have heq : blowupChart C I a = blowupChart C S a := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro z (hz | ⟨x, hx, rfl⟩)
      · exact le_blowupChart C S a hz
      · exact div_mem_blowupChart C S a (hIS hx)
    · apply Algebra.adjoin_le
      rintro z (hz | ⟨x, hx, rfl⟩)
      · exact le_blowupChart C I a hz
      · exact div_mem_blowupChart C I a (hSI hx)
  rw [heq]
  obtain ⟨tC, htC⟩ := hfg
  refine ⟨tC ∪ (s.image Subtype.val).image (fun x => x / a), le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · apply le_blowupChart C S a
      have : z ∈ Algebra.adjoin k (tC : Set E) := Algebra.subset_adjoin hz
      rwa [htC] at this
    · rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact Algebra.subset_adjoin (Or.inr ⟨y, by rw [hSdef]; exact hy, rfl⟩)
  · apply Algebra.adjoin_le
    rintro z (hz | ⟨x, hx, rfl⟩)
    · have hC : C ≤ Algebra.adjoin k ((tC ∪ (s.image Subtype.val).image (fun x => x / a) : Finset E) : Set E) := by
        intro w hw
        rw [← htC] at hw
        exact Algebra.adjoin_mono (fun w hw => Finset.mem_union_left _ hw) hw
      exact hC hz
    · apply Algebra.subset_adjoin
      apply Finset.mem_union_right
      exact Finset.mem_image.2 ⟨x, by rw [hSdef] at hx; exact hx, rfl⟩

theorem derivation_mem_normalizedBlowupChart [CharZero k] (C : Subalgebra k E) (hfg : C.FG) (I : Set E) (hI : I ⊆ C)
    (a : E) (ha : a ∈ spanIn C I) (ha0 : a ≠ 0)
    (θ : Derivation k E E) (hθC : ∀ c ∈ C, θ c ∈ C) (hθI : ∀ x ∈ spanIn C I, θ x ∈ spanIn C I) :
    ∀ y ∈ normalizedBlowupChart C I a, θ y ∈ normalizedBlowupChart C I a := by
  have h := derivation_mem_normalizationIn_seidenberg (blowupChart C I a) (blowupChart_fg C hfg I hI a) θ (derivation_mem_blowupChart C I a ha ha0 θ hθC hθI)
  unfold normalizedBlowupChart
  rw [← fractionFieldIn_blowupChart C I hI a ha]
  exact h

theorem le_normalizedBlowupChart (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (a : E) (ha : a ∈ spanIn C I) :
    C ≤ normalizedBlowupChart C I a := by
  intro c hc
  have h1 := le_blowupChart C I a hc
  unfold normalizedBlowupChart
  rw [← fractionFieldIn_blowupChart C I hI a ha]
  exact le_normalizationIn _ _ le_rfl h1

theorem spanIn_mono_ring {C D : Subalgebra k E} (h : C ≤ D) {P : Set E} : spanIn C P ⊆ spanIn D P := by
  intro z hz
  change z ∈ Submodule.span C P at hz
  change z ∈ Submodule.span D P
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c z _ hz =>
    have := Submodule.smul_mem _ (⟨(c : E), h c.2⟩ : D) hz
    simpa [Subalgebra.smul_def] using this

theorem derivation_mem_spanIn (D : Subalgebra k E) (P : Set E) (θ : Derivation k E E) (hθD : ∀ d ∈ D, θ d ∈ D)
    (hθP : ∀ p ∈ P, θ p ∈ spanIn D P) : ∀ y ∈ spanIn D P, θ y ∈ spanIn D P := by
  intro y hy
  change y ∈ Submodule.span D P at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hθP x hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c z hz' hz =>
    change θ ((c : E) * z) ∈ _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · have := Submodule.smul_mem (Submodule.span D P) c hz
      simpa [Subalgebra.smul_def] using this
    · have := Submodule.smul_mem (Submodule.span D P) (⟨θ c, hθD c c.2⟩ : D) hz'
      simpa [Subalgebra.smul_def, mul_comm] using this

end Bl

end Foliation.AllRanks.Global.InvariantIdeals

import Mathlib
import Foliation.Statement.CurvesReduction
import Foliation.Statement.LogCanonicalModification
import Foliation.Algebra.RegularLocalUFD
import Foliation.Curves.GlobalStep.CotangentNilpotence
import Foliation.Curves.GaloisCharts.SaturationRestrictedDerivation
import Foliation.Curves.GaloisCharts.SaturationLogCanonicalAtRegular

namespace Foliation.Curves.GaloisCharts

universe u

open Statement CompleteModels IsLocalRing GaloisCharts

section

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (O : Subalgebra k L)

lemma exists_derivation_ne_zero_of_frac (hfr : ∀ x : L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) (δ : Derivation k L L)
    (hδ : δ ≠ 0) : ∃ a ∈ O, δ a ≠ 0 := by
  by_contra h
  push Not at h
  apply hδ
  ext x
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  rw [Derivation.leibniz_div, h a ha, h b hb]
  simp

lemma mul_mem_of_mem_span (S : Set O) (c : L) (h : ∀ z ∈ S, c * (z : L) ∈ O) :
    ∀ z ∈ Ideal.span S, c * (z : L) ∈ O := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    have e : c * ((x + y : O) : L) = c * x + c * y := by push_cast; ring
    rw [e]; exact O.add_mem hx hy
  | smul r x _ hx =>
    have e : c * ((r • x : O) : L) = r * (c * x) := by
      rw [smul_eq_mul, Subalgebra.coe_mul]; ring
    rw [e]; exact O.mul_mem r.2 hx

lemma mul_gcd_mem_of_mul_mem [UniqueFactorizationMonoid O] [NormalizedGCDMonoid O]
    (hfr : ∀ x : L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) (G : Finset O) (c : L)
    (hc : ∀ g ∈ G, c * (g : L) ∈ O) : c * ((G.gcd id : O) : L) ∈ O := by
  obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hfr c
  have hb0 : (⟨y, hy⟩ : O) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  obtain ⟨a', b', c', hrel, ha, hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors' (⟨x, hx⟩ : O) ⟨y, hy⟩ hb0
  have e1 : x = (c' : L) * a' := by rw [← Subalgebra.coe_mul, ha]
  have e2 : y = (c' : L) * b' := by rw [← Subalgebra.coe_mul, hb]
  have hc' : (c' : L) ≠ 0 := by intro h0; apply hy0; rw [e2, h0, zero_mul]
  have hb' : (b' : L) ≠ 0 := by intro h0; apply hy0; rw [e2, h0, mul_zero]
  have hxy : x / y = (a' : L) / b' := by rw [e1, e2, mul_div_mul_left _ _ hc']
  rw [hxy]
  have hdvd : ∀ g ∈ G, b' ∣ id g := by
    intro g hg
    have hm := hc g hg
    rw [hxy] at hm
    have hd : b' ∣ a' * g := by
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
      field_simp
    exact hrel.symm.dvd_of_dvd_mul_left hd
  obtain ⟨t, ht⟩ := Finset.dvd_gcd hdvd
  rw [ht, Subalgebra.coe_mul]
  have e3 : (a' : L) / b' * (b' * t) = a' * t := by field_simp
  rw [e3, ← Subalgebra.coe_mul]
  exact (a' * t).2

end

open GaloisCharts in

theorem existsLogCanonicalSaturationGenerator : ExistsLogCanonicalSaturationGenerator.{u} := by
  intro k L _ _ _ _ O hreg hfr δ hδ0 hδO hgood
  haveI := hreg
  haveI : UniqueFactorizationMonoid O := (Algebra.uniqueFactorization_of_isRegularLocalRing O).2
  classical
  letI : NormalizationMonoid O := (UniqueFactorizationMonoid.strongNormalizationMonoid : StrongNormalizationMonoid O).toNormalizationMonoid
  letI : NormalizedGCDMonoid O := UniqueFactorizationMonoid.toNormalizedGCDMonoid O
  let T := derivationRestrictSubalgebra O δ hδO
  let I : Ideal O := Ideal.span (Set.range T)
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  let f : O := G.gcd id
  have hfI : ∀ z ∈ I, f ∣ z := by
    have hle : I ≤ Ideal.span {f} := by
      rw [← hG, Submodule.span_le]
      intro g hg
      exact Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hg)
    intro z hz
    exact Ideal.mem_span_singleton.mp (hle hz)
  have hTf : ∀ a : O, f ∣ T a := fun a => hfI _ (Ideal.subset_span ⟨a, rfl⟩)
  obtain ⟨a0, ha0, hne⟩ := exists_derivation_ne_zero_of_frac O hfr δ hδ0
  have hf0 : (f : L) ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := hTf ⟨a0, ha0⟩
    apply hne
    have e := congrArg Subtype.val hq
    rw [derivationRestrictSubalgebra_coe, Subalgebra.coe_mul, h, zero_mul] at e
    exact e
  have hθO : ∀ a ∈ O, ((f : L)⁻¹ • δ) a ∈ O := by
    intro a ha
    obtain ⟨q, hq⟩ := hTf ⟨a, ha⟩
    have e : δ a = f * q := by
      have e' := congrArg Subtype.val hq
      rw [derivationRestrictSubalgebra_coe, Subalgebra.coe_mul] at e'
      exact e'
    rw [Derivation.smul_apply, smul_eq_mul, e, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
    exact q.2
  let θ := derivationRestrictSubalgebra O ((f : L)⁻¹ • δ) hθO
  have hθ : ∀ a : O, ((θ a : O) : L) = (f : L)⁻¹ * δ a := fun a => by
    rw [derivationRestrictSubalgebra_coe, Derivation.smul_apply, smul_eq_mul]
  have hTθ : ∀ a : O, T a = f * θ a := fun a => by
    apply Subtype.ext
    rw [derivationRestrictSubalgebra_coe, Subalgebra.coe_mul, hθ, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
  refine ⟨θ, ?_, ?_⟩
  · intro η
    constructor
    · rintro ⟨c, hc⟩
      have hcO : c * (f : L) ∈ O := by
        refine mul_gcd_mem_of_mul_mem O hfr G c (fun g hg => ?_)
        have hgI : g ∈ I := hG ▸ Submodule.subset_span hg
        refine mul_mem_of_mem_span O _ c ?_ g hgI
        rintro _ ⟨a, rfl⟩
        have h2 : ((η a : O) : L) = c * δ a := hc a
        rw [derivationRestrictSubalgebra_coe, ← h2]
        exact (η a).2
      refine ⟨⟨_, hcO⟩, ?_⟩
      ext a
      have h2 : ((η a : O) : L) = c * δ a := hc a
      rw [Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, hθ, h2]
      change c * δ (a : L) = c * (f : L) * ((f : L)⁻¹ * δ a)
      field_simp
    · rintro ⟨b, rfl⟩
      refine ⟨(b : L) * (f : L)⁻¹, fun a => ?_⟩
      change (((b • θ) a : O) : L) = _ * δ (a : L)
      rw [Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, hθ]
      ring
  · rw [maximalIdealOf_eq_maximalIdeal O]
    have hgoodT : GlobalStep.NotInvariantOrNonnilpotentOnCotangent (maximalIdeal O) (fun a => f * θ a) := by
      have h1 := (isLogCanonicalAt_iff_good O (⇑δ) (⇑T) (fun z => rfl)).mp hgood
      have e : (⇑T) = fun a => f * θ a := funext hTθ
      rwa [e] at h1
    by_cases h : ∃ b, θ b ∉ maximalIdeal O
    · exact Or.inl h
    push Not at h
    by_cases hf : IsUnit f
    · rcases (GlobalStep.notInvariantOrNonnilpotentOnCotangent_unit_mul_iff (isAdditiveLeibniz_derivation θ) hf).mp hgoodT with h1 | h1
      · obtain ⟨s, hs⟩ := h1; exact absurd (h s) hs
      · exact Or.inr h1
    · exfalso
      have hfm : f ∈ maximalIdeal O := (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hf)
      rcases hgoodT with h1 | h1
      · obtain ⟨s, hs⟩ := h1; exact hs (Ideal.mul_mem_right _ _ hfm)
      · obtain ⟨z, -, hn⟩ := h1 1
        apply hn
        rw [Function.iterate_one, pow_two]
        exact Ideal.mul_mem_mul hfm (h z)

end Foliation.Curves.GaloisCharts

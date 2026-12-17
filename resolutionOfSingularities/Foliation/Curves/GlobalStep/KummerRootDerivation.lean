import Foliation.Curves.GlobalStep.DerivPowerIdealValuation

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem mem_nonUnits_localizationAt_iff' {A : Subalgebra k L} {q : Ideal A} (hq : q.IsPrime) (a : A) :
    (a : L) ∈ nonUnits (localizationAt A q) ↔ a ∈ q := by
  have haR : (a : L) ∈ localizationAt A q := le_localizationAt A q a.2
  constructor
  · intro h
    by_contra ha
    apply h.2
    have ha0 : (a : L) ≠ 0 := by
      intro h0; apply ha; rw [show a = 0 from Subtype.ext h0]; exact q.zero_mem
    exact ⟨haR, ha0, Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩
  · intro ha
    refine ⟨haR, fun hu => ?_⟩
    obtain ⟨-, ha0, hinv⟩ := hu
    rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at hinv
    obtain ⟨x, s, hs, hxs⟩ := hinv
    have hs0 : (s : L) ≠ 0 := by
      intro h0; apply hs; rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem
    have e1 : (a : L)⁻¹ * s = x := by rw [hxs, div_mul_cancel₀ _ hs0]
    have e2 : (s : L) = a * x := by rw [← e1, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    have : s = a * x := Subtype.ext (by rw [Subalgebra.coe_mul]; exact e2)
    exact hs (this ▸ q.mul_mem_right x ha)

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem generator_isUnit_of_not_mem_preimageNonGoodLocus (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {c : IdealSheaf k K}
    (hc : IsCosupportedInNonGoodLocus D X V c) {R : Subalgebra k K} (hRV : R ∈ V) (hnZ : R ∉ preimageNonGoodLocus D X W) {f : K}
    (hcf : c R = spanIn R {f}) : f ∈ R ∧ f⁻¹ ∈ R := by
  have := perfectBaseField_of_charZero' k
  have hR0W : R ∈ W := hV.1.1 hRV
  obtain ⟨R00, hR00, hd⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hR0W
  have hlc : InLogCanonicalLocus k D R00 := by
    by_contra hn; exact hnZ ⟨hR0W, R00, hR00, hd, hn⟩
  have hπ : (1 : K) ∈ nonGoodLocusIdeal D X R00 := by
    by_contra hn; exact ((hX.2.2.1 R00 hR00).2 hn) hlc
  have hpw : (1 : K) ∈ nonGoodIdealPullback D X R := Submodule.subset_span ⟨R00, hR00, hd, hπ⟩
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
  obtain ⟨hsub, hcspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hc.1 hRV
  obtain ⟨-, n, hn⟩ := hc.2 _ hRV hpw
  rw [one_pow, hcspan, hcf] at hn
  obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 hn
  rw [Subalgebra.smul_def, smul_eq_mul] at hρ
  have hfR : f ∈ R := hsub (by rw [hcf]; exact Submodule.subset_span rfl)
  refine ⟨hfR, ?_⟩
  have : f⁻¹ = ρ := (eq_inv_of_mul_eq_one_left hρ).symm
  rw [this]; exact ρ.2

theorem kummerChart_logDeriv_mem (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    (ch : KummerChart D X W V L) {c : IdealSheaf k K} (hc : IsCosupportedInNonGoodLocus D X V c) {f : K} (hf0 : f ≠ 0) (hfch : f ∈ ch.A)
    (hchf : ∀ R' ∈ spec ch.A, c R' = spanIn R' {f}) : ch.δ (algebraMap K L f) / algebraMap K L f ∈ ch.A' := by
  have := perfectBaseField_of_charZero' k
  have hL := h1 k K D X W V hX.1 hX.2.2.1 hW hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G ch.m_pos ch.isDeltaLocalEquation
    ch.r ch.T ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq
  have hint : ∀ a : ch.A, algebraMap ch.A L a ∈ ch.A' := by
    intro a; rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap
  have hintK : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha => hint ⟨a, ha⟩
  let φ : ch.A →+* ch.A' := (algebraMap ch.A L).codRestrict ch.A' hint
  have hφ : ∀ a : ch.A, ((φ a : ch.A') : L) = algebraMap K L a := fun a => rfl
  have hF0 : algebraMap K L f ≠ 0 := (map_ne_zero _).2 hf0
  refine hL.2 (algebraMap K L f) hF0 ?_
  intro P hP _ hZ
  have := hP
  let q : Ideal ch.A := P.comap φ
  have hq : q.IsPrime := Ideal.comap_isPrime φ P
  have hR0 : localizationAt ch.A q ∈ spec ch.A := ⟨q, hq, rfl⟩
  have hcond : ∀ a : ch.A, (a : K) ∈ nonUnits (localizationAt ch.A q) ↔ ∃ b : ch.A', (b : L) = algebraMap K L a ∧ b ∈ P := by
    intro a
    rw [mem_nonUnits_localizationAt_iff' hq a]
    constructor
    · intro ha; exact ⟨φ a, rfl, ha⟩
    · rintro ⟨b, hb, hbP⟩
      have : b = φ a := Subtype.ext hb
      show φ a ∈ P
      rw [← this]; exact hbP
  have hnZ := hZ _ hR0 hcond
  obtain ⟨-, hfinv⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW hV hc (ch.spec_subset hR0) hnZ (hchf _ hR0)
  rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at hfinv
  obtain ⟨x, s, hs, hxs⟩ := hfinv
  refine ⟨le_localizationAt ch.A' P (hintK f hfch), ?_⟩
  have hsP : φ s ∉ P := hs
  have e : (algebraMap K L f)⁻¹ = algebraMap K L x * ((φ s : ch.A') : L)⁻¹ := by
    rw [hφ, ← map_inv₀, hxs, map_div₀, div_eq_mul_inv]
  rw [e]
  exact Subalgebra.mul_mem _ (le_localizationAt ch.A' P (hintK x x.2))
    (Algebra.subset_adjoin (Or.inr ⟨φ s, hsP, rfl⟩))

theorem kummerChart_derivation_root_mem (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    (ch : KummerChart D X W V L) {c : IdealSheaf k K} (hc : IsCosupportedInNonGoodLocus D X V c) {f : K} (hf0 : f ≠ 0) (hfch : f ∈ ch.A)
    (hchf : ∀ R' ∈ spec ch.A, c R' = spanIn R' {f}) {t : L} (ht : t ∈ ch.A') (htm : t ^ ch.m = algebraMap K L f) :
    ch.δ t ∈ ch.A' := by
  have := charZero_of_algebra k L
  have hd := kummerChart_logDeriv_mem h1 hX hW hV ch hc hf0 hfch hchf
  have hF0 : algebraMap K L f ≠ 0 := (map_ne_zero _).2 hf0
  have hm0 : (ch.m : L) ≠ 0 := Nat.cast_ne_zero.2 ch.m_pos.ne'
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow ch.m_pos.ne'] at htm; exact hF0 htm.symm
  have h2 := congrArg ch.δ htm
  rw [Derivation.leibniz_pow] at h2
  simp only [nsmul_eq_mul, smul_eq_mul] at h2
  have hpm : t ^ ch.m = t ^ (ch.m - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel ch.m_pos]
  have e : ch.δ t = t * (ch.δ (algebraMap K L f) / algebraMap K L f) * algebraMap k L ((ch.m : k)⁻¹) := by
    rw [map_inv₀, map_natCast, ← h2, ← htm, hpm]
    field_simp
  rw [e]
  exact ch.A'.mul_mem (ch.A'.mul_mem ht hd) (ch.A'.algebraMap_mem _)

end
end Foliation.Curves.GlobalStep

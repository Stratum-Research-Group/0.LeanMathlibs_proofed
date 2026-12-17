import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeDomination
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_quotientOpen_dominated_of_isUnitIn (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K} (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    (hΞ : B.IsStable Ξ) (hs : A.IsStable (quotientCenterIdeal A N M a b)) {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ)
    {f g : A.K} (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hu : IsUnitIn R' (μ ^ M * i g / i f))
    (hpa : pullback A.space a (R'.comap i) = spanIn (R'.comap i) {f})
    (hpb : pullback A.space b (R'.comap i) = spanIn (R'.comap i) {g}) :
    ∃ R₀ ∈ quotientOpen A N M a b, Dominates (R'.comap i) R₀ := by
  obtain ⟨R, hRX, hdR, hμ, hpμ, C, hR'C⟩ := exists_dominated_of_isCubeOneVariable hc hR'
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'C).1
  have hvarB := (hN.var B.F.var hΞ.1.1).1
  obtain ⟨A', hA', hR'A', -⟩ := hV.pt hvarB hR'
  have hR'n : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hql : IsLocalSubalgebra (R'.comap i) := isLocalSubalgebra_comap i hR'loc
  have hqn : IsNormal (R'.comap i) := isNormal_comap i hR'n
  have hdq : Dominates (R'.comap i) R := dominates_comap i hdR
  have hμ0 : μ ≠ 0 := by
    intro h0
    apply hu.2.1
    rw [h0, zero_pow hM.ne', zero_mul, zero_div]
  have hμM : μ ^ M ≠ 0 := pow_ne_zero _ hμ0
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hfg : f / g ∈ R'.comap i := by
    show i (f / g) ∈ R'
    have e : i (f / g) = μ ^ M * (μ ^ M * i g / i f)⁻¹ := by
      rw [map_div₀]; field_simp
    rw [e]
    exact R'.mul_mem (R'.pow_mem hμ M) hu.2.2
  have hπR : A.boundaryIdeal R = A.F.π R := hI.pull_self A.F.var A.F.idl hRX
  have hpx : ∀ x ∈ powIdeal A.boundaryIdeal (N * M) R, i x / μ ^ M ∈ R' := by
    intro x hx
    have hx' : x ∈ (Submodule.span R (A.F.π R) ^ N) ^ M := by
      rw [← pow_mul]; unfold powIdeal at hx; rw [hπR] at hx; exact hx
    exact div_pow_mem_of_mem_pow i hdR.1 (P := Submodule.span R (A.F.π R) ^ N) (fun p hp => hpμ p hp) M x hx'
  have hpg : ∀ x ∈ powIdeal A.boundaryIdeal (N * M) R, x * g / f ∈ R'.comap i := by
    intro x hx
    show i (x * g / f) ∈ R'
    have e : i (x * g / f) = (i x / μ ^ M) * (μ ^ M * i g / i f) := by
      simp only [map_div₀, map_mul]; field_simp
    rw [e]
    exact R'.mul_mem (hpx x hx) hu.1
  have hpaR : pullback A.space a (R'.comap i) = spanIn (R'.comap i) (a R) :=
    hI.pull_at A.F.var hRX hql hdq
  have hpbR : pullback A.space b (R'.comap i) = spanIn (R'.comap i) (b R) :=
    hI.pull_at A.F.var hRX hql hdq
  have hAq : spanIn (R'.comap i) (a R) = spanIn (R'.comap i) {f} := hpaR.symm.trans hpa
  have hBq : spanIn (R'.comap i) (b R) = spanIn (R'.comap i) {g} := hpbR.symm.trans hpb
  set c := mulIdeal (powIdeal A.boundaryIdeal (N * M)) b with hc_def
  have hf_in_g : f ∈ spanIn (R'.comap i) {g} :=
    mem_spanIn_singleton.mpr ⟨f / g, hfg, (div_mul_cancel₀ f hg0).symm⟩
  have K1 : spanIn (R'.comap i) (a R) ⊆ spanIn (R'.comap i) (b R) := by
    rw [hAq, hBq]
    exact spanIn_le (Set.singleton_subset_iff.mpr hf_in_g)
  have K2 : spanIn (R'.comap i) (c R) ⊆ spanIn (R'.comap i) (a R) := by
    rw [hAq]
    refine spanIn_le (spanIn_le_of_subalgebra_le hdq.1 ?_)
    rintro x ⟨p, hp, q, hq, rfl⟩
    have hq' : q ∈ spanIn (R'.comap i) {g} := hBq ▸ subset_spanIn hq
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hq'
    refine mem_spanIn_singleton.mpr ⟨r * (p * g / f), (R'.comap i).mul_mem hr (hpg p hp), ?_⟩
    field_simp
  have hT1 : spanIn (R'.comap i) (a R ∪ b R) = spanIn (R'.comap i) {g} := by
    rw [← hBq]
    apply Set.Subset.antisymm
    · exact spanIn_union_le (subset_spanIn.trans K1) subset_spanIn
    · exact spanIn_mono Set.subset_union_right
  have hT2 : spanIn (R'.comap i) (a R ∪ c R) = spanIn (R'.comap i) {f} := by
    rw [← hAq]
    apply Set.Subset.antisymm
    · exact spanIn_union_le subset_spanIn (subset_spanIn.trans K2)
    · exact spanIn_mono Set.subset_union_left
  have hs0R : quotientCenterIdeal A N M a b R = spanIn R (spanProductGenerators R (a R ∪ b R) (a R ∪ c R)) := rfl
  have hsq : spanIn (R'.comap i) (quotientCenterIdeal A N M a b R) = spanIn (R'.comap i) {g * f} := by
    rw [hs0R, spanIn_spanProductGenerators hdq.1, spanIn_eq_iff_span_eq.mp hT1, spanIn_eq_iff_span_eq.mp hT2,
      span_singleton_mul_span_singleton]
    rfl
  obtain ⟨R₀, hR₀, hdq0⟩ := hN.up A.F.var hs.1.1 hRX hql hqn hdq ⟨g * f, hsq⟩
  obtain ⟨R00, hR00, _, _, _, C0, _, hR0C, hd00⟩ := id hR₀
  have hl0 : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hR0C).1
  have hRR : R00 = R := hV.dom_eq A.F.var hR00 hRX hql (dominates_trans hdq0 hd00) hdq
  subst hRR
  have hpa0 : pullback A.space a R₀ = spanIn R₀ (a R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hpb0 : pullback A.space b R₀ = spanIn R₀ (b R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hpπ0 : A.boundaryIdeal R₀ = spanIn R₀ (A.F.π R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hps0 : pullback A.space (quotientCenterIdeal A N M a b) R₀ = spanIn R₀ (quotientCenterIdeal A N M a b R00) :=
    hI.pull_at A.F.var hRX hl0 hd00
  obtain ⟨h, hh⟩ := (hN.var A.F.var hs.1.1).2.2.1 R₀ hR₀
  rw [hps0] at hh
  have hh0 : h ≠ 0 := by
    intro h0
    have e : spanIn (R'.comap i) {g * f} = spanIn (R'.comap i) {h} := by
      rw [← hsq, ← spanIn_spanIn hdq0.1, hh, spanIn_spanIn hdq0.1]
    have hmem : g * f ∈ spanIn (R'.comap i) {h} := e ▸ subset_spanIn rfl
    obtain ⟨r, _, hr⟩ := mem_spanIn_singleton.mp hmem
    rw [h0, mul_zero] at hr
    exact mul_ne_zero hg0 hf0 hr
  have hprod : Submodule.span R₀ (a R00 ∪ b R00) * Submodule.span R₀ (a R00 ∪ c R00) =
      Submodule.span R₀ {h} := by
    have := hh
    rw [hs0R, spanIn_spanProductGenerators hd00.1] at this
    exact SetLike.coe_injective this
  obtain ⟨t1, -, ht1⟩ := hB.princ_factor hl0 hh0 hprod
  obtain ⟨t2, -, ht2⟩ := hB.princ_factor hl0 hh0 ((mul_comm _ _).trans hprod)
  have hP1 : ∃ t, spanIn R₀ (b R00 ∪ a R00) = spanIn R₀ {t} :=
    ⟨t1, by rw [Set.union_comm]; exact spanIn_eq_iff_span_eq.mpr ht1⟩
  have hP2 : ∃ t, spanIn R₀ (a R00 ∪ c R00) = spanIn R₀ {t} :=
    ⟨t2, spanIn_eq_iff_span_eq.mpr ht2⟩
  have E1 := spanIn_subset_of_dominates hB hql hdq0 hP1 K1
  have E2 := spanIn_subset_of_dominates hB hql hdq0 hP2 K2
  refine ⟨R₀, ⟨hR₀, ?_, ?_⟩, hdq0⟩
  · rw [hpa0, hpb0]
    exact E1
  · rw [hpa0]
    refine Set.Subset.trans ?_ E2
    apply spanIn_le
    rintro x ⟨p, hp, q, hq, rfl⟩
    rw [hpb0] at hq
    unfold powIdeal at hp
    rw [hpπ0] at hp
    have hcR : c R00 = spanIn R00 {x | ∃ a ∈ ((Submodule.span R00 (A.F.π R00) ^ (N * M) :
        Submodule R00 A.K) : Set A.K), ∃ b' ∈ b R00, x = a * b'} := by
      rw [hc_def]; unfold mulIdeal powIdeal; rw [hπR]
    rw [hcR]
    exact mul_mem_spanIn_pow_mul hd00.1 hp hq

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.QuotientOpens

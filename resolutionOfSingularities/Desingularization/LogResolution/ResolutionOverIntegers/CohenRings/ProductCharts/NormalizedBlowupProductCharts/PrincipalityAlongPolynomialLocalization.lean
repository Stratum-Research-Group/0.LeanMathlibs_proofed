import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SubringLocalizationAt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace PullbackDomination

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

theorem exists_span_eq_singleton_of_span_image_eq_singleton (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') [IsLocalRing R']
    (hcom : ∀ x : K, ι x ∈ R' → x ∈ R) (I : Set K) (g' : K')
    (hg : Submodule.span R' (ι '' I) = Submodule.span R' {g'}) :
    ∃ g, Submodule.span R I = Submodule.span R {g} := by
  classical
  by_cases hg0 : g' = 0
  · refine ⟨0, ?_⟩
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.span_eq_bot]
    intro f hf
    have : ι f ∈ Submodule.span R' {g'} := hg ▸ Submodule.subset_span ⟨f, hf, rfl⟩
    rw [hg0, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact (map_eq_zero_iff ι ι.toRingHom.injective).1 this
  have hmem : g' ∈ Submodule.span R' (ι '' I) := hg ▸ Submodule.mem_span_singleton_self g'
  obtain ⟨c, hcs, hcsum⟩ := Submodule.mem_span_set.1 hmem
  have hb : ∀ m ∈ ι '' I, ∃ b : R', b • g' = m := fun m hm =>
    Submodule.mem_span_singleton.1 (hg ▸ Submodule.subset_span hm)
  choose! b hb using hb
  have h1 : (∑ m ∈ c.support, c m * b m) • g' = g' := by
    rw [Finset.sum_smul]
    conv_rhs => rw [← hcsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mul_smul, hb m (hcs hm)]
  have h2 : (∑ m ∈ c.support, c m * b m) = 1 := by
    apply Subtype.ext
    have e : ((∑ m ∈ c.support, c m * b m : R') : K') * g' = g' := h1
    have e2 := congrArg (· * g'⁻¹) e
    simp only [mul_assoc, mul_inv_cancel₀ hg0, mul_one] at e2
    rw [e2]; rfl
  obtain ⟨m, hm, hu⟩ : ∃ m ∈ c.support, c m * b m ∉ IsLocalRing.maximalIdeal R' := by
    by_contra hno
    push_neg at hno
    have := Ideal.sum_mem (IsLocalRing.maximalIdeal R') hno
    rw [h2] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R').ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hbu : IsUnit (b m) := by
    have := (IsLocalRing.notMem_maximalIdeal.1 hu)
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨f₀, hf₀, hmf⟩ := hcs hm
  obtain ⟨u, hu1⟩ := hbu.exists_right_inv
  have hgu : ι f₀ * (u : K') = g' := by
    have e : ((b m : R') : K') * g' = m := hb m (hcs hm)
    have e' : ((b m : R') : K') * (u : K') = 1 := by
      rw [← Subalgebra.coe_mul, hu1]; rfl
    rw [hmf, ← e, mul_comm ((b m : R') : K') g', mul_assoc, e', mul_one]
  have hf0 : ι f₀ ≠ 0 := fun h => hg0 (by rw [← hgu, h, zero_mul])
  refine ⟨f₀, le_antisymm (Submodule.span_le.2 fun f hf => ?_)
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span hf₀)))⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hg ▸ Submodule.subset_span ⟨f, hf, rfl⟩ :
    ι f ∈ Submodule.span R' {g'})
  have ha' : (a : K') * g' = ι f := ha
  have hq : ι (f / f₀) ∈ R' := by
    have : ι (f / f₀) = (a : K') * (u : K') := by
      rw [map_div₀, ← ha', ← hgu]
      field_simp
    rw [this]; exact mul_mem a.2 u.2
  refine Submodule.mem_span_singleton.2 ⟨⟨f / f₀, hcom _ hq⟩, ?_⟩
  have hf00 : f₀ ≠ 0 := fun h => hf0 (by rw [h, map_zero])
  show f / f₀ * f₀ = f
  rw [div_mul_cancel₀ _ hf00]

end PullbackDomination

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackDomination in
theorem isPrincipalIffAlongPolynomialLocalization : IsPrincipalIffAlongPolynomialLocalization.{u} := by
  intro Λ K K' _ _ _ _ _ ι R R' N z Q I _ _ _ hQ hR' hcom _
  have hRR : ∀ x ∈ R, ι x ∈ R' := fun x hx => by rw [← hcom] at hx; exact hx
  have hcom' : ∀ x : K, ι x ∈ R' → x ∈ R := fun x hx => by rw [← hcom]; exact hx
  haveI : IsLocalRing R' := by subst hR'; exact isLocalRing_localizationAt hQ
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨ι g, ?_⟩
    unfold spanIn at hg ⊢
    rw [← span_image_span ι R R' hRR I, SetLike.coe_set_eq.1 hg, span_image_span ι R R' hRR, Set.image_singleton]
  · rintro ⟨g', hg'⟩
    unfold spanIn at hg' ⊢
    obtain ⟨g, hg⟩ := exists_span_eq_singleton_of_span_image_eq_singleton ι R R' hcom' I g' (SetLike.coe_set_eq.1 hg')
    exact ⟨g, by rw [hg]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

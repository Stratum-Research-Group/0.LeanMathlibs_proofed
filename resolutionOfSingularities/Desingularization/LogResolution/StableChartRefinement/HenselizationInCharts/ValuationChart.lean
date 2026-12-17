import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.ThickLocalUniformization.CoordinatesAtOtherCenters
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundAdjunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}
  {L : IntermediateField k Ω}

def groundUnionSet (κ : Subfield Ω) (H₀ : Finset L) : Set L := {f | (f : Ω) ∈ κ} ∪ ↑H₀

def groundAdjoin (κ : Subfield Ω) (H₀ : Finset L) : Subalgebra (κ.comap (L.val : L →+* Ω)) L := Algebra.adjoin _ (H₀ : Set L)

omit [IsUltrametricDist Ω] in
theorem mem_groundAdjoin_iff (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (H₀ : Finset L) (f : L) :
    f ∈ groundAdjoin κ H₀ ↔ f ∈ Algebra.adjoin k (groundUnionSet κ H₀) := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl c.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (groundAdjoin κ H₀).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin hx
    | algebraMap c => exact (groundAdjoin κ H₀).algebraMap_mem ⟨algebraMap k L c, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

omit [IsUltrametricDist Ω] in
theorem image_groundAdjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (H₀ : Finset L) (φ : L →ₐ[k] Ω) :
    (φ : L →+* Ω) '' (groundAdjoin κ H₀ : Set L) = Algebra.adjoin k ((fun f => φ f) '' groundUnionSet κ H₀) := by
  rw [← AlgHom.map_adjoin]
  ext z
  exact ⟨fun ⟨f, hf, e⟩ => ⟨f, (mem_groundAdjoin_iff hk H₀ f).1 hf, e⟩, fun ⟨f, hf, e⟩ => ⟨f, (mem_groundAdjoin_iff hk H₀ f).2 hf, e⟩⟩

theorem isFFiniteSubfield_map_comap (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (φ : L →+* Ω) : IsFFiniteSubfield ((κ.comap (L.val : L →+* Ω)).map φ) :=
  IsPresentedFunction.RingEquivTransfer.of_ringEquiv ((κ.comap (L.val : L →+* Ω)).toSubring.equivMapOfInjective φ φ.injective) (RelativeHenselization.isFFiniteSubfield_comap hκ h)

theorem frobenius_finite_of_isFFiniteSubfield {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {γ : Subfield K} [CharP γ p] (h : IsFFiniteSubfield γ) :
    (frobenius γ p).Finite := by
  have hc : ringChar γ = p := ringChar.eq γ p
  have := IsPresentedFunction.isFrobeniusFinite_of_isFFiniteField h
  subst hc; exact this

theorem exists_expChar_frobenius_finite_of_isFFiniteSubfield {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {γ : Subfield K} (h : IsFFiniteSubfield γ) :
    ∃ _ : ExpChar γ (ringExpChar K), (frobenius γ (ringExpChar K)).Finite := by
  haveI : CharP γ p := (γ.subtype.charP_iff_charP p).2 inferInstance
  have hq : ringExpChar K = p := ringExpChar.eq K p
  rw [hq]; exact ⟨inferInstance, frobenius_finite_of_isFFiniteSubfield p h⟩

theorem isAffineModel_adjoin_image (p : ℕ) [Fact p.Prime] [CharP Ω p] (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (H₀ : Finset L)
    (hfr : ∀ f : L, ∃ a ∈ Algebra.adjoin k (groundUnionSet κ H₀), ∃ b ∈ Algebra.adjoin k (groundUnionSet κ H₀), f = a / b) (ϑ : L →ₐ[k] Ω)
    (h1 : ∀ f ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ f‖ ≤ 1) :
    IsAffineModel ((κ.comap (L.val : L →+* Ω)).map (ϑ : L →+* Ω)) (normValuation Ω) ϑ.fieldRange
      (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  classical
  refine ⟨⟨?_, exists_expChar_frobenius_finite_of_isFFiniteSubfield p (isFFiniteSubfield_map_comap hκ h _), H₀.image ϑ, ?_⟩, ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨c, hc, rfl⟩; exact Algebra.subset_adjoin ⟨c, Or.inl hc, rfl⟩
  · rw [groundUnionSet, Set.image_union, Finset.coe_image]; rfl
  · rw [← AlgHom.map_adjoin]; rintro _ ⟨f, hf, rfl⟩; exact (h1 f hf : ‖ϑ f‖₊ ≤ 1)
  · rintro ⟨f, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hfr f
    rw [← AlgHom.map_adjoin]
    exact ⟨ϑ a, ⟨a, ha, rfl⟩, ϑ b, ⟨b, hb, rfl⟩, map_div₀ ϑ a b⟩
  · rw [← AlgHom.map_adjoin]
    rintro ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
    exact ⟨a / b, map_div₀ ϑ a b⟩

variable (Qb : L →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) (H₀ : Finset L)
  (hG : (R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Qb f) '' groundUnionSet κ H₀)))
include hG

theorem exists_eq_div_norm_one_of_mem_centerRing {f : L} (hf : Qb f ∈ R₁.R) : ∃ a ∈ Algebra.adjoin k (groundUnionSet κ H₀), ∃ b ∈ Algebra.adjoin k (groundUnionSet κ H₀),
    ‖Qb b‖ = 1 ∧ f = a / b := by
  have : Qb f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Qb f) '' groundUnionSet κ H₀)) := hG ▸ hf
  rw [← AlgHom.map_adjoin] at this
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h1, e⟩ := this
  exact ⟨a, ha, b, hb, congrArg NNReal.toReal h1, Qb.toRingHom.injective (e.trans (map_div₀ Qb a b).symm)⟩

theorem mem_centerRing_of_mem_adjoin {f : L} (hf : f ∈ Algebra.adjoin k (groundUnionSet κ H₀)) : Qb f ∈ R₁.R := by
  rw [← SetLike.mem_coe, hG, ← AlgHom.map_adjoin]
  exact ⟨Qb f, ⟨f, hf, rfl⟩, 1, one_mem _, map_one _, (div_one _).symm⟩

theorem exists_eq_div_adjoin_groundUnionSet (f : L) : ∃ a ∈ Algebra.adjoin k (groundUnionSet κ H₀), ∃ b ∈ Algebra.adjoin k (groundUnionSet κ H₀), f = a / b := by
  obtain ⟨g, hg, h, hh, -, e⟩ := R₁.exists_eq_div (f := Qb f) ⟨f, rfl⟩
  obtain ⟨g', rfl⟩ := R₁.mem_of_mem_centerRing hg
  obtain ⟨h', rfl⟩ := R₁.mem_of_mem_centerRing hh
  obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG hg
  obtain ⟨a', ha', b', hb', -, rfl⟩ := exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG hh
  refine ⟨a * b', mul_mem ha hb', b * a', mul_mem hb ha', Qb.toRingHom.injective ?_⟩
  rw [← div_div_div_eq]; exact e.trans (map_div₀ Qb _ _).symm

theorem exists_finset_valuationChart_of_norm_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hκ : IsFFiniteSubfield κ)
    (h : ∀ c ∈ κ, c ∈ L) : ∃ H : Finset L, H₀ ⊆ H ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) →
      (∀ c : L, (c : Ω) ∈ κ → ‖ϑ c‖ ≤ 1) → R₁.r = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) →
      Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIntegral (normValuation Ω) ϑ.fieldRange (centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))) →
      ∃ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) ∧
        C'.IsCenterOfFiniteType ((κ.comap (L.val : L →+* Ω)).map (ϑ : L →+* Ω)) ∧
        ∃ hr : C'.r = R₁.r, ∀ i, ∃ f, Qb f = R₁.x (Fin.cast hr i) ∧ ϑ f = C'.x i := by
  classical
  haveI : CharP L p := (RingHom.charP_iff_charP L.val.toRingHom p).2 inferInstance
  haveI : CharP (κ.comap (L.val : L →+* Ω)) p := ((κ.comap (L.val : L →+* Ω)).subtype.charP_iff_charP p).2 inferInstance
  have ht : ∀ i, ∃ f : L, Qb f = R₁.coords i := fun i => R₁.mem_of_mem_centerRing (R₁.coords_mem i)
  choose t ht using ht
  have hcen : ∀ f : L, f ∈ centerLocalizationSet ((normValuation Ω).comap (Qb : L →+* Ω)) (groundAdjoin κ H₀ : Set L) ↔ Qb f ∈ R₁.R := fun f => by
    constructor
    · rintro ⟨a, ha, b, hb, h1, rfl⟩
      rw [map_div₀, div_eq_mul_inv]
      exact mul_mem (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG ((mem_groundAdjoin_iff hk H₀ a).1 ha)) (R₁.inv_mem (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG ((mem_groundAdjoin_iff hk H₀ b).1 hb)) h1)
    · intro hf
      obtain ⟨a, ha, b, hb, h1, e⟩ := exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG hf
      exact ⟨a, (mem_groundAdjoin_iff hk H₀ a).2 ha, b, (mem_groundAdjoin_iff hk H₀ b).2 hb, NNReal.eq h1, e⟩
  have he : Sum.elim (fun i => t (.inl i)) (Sum.elim (fun i => t (.inr (.inl i))) fun i => t (.inr (.inr i))) = t := by
    funext i; rcases i with i | i | i <;> rfl
  have hsum : ∀ a : (R₁.CoordinateIndex → Fin p) → L, Qb (∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) =
      ∑ I, (∏ i, R₁.coords i ^ (I i : ℕ)) * Qb (a I) ^ p := fun a => by simp [map_sum, map_prod, ht]
  obtain ⟨h₀, hh₀, hv, -, hA⟩ := CenterLocalizationPSpan.hasChartAtOtherCenters p (κ.comap (L.val : L →+* Ω)) L (frobenius_finite_of_isFFiniteSubfield p (RelativeHenselization.isFFiniteSubfield_comap hκ h)) (groundAdjoin κ H₀)
    ((normValuation Ω).comap (Qb : L →+* Ω)) R₁.r R₁.c R₁.s (fun i => t (.inl i)) (fun i => t (.inr (.inl i))) (fun i => t (.inr (.inr i)))
    ⟨H₀, rfl⟩ (fun f => by
      obtain ⟨a, ha, b, hb, e⟩ := exists_eq_div_adjoin_groundUnionSet Qb R₁ H₀ hG f
      exact ⟨a, (mem_groundAdjoin_iff hk H₀ a).2 ha, b, (mem_groundAdjoin_iff hk H₀ b).2 hb, e⟩)
    (fun i => by rw [he, hcen, ht]; exact R₁.coords_mem i)
    (by
      rw [he]; intro f hf
      obtain ⟨a, ha, e⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.pSpansWithin_chartRing_coords (p := p) R₁ hk _ ((hcen f).1 hf)
      choose b hb using fun I => (R₁.mem_of_mem_centerRing (ha I) : ∃ b, Qb b = a I)
      refine ⟨b, fun I => (hcen _).2 (hb I ▸ ha I), Qb.toRingHom.injective ?_⟩
      refine e.trans (Eq.trans ?_ (hsum b).symm)
      exact Finset.sum_congr rfl fun I _ => by rw [show Qb (b I) = a I from hb I]; rfl)
    (by
      rw [he]; intro f
      obtain ⟨a, ⟨ha, e⟩, hu⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUnique_pMonomial_expansion_of_mem (p := p) R₁ (Qb f) ⟨f, rfl⟩
      choose b hb using fun I => (ha I : ∃ b, Qb b = a I)
      refine ⟨b, Qb.toRingHom.injective (e.trans (Eq.trans ?_ (hsum b).symm)), fun b' hb' => ?_⟩
      · exact Finset.sum_congr rfl fun I _ => by rw [show Qb (b I) = a I from hb I]; rfl
      · have := hu (fun I => Qb (b' I)) ⟨fun I => ⟨_, rfl⟩, by rw [hb']; exact hsum b'⟩
        funext I; exact Qb.toRingHom.injective ((congrFun this I).trans (hb I).symm))
  refine ⟨insert h₀ (H₀ ∪ Finset.univ.image fun i => t (.inl i)), fun f hf => by simp [hf], fun ϑ hK hκ1 hr hint => ?_⟩
  have hx : ∀ i, normValuation Ω (ϑ (t (.inl i))) = normValuation Ω (R₁.x i) := fun i => by
    have := hK (t (.inl i)) (by simp)
    rw [ht] at this; exact NNReal.eq this
  have h1 : ∀ f ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ f‖ ≤ 1 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hκ1 x hx
      · rw [hK x (by simp [show x ∈ H₀ from hx])]
        exact (R₁.valuation_le_one (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG (Algebra.subset_adjoin (Or.inr hx))) : ‖Qb x‖₊ ≤ 1)
    | algebraMap c => exact hκ1 _ ((bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c))
    | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  obtain ⟨c', s', y', W', -, hC⟩ := hA Ω (normValuation Ω) (ϑ : L →+* Ω) (fun f hf => (h1 f ((mem_groundAdjoin_iff hk H₀ f).1 hf) : ‖ϑ f‖₊ ≤ 1))
    (NNReal.eq ((hK h₀ (by simp)).trans (congrArg NNReal.toReal hv))) fun i => (hx i).trans_lt (R₁.x_mem i).2
  rw [image_groundAdjoin hk] at hC
  have haff := isAffineModel_adjoin_image p hκ h H₀ (exists_eq_div_adjoin_groundUnionSet Qb R₁ H₀ hG) ϑ h1
  have hq := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ringExpChar_eq (Ω := Ω) (p := p)
  subst hq
  refine ⟨⟨R₁.r, c', s', fun i => ϑ (t (.inl i)), y', W', centerSubalgebra (normValuation Ω) _, ⟨_, _, haff, rfl⟩, hC.x_mem, hC.y_mem, hC.W_mem, hC.max_eq,
    ⟨fun i h0 => ?_, fun e he => R₁.valIndep.2 e (by simpa only [hx] using he)⟩, hr, hC.res_pb, hC.res_pind, hint, hC.pb⟩, rfl,
    ⟨_, haff, rfl⟩, rfl, fun i => ⟨t (.inl i), ht _, rfl⟩⟩
  have := hx i
  rw [show ϑ (t (.inl i)) = 0 from h0, map_zero] at this
  exact R₁.monomialCoords_ne_zero i ((map_eq_zero _).1 this.symm)

end Desingularization.LogResolution.PushedBall.GroundAdjunction

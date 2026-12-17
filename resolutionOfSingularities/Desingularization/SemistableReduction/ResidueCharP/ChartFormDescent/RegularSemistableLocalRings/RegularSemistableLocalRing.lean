import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open IsLocalRing
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.RegularSemistableLocalRing

theorem exists_surjective_localization_map_of_comap_eq {A C : Type u} [CommRing A] [CommRing C] (φ : A →+* C) (hφ : Function.Surjective φ) (𝔮 : Ideal C) [𝔮.IsPrime]
    (𝔫 : Ideal A) [𝔫.IsPrime] (h𝔫 : 𝔮.comap φ = 𝔫) :
    ∃ ψ : Localization.AtPrime 𝔫 →+* Localization.AtPrime 𝔮, Function.Surjective ψ ∧
      RingHom.ker ψ = (RingHom.ker φ).map (algebraMap A (Localization.AtPrime 𝔫)) ∧
      ∀ a, ψ (algebraMap A _ a) = algebraMap C _ (φ a) := by
  subst h𝔫
  have hT : Submonoid.map φ (𝔮.comap φ).primeCompl = 𝔮.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨x, hy, rfl⟩
  refine ⟨IsLocalization.map (Localization.AtPrime 𝔮) φ (hT.symm ▸ Submonoid.le_comap_map _), ?_,
    IsLocalization.ker_map _ φ hT, fun a => IsLocalization.map_eq _ a⟩
  intro y
  obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl y
  obtain ⟨a, rfl⟩ := hφ c
  obtain ⟨s, hs⟩ := s
  obtain ⟨b, rfl⟩ := hφ s
  exact ⟨IsLocalization.mk' _ a (⟨b, hs⟩ : (𝔮.comap φ).primeCompl), IsLocalization.map_mk' _ _ _⟩

theorem comap_maximalIdeal_of_surjective {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (ψ : R →+* S)
    (hψ : Function.Surjective ψ) : (maximalIdeal S).comap ψ = maximalIdeal R :=
  have := Ideal.comap_isMaximal_of_surjective ψ hψ (K := maximalIdeal S)
  IsLocalRing.eq_maximalIdeal this

theorem map_maximalIdeal_of_surjective {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (ψ : R →+* S)
    (hψ : Function.Surjective ψ) : (maximalIdeal R).map ψ = maximalIdeal S := by
  rw [← comap_maximalIdeal_of_surjective ψ hψ, Ideal.map_comap_of_surjective _ hψ]

theorem exists_extend_to_regular_system_of_parameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {α : Type*} [Fintype α] (f : α → R)
    (hm : ∀ j, f j ∈ maximalIdeal R)
    (hi : ∀ a : α → R, ∑ j, a j * f j ∈ maximalIdeal R ^ 2 → ∀ j, a j ∈ maximalIdeal R) :
    ∃ (d : ℕ) (w : Fin d → R), Ideal.span (Set.range f ∪ Set.range w) = maximalIdeal R ∧
      ringKrullDim R = ((Fintype.card α + d : ℕ) : WithBot ℕ∞) := by
  classical
  let F : α → maximalIdeal R := fun j => ⟨f j, hm j⟩
  let v : α → CotangentSpace R := fun j => (maximalIdeal R).toCotangent (F j)
  have hv : LinearIndependent (ResidueField R) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    choose a ha using fun j => IsLocalRing.residue_surjective (g j)
    have h1 : (maximalIdeal R).toCotangent (∑ j, a j • F j) = 0 := by
      rw [map_sum, ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← ha j]
      exact (algebraMap_smul (ResidueField R) (a j) (v j)).symm
    rw [Ideal.toCotangent_eq_zero] at h1
    have h2 : ((∑ j, a j • F j : maximalIdeal R) : R) = ∑ j, a j * f j := by
      rw [Submodule.coe_sum]; rfl
    rw [h2] at h1
    rw [← ha j]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hi a h1 j)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span (ResidueField R) (Set.range v))
  let b := Module.finBasis (ResidueField R) W
  choose y hy using fun k => (maximalIdeal R).toCotangent_surjective (b k : CotangentSpace R)
  refine ⟨Module.finrank (ResidueField R) W, fun k => (y k : R), ?_, ?_⟩
  · have h1 : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' (Set.range F ∪ Set.range y)) = ⊤ := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, Submodule.span_union]
      have h3 : ((maximalIdeal R).toCotangent ∘ y) = (W.subtype ∘ b) := funext hy
      rw [h3, Set.range_comp W.subtype, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
      exact hW.sup_eq_top
    rw [CotangentSpace.span_image_eq_top_iff] at h1
    have h2 := congrArg (Submodule.map (maximalIdeal R).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_union, ← Set.range_comp,
      ← Set.range_comp] at h2
    exact h2
  · have h3 := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_eq_card hv] at h3
    rw [h3]
    exact ((IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance).symm

theorem isRegularLocalRing_quotient_of_uniformizer_mem_span {R₀ S R' : Type u} [CommRing R₀] [IsDomain R₀] [IsLocalRing R₀] [IsNoetherianRing R₀]
    [CommRing S] [IsLocalRing S] [CommRing R'] [IsLocalRing R']
    (ψT : R₀ →+* S) (hT : Function.Surjective ψT) (t : R₀) (hkT : RingHom.ker ψT = Ideal.span {t})
    (ψB : R₀ →+* R') (hB : Function.Surjective ψB) (ϖ : R₀) (hkB : RingHom.ker ψB = Ideal.span {ϖ}) (hϖ : ϖ ≠ 0)
    {α : Type*} [Fintype α] (x : α → R₀) (d : ℕ) (w' : Fin d → R')
    (hgen : Ideal.span (Set.range (ψB ∘ x) ∪ Set.range w') = maximalIdeal R')
    (hdim : ringKrullDim R' = ((Fintype.card α + d : ℕ) : WithBot ℕ∞))
    (hϖx : ψT ϖ ∈ Ideal.span (Set.range (ψT ∘ x))) :
    IsRegularLocalRing S ∧ ringKrullDim S = ((Fintype.card α + d : ℕ) : WithBot ℕ∞) ∧
      ∃ w : Fin d → S, Ideal.span (Set.range (ψT ∘ x) ∪ Set.range w) = maximalIdeal S := by
  classical
  choose w hw using fun k => hB (w' k)
  have hJ : (Ideal.span (Set.range x ∪ Set.range w)).map ψB = maximalIdeal R' := by
    rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← hgen]
    have : (ψB ∘ w) = w' := funext hw
    rw [this]
  have h0 : maximalIdeal R₀ = Ideal.span (Set.range x ∪ Set.range w) ⊔ Ideal.span {ϖ} := by
    rw [← comap_maximalIdeal_of_surjective ψB hB, ← hJ, Ideal.comap_map_of_surjective ψB hB, ← RingHom.ker_eq_comap_bot, hkB]
  have h1 : maximalIdeal S = Ideal.span (Set.range (ψT ∘ x) ∪ Set.range (ψT ∘ w)) := by
    rw [← map_maximalIdeal_of_surjective ψT hT, h0, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_union, ← Set.range_comp,
      ← Set.range_comp, Set.image_singleton]
    refine sup_eq_left.2 ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.span_mono Set.subset_union_left hϖx
  have hN : IsNoetherianRing S := isNoetherianRing_of_surjective R₀ S ψT hT
  have hle : (maximalIdeal S).spanFinrank ≤ Fintype.card α + d := by
    have h2 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le
      (Finset.univ.image (ψT ∘ x) ∪ Finset.univ.image (ψT ∘ w))
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_univ,
      Set.image_univ, ← h1] at h2
    refine h2.trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_))
    exact Finset.card_image_le.trans (by simp)
  have d1 : ringKrullDim R' + 1 ≤ ringKrullDim R₀ := by
    rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hB), hkB]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hϖ)
  have d2 : ringKrullDim R₀ ≤ ringKrullDim S + 1 := by
    have hj : Ideal.span {t} ≤ Ring.jacobson R₀ := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← hkT, ← comap_maximalIdeal_of_surjective ψT hT, RingHom.ker_eq_comap_bot]
      exact Ideal.comap_mono bot_le
    have h2 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (Ideal.span {t}) hj
    rw [← hkT, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hT), hkT] at h2
    have h3 : Submodule.spanFinrank (Ideal.span ({t} : Set R₀)) ≤ 1 := by
      simpa using Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le ({t} : Finset R₀)
    have h4 : ((Submodule.spanFinrank (Ideal.span ({t} : Set R₀)) : ℕ) : WithBot ℕ∞) ≤ 1 := by exact_mod_cast h3
    exact h2.trans (add_le_add le_rfl h4)
  have d3 : ringKrullDim S ≤ ((Fintype.card α + d : ℕ) : WithBot ℕ∞) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal S).trans (by exact_mod_cast hle)
  have d4 : ((Fintype.card α + d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S + 1 := by
    refine le_trans ?_ (d1.trans d2)
    rw [hdim]; norm_cast
  obtain ⟨hA, -⟩ := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.eq_natCast_and_add_one_eq_of_le d4 d3 le_rfl
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_, hA, fun k => ψT (w k), h1.symm⟩
  rw [hA]; exact_mod_cast hle

theorem isRegularLocalRing_of_ker_eq_span_not_mem_sq {R₀ S : Type u} [CommRing R₀] [IsRegularLocalRing R₀] [CommRing S]
    (ψT : R₀ →+* S) (hT : Function.Surjective ψT) (t : R₀) (hkT : RingHom.ker ψT = Ideal.span {t})
    (ht : t ∈ maximalIdeal R₀) (ht2 : t ∉ maximalIdeal R₀ ^ 2) : IsRegularLocalRing S := by
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton ht ht2
  exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq hkT.symm).trans (RingHom.quotientKerEquivOfSurjective hT))

theorem isRegularSemistableLocalRing_of_eq_unit_mul_prod {S : Type u} [CommRing S] [IsRegularLocalRing S] (ϖ : S) {α : Type*} [Fintype α] [Nonempty α]
    (x : α → S) (d : ℕ) (w : Fin d → S) (hgen : Ideal.span (Set.range x ∪ Set.range w) = maximalIdeal S)
    (hdim : ringKrullDim S = ((Fintype.card α + d : ℕ) : WithBot ℕ∞)) (e : Sˣ) (he : ϖ = e * ∏ j, x j) :
    IsRegularSemistableLocalRing S ϖ := by
  refine ⟨inferInstance, fun _ => ?_⟩
  let ε : α ⊕ Fin d ≃ Fin (Fintype.card α + d) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨Fintype.card α + d, Sum.elim x w ∘ ε.symm,
    Finset.univ.map (Function.Embedding.inl.trans ε.toEmbedding), e, ?_, ?_, hdim, ?_⟩
  · exact (Finset.map_nonempty).2 Finset.univ_nonempty
  · intro y
    rw [ε.symm.surjective.range_comp, Set.Sum.elim_range, hgen, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  · rw [Finset.prod_map, he]
    simp

end Desingularization.SemistableReduction.LevelIdeals.RegularSemistableLocalRing

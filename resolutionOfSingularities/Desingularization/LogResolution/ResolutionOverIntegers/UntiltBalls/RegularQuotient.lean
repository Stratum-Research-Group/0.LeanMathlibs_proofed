import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace RegularQuotientCotangent

open IsLocalRing

noncomputable def cotangentImage {B : Type*} [CommRing B] [IsLocalRing B] (L : Ideal B) :
    Submodule (ResidueField B) (CotangentSpace B) :=
  Submodule.span (ResidueField B) ((maximalIdeal B).toCotangent '' {x | (x : B) ∈ L})

theorem maximalIdeal_quotient_eq_map {B : Type*} [CommRing B] [IsLocalRing B] (L : Ideal B) [IsLocalRing (B ⧸ L)] :
    maximalIdeal (B ⧸ L) = (maximalIdeal B).map (Ideal.Quotient.mk L) := by
  have : IsLocalHom (Ideal.Quotient.mk L) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk L),
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem finrank_quot_cotangentImage_le_spanFinrank {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (L : Ideal B)
    (hL : L ≤ maximalIdeal B) [IsLocalRing (B ⧸ L)] :
    Module.finrank (ResidueField B) (CotangentSpace B ⧸ cotangentImage L) ≤
      (maximalIdeal (B ⧸ L)).spanFinrank := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal (B ⧸ L))).exists_span_finset_card_eq_spanFinrank
  choose y hy using fun t : s => Ideal.Quotient.mk_surjective (t : B ⧸ L)
  have : IsLocalHom (Ideal.Quotient.mk L) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hym : ∀ t, y t ∈ maximalIdeal B := fun t => by
    rw [← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk L), Ideal.mem_comap, hy t, ← hspan]
    exact Submodule.subset_span t.2
  have hm : Ideal.span (Set.range y) ⊔ L = maximalIdeal B := by
    have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective
      (Ideal.span (Set.range y))
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.map_span, ← Set.range_comp] at h1
    have h2 : Set.range (Ideal.Quotient.mk L ∘ y) = (s : Set (B ⧸ L)) := by
      ext z; constructor
      · rintro ⟨t, rfl⟩; simp only [Function.comp_apply, hy t]; exact t.2
      · intro hz; exact ⟨⟨z, hz⟩, by simp [hy]⟩
    rw [h2] at h1
    rw [← h1, ← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk L), ← hspan]
  let σs : Set (maximalIdeal B) := Set.range (fun t => (⟨y t, hym t⟩ : maximalIdeal B)) ∪
    {x | (x : B) ∈ L}
  have hσ : Submodule.span B σs = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal B).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine Eq.trans ?_ hm
    rw [Set.image_union]
    refine (Submodule.span_union _ _).trans ?_
    congr 1
    · congr 1; rw [← Set.range_comp]; rfl
    · apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩; exact hx
      · intro z hz; exact Ideal.subset_span ⟨⟨z, hL hz⟩, hz, rfl⟩
  have h1 := (CotangentSpace.span_image_eq_top_iff (R := B)).mpr hσ
  let cy : s → CotangentSpace B := fun t => (maximalIdeal B).toCotangent ⟨y t, hym t⟩
  rw [Set.image_union, Submodule.span_union, ← Set.range_comp] at h1
  have h3 : (Submodule.span (ResidueField B) (Set.range cy)).map (cotangentImage L).mkQ = ⊤ := by
    have := congrArg (Submodule.map (cotangentImage L).mkQ) h1
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_mkQ] at this
    rw [← this]
    have h0 : (Submodule.span (ResidueField B) ((maximalIdeal B).toCotangent '' {x | (x : B) ∈ L})).map
        (cotangentImage L).mkQ = ⊥ := by
      exact Submodule.mkQ_map_self _
    rw [h0, sup_bot_eq]; rfl
  rw [Submodule.map_span, ← Set.range_comp] at h3
  have h4 := finrank_range_le_card (R := ResidueField B) ((cotangentImage L).mkQ ∘ cy)
  rw [Set.finrank, h3, finrank_top] at h4
  rw [← hs]; simpa using h4

theorem spanFinrank_maximalIdeal_quotient_le_finrank {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (L : Ideal B)
    [IsLocalRing (B ⧸ L)] {σ : Type*} (r : σ → B) (hr : ∀ j, r j ∈ maximalIdeal B)
    (hrL : ∀ j, r j ∈ L) :
    (maximalIdeal (B ⧸ L)).spanFinrank ≤ Module.finrank (ResidueField B)
      (CotangentSpace B ⧸ Submodule.span (ResidueField B)
        (Set.range fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩)) := by
  classical
  let κ := ResidueField B
  let V := CotangentSpace B
  let v : σ → V := fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩
  let K : Submodule κ V := Submodule.span κ (Set.range v)
  let e := Module.finrank κ (V ⧸ K)
  let bW := Module.finBasis κ (V ⧸ K)
  have hsurj : Function.Surjective (maximalIdeal B).toCotangent := Ideal.toCotangent_surjective _
  choose w hw using fun i : Fin e => K.mkQ_surjective (bW i)
  have hex : ∀ i : Fin e, ∃ x : B, ∃ hx : x ∈ maximalIdeal B,
      (maximalIdeal B).toCotangent ⟨x, hx⟩ = w i := fun i => by
    obtain ⟨y, hy⟩ := hsurj (w i); exact ⟨y, y.2, hy⟩
  choose g hgm hg using hex
  have hspan : Ideal.span (Set.range r ∪ Set.range (fun i : Fin e => g i))
      = maximalIdeal B := by
    let s : Set (maximalIdeal B) := Set.range (fun j => (⟨r j, hr j⟩ : maximalIdeal B)) ∪
      Set.range (fun i => (⟨g i, hgm i⟩ : maximalIdeal B))
    have h1 : Submodule.span κ ((maximalIdeal B).toCotangent '' s) = ⊤ := by
      set S' := Submodule.span κ ((maximalIdeal B).toCotangent '' s)
      have hKS : K ≤ S' := by
        apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩; exact ⟨⟨r j, hr j⟩, Or.inl ⟨j, rfl⟩, rfl⟩
      have hmap : S'.map K.mkQ = ⊤ := by
        rw [eq_top_iff, ← bW.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨w i, Submodule.subset_span ⟨⟨g i, hgm i⟩, Or.inr ⟨i, rfl⟩, hg i⟩, hw i⟩
      have := Submodule.comap_map_mkQ K S'
      rw [hmap, Submodule.comap_top, sup_eq_right.mpr hKS] at this
      exact this.symm
    rw [CotangentSpace.span_image_eq_top_iff] at h1
    have h2 := congrArg (Submodule.map (maximalIdeal B).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
    refine Eq.trans ?_ h2
    congr 1
    ext x
    simp only [s, Set.mem_union, Set.mem_range, Set.mem_image]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨⟨r j, hr j⟩, Or.inl ⟨j, rfl⟩, rfl⟩
      · exact ⟨⟨g i, hgm i⟩, Or.inr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨y, (⟨j, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have hmC : maximalIdeal (B ⧸ L) =
      Ideal.span (Set.range (fun i : Fin e => Ideal.Quotient.mk L (g i))) := by
    rw [maximalIdeal_quotient_eq_map, ← hspan, Ideal.map_span, Set.image_union, Ideal.span_union]
    have h0 : Ideal.span (Ideal.Quotient.mk L '' Set.range r) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hrL j)
    rw [h0, bot_sup_eq, ← Set.range_comp]
    rfl
  rw [hmC]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ, e, K, v, κ, V])

end RegularQuotientCotangent

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent in
theorem isRegularLocalRing_quotient_iff : RegularQuotientIffCotangentIndependent := by
  intro B _ _ I hIm
  constructor
  · intro hreg
    classical
    let κ := ResidueField B
    let T : Set (maximalIdeal B) := {x | (x : B) ∈ I}
    obtain ⟨b, hbS, hbspan, hbli⟩ :=
      exists_linearIndependent κ ((maximalIdeal B).toCotangent '' T)
    have : Finite b := hbli.finite
    let c := Nat.card b
    let eb : Fin c ≃ b := (Finite.equivFin b).symm
    have hx : ∀ j : Fin c, ∃ x : maximalIdeal B, (x : B) ∈ I ∧
        (maximalIdeal B).toCotangent x = (eb j : CotangentSpace B) := fun j => by
      obtain ⟨x, hx, h⟩ := hbS (eb j).2; exact ⟨x, hx, h⟩
    choose x hxI hxc using hx
    let F : Fin c → B := fun j => (x j : B)
    have hF : ∀ j, F j ∈ maximalIdeal B := fun j => (x j).2
    have hcls : (fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) =
        Subtype.val ∘ eb := funext fun j => hxc j
    have hli : LinearIndependent κ (fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) := by
      rw [hcls]; exact hbli.comp eb eb.injective
    have hJI : Ideal.span (Set.range F) ≤ I :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hxI j)
    obtain ⟨_, hregJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent F hF hli
    have hK : Submodule.span κ (Set.range fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) =
        cotangentImage I := by
      rw [hcls, eb.surjective.range_comp, Subtype.range_coe, hbspan]; rfl
    have hup := spanFinrank_maximalIdeal_quotient_le_finrank (Ideal.span (Set.range F)) F hF (fun j => Ideal.subset_span ⟨j, rfl⟩)
    rw [hK] at hup
    have hlow := finrank_quot_cotangentImage_le_spanFinrank I hIm
    have hdimJ : ringKrullDim (B ⧸ Ideal.span (Set.range F)) ≤
        ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) :=
      (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hup.trans hlow)
    have hdimI : ringKrullDim (B ⧸ I) = ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) :=
      IsRegularLocalRing.spanFinrank_maximalIdeal.symm
    refine ⟨c, F, hF, le_antisymm ?_ hJI, hli⟩
    intro z hz
    by_contra hzJ
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (B ⧸ Ideal.span (Set.range F))
    let zb := Ideal.Quotient.mk (Ideal.span (Set.range F)) z
    have hz0 : zb ≠ 0 := fun h => hzJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hz0)
    let f1 : B ⧸ Ideal.span (Set.range F) →+* B ⧸ I := Ideal.Quotient.factor hJI
    have hf1z : ∀ a ∈ Ideal.span {zb}, f1 a = 0 := by
      intro a ha
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      have : f1 zb = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      rw [this, mul_zero]
    let f2 := Ideal.Quotient.lift (Ideal.span {zb}) f1 hf1z
    have hf2 : Function.Surjective f2 := by
      intro w
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a), rfl⟩
    have hle := ringKrullDim_le_of_surjective f2 hf2
    have h := (add_le_add hle (le_refl (1 : WithBot ℕ∞))).trans (hdrop.trans hdimJ)
    rw [hdimI] at h
    have h' : (maximalIdeal (B ⧸ I)).spanFinrank + 1 ≤ (maximalIdeal (B ⧸ I)).spanFinrank := by
      exact_mod_cast h
    omega
  · rintro ⟨c, F, hF, rfl, hli⟩
    obtain ⟨_, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent F hF hli
    exact h

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

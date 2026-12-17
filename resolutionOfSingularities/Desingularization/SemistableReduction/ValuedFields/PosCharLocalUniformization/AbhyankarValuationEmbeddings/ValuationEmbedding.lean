import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.ValuationInvariants
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

structure ValuationEmbedding (k k' Ω Ω' : Type u) [Field k] [Field k'] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k' Ω']
    (w : Valuation Ω ℝ≥0) (w' : Valuation Ω' ℝ≥0) where
  e : k ≃+* k'
  ι : Ω →+* Ω'
  he : ∀ a, ι (algebraMap k Ω a) = algebraMap k' Ω' (e a)
  hw : ∀ x, w' (ι x) = w x

namespace ValuationEmbedding
variable {k k' Ω Ω' : Type u} [Field k] [Field k'] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k' Ω']
  {w : Valuation Ω ℝ≥0} {w' : Valuation Ω' ℝ≥0} (E : ValuationEmbedding k k' Ω Ω' w w')

noncomputable def precomp (y : Ω') : Ω := by
  classical exact if h : ∃ x, E.ι x = y then h.choose else 0

theorem preimage_spec {y : Ω'} (h : ∃ x, E.ι x = y) : E.ι (E.precomp y) = y := by
  unfold precomp
  rw [dif_pos h]
  exact h.choose_spec

theorem ι_algEquiv_symm (c : k') : E.ι (algebraMap k Ω (E.e.symm c)) = algebraMap k' Ω' c := by
  rw [E.he, RingEquiv.apply_symm_apply]

theorem mem_valuationSubring (c : k) : c ∈ valuationRing k w ↔ E.e c ∈ valuationRing k' w' := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, comap_eq E.e E.ι E.he E.hw]

noncomputable def valuationRingMap : valuationRing k' w' →+* valuationRing k w where
  toFun c := ⟨E.e.symm c, (E.mem_valuationSubring _).2 (by rw [RingEquiv.apply_symm_apply]; exact c.2)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem ι_algebraMap (c : valuationRing k' w') : E.ι (algebraMap (valuationRing k w) Ω (E.valuationRingMap c)) = algebraMap (valuationRing k' w') Ω' c := by
  show E.ι (algebraMap k Ω (E.e.symm c)) = algebraMap k' Ω' c
  exact E.ι_algEquiv_symm c

theorem ι_algebraMap_apply (c : valuationRing k w) :
    E.ι (algebraMap (valuationRing k w) Ω c) = algebraMap (valuationRing k' w') Ω' ⟨E.e c, (E.mem_valuationSubring _).1 c.2⟩ := E.he c

noncomputable def comapSubring (S' : Subalgebra (valuationRing k' w') Ω') : Subalgebra (valuationRing k w) Ω where
  carrier := E.ι ⁻¹' S'
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_preimage, SetLike.mem_coe, map_mul] at *; exact mul_mem ha hb
  one_mem' := by simp only [Set.mem_preimage, SetLike.mem_coe, map_one]; exact one_mem _
  add_mem' {a b} ha hb := by
    simp only [Set.mem_preimage, SetLike.mem_coe, map_add] at *; exact add_mem ha hb
  zero_mem' := by simp only [Set.mem_preimage, SetLike.mem_coe, map_zero]; exact zero_mem _
  algebraMap_mem' c := by
    show E.ι (algebraMap (valuationRing k w) Ω c) ∈ S'
    rw [E.ι_algebraMap_apply]
    exact S'.algebraMap_mem _

noncomputable def mapSubring (A : Subalgebra (valuationRing k w) Ω) : Subalgebra (valuationRing k' w') Ω' where
  carrier := E.ι '' A
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.mem_coe.2 (mul_mem (SetLike.mem_coe.1 ha) (SetLike.mem_coe.1 hb)), map_mul _ _ _⟩
  one_mem' := ⟨1, SetLike.mem_coe.2 (one_mem _), map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, SetLike.mem_coe.2 (add_mem (SetLike.mem_coe.1 ha) (SetLike.mem_coe.1 hb)), map_add _ _ _⟩
  zero_mem' := ⟨0, SetLike.mem_coe.2 (zero_mem _), map_zero _⟩
  algebraMap_mem' c := ⟨algebraMap (valuationRing k w) Ω (E.valuationRingMap c), SetLike.mem_coe.2 (A.algebraMap_mem _), E.ι_algebraMap c⟩

theorem mem_map {A : Subalgebra (valuationRing k w) Ω} {y : Ω'} : y ∈ E.mapSubring A ↔ ∃ x ∈ A, E.ι x = y := Iff.rfl

theorem image_adjoin (s : Set Ω) :
    E.ι '' (Algebra.adjoin (valuationRing k w) s : Set Ω) = (Algebra.adjoin (valuationRing k' w') (E.ι '' s) : Set Ω') := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Algebra.adjoin (valuationRing k w) s := hx
    clear hx
    show E.ι x ∈ Algebra.adjoin (valuationRing k' w') (E.ι '' s)
    induction hx' using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r => rw [E.ι_algebraMap_apply]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · intro hy
    have hy' : y ∈ Algebra.adjoin (valuationRing k' w') (E.ι '' s) := hy
    clear hy
    induction hy' using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, SetLike.mem_coe.2 (Algebra.subset_adjoin hx), rfl⟩
    | algebraMap r =>
      exact ⟨algebraMap (valuationRing k w) Ω (E.valuationRingMap r), SetLike.mem_coe.2 (Subalgebra.algebraMap_mem _ _), E.ι_algebraMap r⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, SetLike.mem_coe.2 (add_mem (SetLike.mem_coe.1 ha) (SetLike.mem_coe.1 hb)), map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, SetLike.mem_coe.2 (mul_mem (SetLike.mem_coe.1 ha) (SetLike.mem_coe.1 hb)), map_mul _ _ _⟩

theorem comap_adjoin (s' : Set Ω') (hs : ∀ y ∈ s', ∃ x, E.ι x = y) :
    E.comapSubring (Algebra.adjoin (valuationRing k' w') s') = Algebra.adjoin (valuationRing k w) (E.precomp '' s') := by
  have h1 : E.ι '' (E.precomp '' s') = s' := by
    rw [Set.image_image]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      show E.ι (E.precomp z) ∈ s'
      rw [E.preimage_spec (hs z hz)]
      exact hz
    · intro hy
      exact ⟨y, hy, E.preimage_spec (hs y hy)⟩
  have h2 : (Algebra.adjoin (valuationRing k' w') s' : Set Ω') =
      E.ι '' (Algebra.adjoin (valuationRing k w) (E.precomp '' s') : Set Ω) := by
    rw [E.image_adjoin, h1]
  ext x
  show E.ι x ∈ (Algebra.adjoin (valuationRing k' w') s' : Set Ω') ↔ _
  rw [h2]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rw [E.ι.injective hzx] at hz
    exact hz
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem fg_map {A : Subalgebra (valuationRing k w) Ω} (h : A.FG) : (E.mapSubring A).FG := by
  classical
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.image E.ι, ?_⟩
  ext y
  rw [Finset.coe_image, ← SetLike.mem_coe, ← E.image_adjoin]
  exact Iff.rfl

theorem fg_comap {B' : Subalgebra (valuationRing k' w') Ω'} (h : B'.FG) (hs : ∀ y ∈ B', ∃ x, E.ι x = y) :
    (E.comapSubring B').FG := by
  classical
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.image E.precomp, ?_⟩
  rw [Finset.coe_image, E.comap_adjoin _ (fun y hy => hs y (Algebra.subset_adjoin hy))]

variable {K : IntermediateField k Ω} {K' : IntermediateField k' Ω'}

theorem isAffine_map (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) {A : Subalgebra (valuationRing k w) Ω} (hA : IsAffine w K A) :
    IsAffine w' K' (E.mapSubring A) := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨E.fg_map h1, ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [E.hw]
    exact h2 x hx
  · obtain ⟨x, hx, rfl⟩ := (hK f).1 hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (h3 x).1 hx
    exact ⟨E.ι g, E.mem_map.2 ⟨g, hg, rfl⟩, E.ι h, E.mem_map.2 ⟨h, hh, rfl⟩, map_div₀ _ _ _⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
    rw [← map_div₀]
    exact (hK _).2 ⟨g / h, (h3 _).2 ⟨g, hg, h, hh, rfl⟩, rfl⟩

theorem range_of_isAffine (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) {B' : Subalgebra (valuationRing k' w') Ω'}
    (hB : IsAffine w' K' B') : ∀ y ∈ B', ∃ x, E.ι x = y := by
  intro y hy
  obtain ⟨x, -, hx⟩ := (hK y).1 ((hB.2.2 y).2 ⟨y, hy, 1, one_mem _, (div_one y).symm⟩)
  exact ⟨x, hx⟩

theorem isAffine_comap (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) {B' : Subalgebra (valuationRing k' w') Ω'}
    (hB : IsAffine w' K' B') : IsAffine w K (E.comapSubring B') := by
  have hr := E.range_of_isAffine hK hB
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨E.fg_comap h1 hr, fun f hf => ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rw [← E.hw]
    exact h2 _ hf
  · obtain ⟨g', hg', h', hh', he'⟩ := (h3 (E.ι f)).1 ((hK _).2 ⟨f, hf, rfl⟩)
    refine ⟨E.precomp g', ?_, E.precomp h', ?_, E.ι.injective ?_⟩
    · show E.ι (E.precomp g') ∈ B'
      rw [E.preimage_spec (hr g' hg')]
      exact hg'
    · show E.ι (E.precomp h') ∈ B'
      rw [E.preimage_spec (hr h' hh')]
      exact hh'
    · rw [map_div₀, E.preimage_spec (hr g' hg'), E.preimage_spec (hr h' hh')]
      exact he'
  · rintro ⟨g, hg, h, hh, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hK _).1 ((h3 _).2 ⟨E.ι g, hg, E.ι h, hh, map_div₀ _ _ _⟩)
    rw [E.ι.injective hxe] at hx
    exact hx

theorem center_comap {B' : Subalgebra (valuationRing k' w') Ω'} (hr : ∀ y ∈ B', ∃ x, E.ι x = y)
    {R' : Subalgebra (valuationRing k' w') Ω'} (hR : (R' : Set Ω') = valuationCenter w' B') :
    ((E.comapSubring R' : Subalgebra (valuationRing k w) Ω) : Set Ω) = valuationCenter w (E.comapSubring B') := by
  ext f
  show E.ι f ∈ (R' : Set Ω') ↔ _
  rw [hR]
  constructor
  · rintro ⟨g', hg', h', hh', h1, he'⟩
    refine ⟨E.precomp g', ?_, E.precomp h', ?_, ?_, E.ι.injective ?_⟩
    · show E.ι (E.precomp g') ∈ B'
      rw [E.preimage_spec (hr g' hg')]
      exact hg'
    · show E.ι (E.precomp h') ∈ B'
      rw [E.preimage_spec (hr h' hh')]
      exact hh'
    · rw [← E.hw, E.preimage_spec (hr h' hh')]
      exact h1
    · rw [map_div₀, E.preimage_spec (hr g' hg'), E.preimage_spec (hr h' hh')]
      exact he'
  · rintro ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨E.ι g, hg, E.ι h, hh, by rw [E.hw]; exact h1, map_div₀ _ _ _⟩

end ValuationEmbedding
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer

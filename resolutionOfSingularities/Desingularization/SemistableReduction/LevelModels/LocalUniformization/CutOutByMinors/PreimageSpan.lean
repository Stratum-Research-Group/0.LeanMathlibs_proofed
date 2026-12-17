import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ColonIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoherentHorizontalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HorizontalPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

section
variable {L : Type u} [Field L] [Algebra k L]

theorem mem_idealSpan_iff_mem_span {O : Subalgebra vk.integer L} (S : Set O) (x : O) :
    x ∈ Ideal.span S ↔ (x : L) ∈ span O (Subtype.val '' S) := by
  constructor
  · intro h
    have h' : x ∈ Submodule.span O S := h
    induction h' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => exact (Submodule.span O (Subtype.val '' S)).zero_mem
    | add x y _ _ hx hy => exact (Submodule.span O (Subtype.val '' S)).add_mem (hx ‹_›) (hy ‹_›)
    | smul a x _ hx => exact mul_mem_span a.2 (hx ‹_›)
  · intro h
    have key : ∀ y ∈ span O (Subtype.val '' S), ∃ hy : y ∈ O, (⟨y, hy⟩ : O) ∈ Ideal.span S := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, rfl⟩ := hy
        exact ⟨s.2, Ideal.subset_span hs⟩
      | zero => exact ⟨O.zero_mem, (Ideal.span S).zero_mem⟩
      | add y z _ _ hy hz =>
        obtain ⟨h1, h2⟩ := hy
        obtain ⟨h3, h4⟩ := hz
        exact ⟨O.add_mem h1 h3, (Ideal.span S).add_mem h2 h4⟩
      | smul a y _ hy =>
        obtain ⟨h1, h2⟩ := hy
        exact ⟨O.mul_mem a.2 h1, Ideal.mul_mem_left _ a h2⟩
    exact (key _ h).2

theorem exists_ne_zero_mul_mem_of_isFractionSubalgebra {B : Subalgebra vk.integer L} (hf : IsFractionSubalgebra B) {M : Set L} (hM : M.Finite) :
    ∃ d ∈ B, d ≠ 0 ∧ ∀ m ∈ M, d * m ∈ B := by
  induction M, hM using Set.Finite.induction_on with
  | empty => exact ⟨1, B.one_mem, one_ne_zero, fun m hm => absurd hm (Set.notMem_empty m)⟩
  | @insert a s _ _ ih =>
    obtain ⟨d, hd, hd0, hds⟩ := ih
    obtain ⟨p, hp, q, hq, hq0, hpq⟩ := hf a
    refine ⟨d * q, B.mul_mem hd hq, mul_ne_zero hd0 hq0, fun m hm => ?_⟩
    rcases hm with rfl | hm
    · have : d * q * m = d * p := by rw [hpq]; field_simp
      rw [this]; exact B.mul_mem hd hp
    · have : d * q * m = q * (d * m) := by ring
      rw [this]; exact B.mul_mem hq (hds m hm)

theorem span_eq_span_mul_of_eq_span {B N : Subalgebra vk.integer L} (hBN : B ≤ N) {U : Set L} (hU : (N : Set L) = span B U) (T : Set L) :
    span N T = span B (Set.image2 (fun u t => u * t) U T) := by
  have hUN : ∀ u ∈ U, u ∈ N := fun u hu => by
    have : u ∈ (N : Set L) := by rw [hU]; exact Submodule.subset_span hu
    exact this
  have L1 : ∀ y ∈ span B U, ∀ t ∈ T, y * t ∈ span B (Set.image2 (fun u t => u * t) U T) := by
    intro y hy t ht
    induction hy using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span ⟨u, hu, t, ht, rfl⟩
    | zero => rw [zero_mul]; exact (Submodule.span B _).zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact (Submodule.span B _).add_mem hx hy
    | smul b x _ hx =>
      have e : b • x * t = (b : L) * (x * t) := by
        show (b : L) * x * t = _
        ring
      rw [e]; exact mul_mem_span b.2 hx
  have L2 : ∀ a ∈ N, ∀ x ∈ span B (Set.image2 (fun u t => u * t) U T),
      a * x ∈ span B (Set.image2 (fun u t => u * t) U T) := by
    intro a ha x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, t, ht, rfl⟩ := hx
      have h1 : a * u ∈ span B U := by rw [← hU]; exact N.mul_mem ha (hUN u hu)
      have h := L1 _ h1 t ht
      show a * (u * t) ∈ _
      rw [← mul_assoc]; exact h
    | zero => rw [mul_zero]; exact (Submodule.span B _).zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact (Submodule.span B _).add_mem hx hy
    | smul b x _ hx =>
      have e : a * b • x = (b : L) * (a * x) := by
        show a * ((b : L) * x) = _
        ring
      rw [e]; exact mul_mem_span b.2 hx
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      have h1 : (1 : L) ∈ span B U := by rw [← hU]; exact N.one_mem
      have := L1 1 h1 t ht
      rwa [one_mul] at this
    | zero => exact (Submodule.span B _).zero_mem
    | add x y _ _ hx hy => exact (Submodule.span B _).add_mem hx hy
    | smul a x _ hx => exact L2 a a.2 x hx
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, t, ht, rfl⟩ := hx
      exact mul_mem_span (hUN u hu) (Submodule.subset_span ht)
    | zero => exact (Submodule.span N _).zero_mem
    | add x y _ _ hx hy => exact (Submodule.span N _).add_mem hx hy
    | smul b x _ hx => exact mul_mem_span (hBN b.2) hx
end

theorem exists_finite_span_eq_preimage_span (hB : SpecLocalizationProperties vk) (hρ : IsResidueMap ξ ρ) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O) (hOξ : O ≤ ξ)
    (hfr : IsFractionSubalgebra (residueImage ρ O)) {P : Set K} (hPf : P.Finite) (hPO : P ⊆ O)
    (hP : ∀ f ∈ O, ¬ IsUnitIn ξ f → f ∈ span O P) (hP' : ∀ f ∈ P, ¬ IsUnitIn ξ f) {M : Set K'} (hM : M.Finite) :
    ∃ S : Set K, S.Finite ∧ S ⊆ O ∧ ∀ f (h : f ∈ O), ρ ⟨f, hOξ h⟩ ∈ span (residueImage ρ O) M ↔ f ∈ span O S := by
  classical
  obtain ⟨d, hd, hd0, hdM⟩ := exists_ne_zero_mul_mem_of_isFractionSubalgebra hfr hM
  obtain ⟨D, hDO, rfl⟩ := mem_residueImage.1 hd
  have hl : ∀ m : K', ∃ a : ξ, m ∈ M → (a : K) ∈ O ∧ ρ a = ρ D * m := by
    intro m
    by_cases hm : m ∈ M
    · obtain ⟨a, ha, hae⟩ := mem_residueImage.1 (hdM m hm)
      exact ⟨a, fun _ => ⟨ha, hae⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose a ha using hl
  obtain ⟨r, hr⟩ : ∃ r : O →ₐ[vk.integer] K', ∀ x : O, r x = ρ ⟨x, hOξ x.2⟩ :=
    ⟨ρ.comp (Subalgebra.inclusion hOξ), fun _ => rfl⟩
  obtain ⟨G, hGmem⟩ : ∃ G : Set O, ∀ x : O, x ∈ G ↔ ((∃ m ∈ M, (a m : K) = x) ∨ (x : K) ∈ P) :=
    ⟨{x | (∃ m ∈ M, (a m : K) = x) ∨ (x : K) ∈ P}, fun _ => Iff.rfl⟩
  have hGf : G.Finite := by
    have h1 : (Subtype.val ⁻¹' ((fun m => (a m : K)) '' M ∪ P) : Set O).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn ((hM.image _).union hPf)
    refine h1.subset fun x hx => ?_
    rcases (hGmem x).1 hx with ⟨m, hm, e⟩ | h
    · exact Or.inl ⟨m, hm, e⟩
    · exact Or.inr h
  have hfg := ((hB.chart hO).1 (Ideal.span G) (Ideal.span {(⟨D, hDO⟩ : O)}) (Submodule.fg_span hGf)
    (Submodule.fg_span_singleton _)).2
  obtain ⟨S₀, hS₀⟩ := hfg
  have hS₀' : Ideal.span (S₀ : Set O) = (Ideal.span G).colon (Ideal.span {(⟨D, hDO⟩ : O)} : Set O) := hS₀
  have hPG : ∀ x : O, r x = 0 → x ∈ Ideal.span G := by
    intro x hx
    rw [hr] at hx
    have h1 : ¬ IsUnitIn ξ (x : K) := (hρ.2 ⟨x, hOξ x.2⟩).1 hx
    have h2 := hP x x.2 h1
    have e : Subtype.val '' {y : O | (y : K) ∈ P} = P := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, hPO hz⟩, hz, rfl⟩
    rw [← e] at h2
    exact Ideal.span_mono (fun y hy => (hGmem y).2 (Or.inr hy)) ((mem_idealSpan_iff_mem_span _ x).2 h2)
  have C1 : ∀ z ∈ span (residueImage ρ O) M, ∃ g ∈ Ideal.span G, r g = ρ D * z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem m hm =>
      exact ⟨⟨a m, (ha m hm).1⟩, Ideal.subset_span ((hGmem _).2 (Or.inl ⟨m, hm, rfl⟩)), (hr _).trans (ha m hm).2⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by rw [map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, hg, e⟩ := hx
      obtain ⟨g', hg', e'⟩ := hy
      exact ⟨g + g', Ideal.add_mem _ hg hg', by rw [map_add, e, e', mul_add]⟩
    | smul b x _ hx =>
      obtain ⟨g, hg, e⟩ := hx
      obtain ⟨c, hc, hcb⟩ := mem_residueImage.1 b.2
      refine ⟨⟨c, hc⟩ * g, Ideal.mul_mem_left _ _ hg, ?_⟩
      have e1 : r ⟨c, hc⟩ = (b : K') := (hr _).trans hcb
      have e2 : b • x = (b : K') * x := rfl
      rw [map_mul, e, e1, e2]; ring
  have C2 : ∀ g ∈ Ideal.span G, ∃ z ∈ span (residueImage ρ O) M, r g = ρ D * z := by
    intro g hg
    have hg' : g ∈ Submodule.span O G := hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      rcases (hGmem g).1 hg with ⟨m, hm, e⟩ | hgP
      · refine ⟨m, Submodule.subset_span hm, ?_⟩
        have e1 : r g = ρ (a m) := (hr g).trans (congrArg ρ (Subtype.ext e.symm))
        rw [e1, (ha m hm).2]
      · refine ⟨0, (Submodule.span (residueImage ρ O) M).zero_mem, ?_⟩
        rw [mul_zero, hr]
        exact (hρ.2 ⟨g, hOξ g.2⟩).2 (hP' _ hgP)
    | zero => exact ⟨0, (Submodule.span (residueImage ρ O) M).zero_mem, by rw [map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, hz, e⟩ := hx
      obtain ⟨z', hz', e'⟩ := hy
      exact ⟨z + z', (Submodule.span (residueImage ρ O) M).add_mem hz hz', by rw [map_add, e, e', mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨z, hz, e⟩ := hx
      refine ⟨r c * z, mul_mem_span (by rw [hr]; exact map_mem_residueImage _ c.2) hz, ?_⟩
      rw [smul_eq_mul, map_mul, e]; ring
  refine ⟨Subtype.val '' (S₀ : Set O), S₀.finite_toSet.image _, ?_, fun f h => ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    exact s.2
  refine Iff.trans ?_ (mem_idealSpan_iff_mem_span (S₀ : Set O) ⟨f, h⟩)
  rw [hS₀', Submodule.mem_colon]
  have hrD : r ⟨D, hDO⟩ = ρ D := hr _
  have hrf : r ⟨f, h⟩ = ρ ⟨f, hOξ h⟩ := hr _
  constructor
  · intro hz
    obtain ⟨g, hg, e⟩ := C1 _ hz
    have h0 : (⟨D, hDO⟩ : O) * ⟨f, h⟩ - g ∈ Ideal.span G :=
      hPG _ (by rw [map_sub, map_mul, e, hrD, hrf, sub_self])
    have h1 : (⟨D, hDO⟩ : O) * ⟨f, h⟩ ∈ Ideal.span G := by
      have := Ideal.add_mem _ h0 hg
      rwa [sub_add_cancel] at this
    intro s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    have e3 : (⟨f, h⟩ : O) • (c * (⟨D, hDO⟩ : O)) = c * ((⟨D, hDO⟩ : O) * ⟨f, h⟩) := by
      rw [smul_eq_mul]; ring
    rw [e3]; exact Ideal.mul_mem_left _ _ h1
  · intro hc
    have h1 := hc ⟨D, hDO⟩ (Ideal.subset_span rfl)
    obtain ⟨z, hz, e⟩ := C2 _ h1
    rw [smul_eq_mul, map_mul, hrD, hrf] at e
    have e4 : ρ ⟨f, hOξ h⟩ = z := mul_left_cancel₀ hd0 (by rw [← e, mul_comm])
    rw [e4]; exact hz

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties

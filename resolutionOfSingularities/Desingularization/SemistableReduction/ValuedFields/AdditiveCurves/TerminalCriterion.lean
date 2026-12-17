import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableClosureDensity
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableReductionInvariant

variable (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem isTerminal_of_eq_zero [IsAlgClosed Ω] (hHBasic : HenselizationUniversalProperty k Ω w) (hClosAlg : AlgebraicClosureExtension k Ω w)
    (hRankTranscendenceBounds : RationalRankResidueTranscendenceDegreeBounds k Ω w) (hLocUnifImmediate : LocalUniformization.LocalUniformizationOfImmediate k Ω w) {L M C : IntermediateField k Ω}
    (hLfin : Algebra.EssFiniteType k L) (hMfin : Algebra.EssFiniteType k M) (hML : M ≤ L)
    {x : Ω} (hxL : x ∈ L) (hLsep : ∀ a ∈ L, IsSeparable (M ⊔ k⟮x⟯ : IntermediateField k Ω) a)
    (hC : ∀ a, a ∈ C ↔ IsIntegral M a) (hx : ¬ IsIntegral M x) (hρ : LocalUniformization.dist w x C = 0) :
    ∃ l : IntermediateField k Ω, M ≤ l ∧ (∀ a ∈ l, IsIntegral M a) ∧ Algebra.EssFiniteType k l ∧
      henselization w (l ⊔ k⟮x⟯) = henselization w L ∧ HasSameRationalRankAndResidueTranscendenceDegree w l L := by
  have hCac : IsAlgClosed C := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.isAlgClosed_of_isIntegral hC
  have hMC : M ≤ C := fun a ha => (hC a).2 (isIntegral_algebraMap (x := (⟨a, ha⟩ : M)))
  have happ : ∀ s : ℝ≥0, 0 < s → ∃ c ∈ C, w (x - c) < s := fun s hs =>
    exists_lt_of_dist_lt w x C (by rw [hρ]; exact hs)
  obtain ⟨c1, hc1, h1⟩ := happ 1 one_pos
  have hr1 : 0 < w (x - c1) := by
    refine (Valuation.pos_iff w).2 (sub_ne_zero.2 ?_)
    rintro rfl
    exact hx ((hC _).1 hc1)
  obtain ⟨c2, hc2, h2⟩ := happ _ hr1
  have hwe : w (c1 - c2) = w (x - c1) := by
    have : c1 - c2 = -(x - c1) + (x - c2) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left, Valuation.map_neg]
    rwa [Valuation.map_neg]
  obtain ⟨n, hn⟩ := isSeparable_pow p ((hC _).1 (C.sub_mem hc1 hc2))
  have hε0 : (c1 - c2) ^ p ^ n ∈ semistableReductionInvariant M := mem_iff.2 hn
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hw0 : 0 < w ((c1 - c2) ^ p ^ n) := by
    rw [map_pow, hwe]
    exact pow_pos hr1 _
  have hw1 : w ((c1 - c2) ^ p ^ n) < 1 := by
    rw [map_pow, hwe]
    exact pow_lt_one₀ zero_le h1 hpn
  have hdense : ∀ c ∈ C, MemAlgebraicClosure w (semistableReductionInvariant M) c := fun c hc =>
    dense_separableClosure p hε0 hw0 hw1 ((hC c).1 hc)
  have hK1 : ∀ b ∈ M ⊔ k⟮x⟯, MemAlgebraicClosure w C b := by
    have hle : M ⊔ k⟮x⟯ ≤ integralClosureField (w := w) C := sup_le (fun a ha => mem_closure_of_mem (hMC ha))
      (adjoin_le_iff.2 (by
        intro a ha
        rw [Set.mem_singleton_iff] at ha
        subst ha
        exact fun ε hε => happ ε hε))
    exact fun b hb => hle hb
  have hLC : ∀ a ∈ L, MemAlgebraicClosure w C a := fun a ha =>
    hClosAlg C (M ⊔ k⟮x⟯) a hCac hK1 (hLsep a ha).isIntegral
  have hLMs : ∀ a ∈ L, MemAlgebraicClosure w (semistableReductionInvariant M) a := fun a ha => mem_closure_trans hdense (hLC a ha)
  have hLh : (L : Set Ω) ⊆ henselization w (semistableReductionInvariant M ⊔ k⟮x⟯) := fun a ha =>
    (mem_henselization w _).2 ⟨Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.isSeparable_mono (sup_le_sup_right (le_iff M) _) (hLsep a ha),
      mem_closure_mono le_sup_left (hLMs a ha)⟩
  obtain ⟨l, hMl, hlMs, hlfin, hlh⟩ := hLocUnifImmediate L M (semistableReductionInvariant M) x hLfin hMfin (fun a => mem_iff)
    (fun a ha => self_subset_henselization w L (hML ha)) (self_subset_henselization w L hxL) hLh
  have hlint : ∀ a ∈ l, IsIntegral M a := fun a ha => (mem_iff.1 (hlMs ha)).isIntegral
  refine ⟨l, hMl, hlint, hlfin, hlh, ?_⟩
  obtain ⟨E, hE⟩ := (hHBasic L).1
  have hlLE : l ⊔ L ≤ E := by
    refine sup_le (fun a ha => ?_) (fun a ha => ?_)
    · rw [← SetLike.mem_coe, hE, ← hlh]
      exact self_subset_henselization w _ ((le_sup_left : l ≤ l ⊔ k⟮x⟯) ha)
    · rw [← SetLike.mem_coe, hE]
      exact self_subset_henselization w L ha
  have happL : ∀ a ∈ l ⊔ L, a ≠ 0 → ∃ b ∈ L, w (a - b) < w a := by
    intro a ha ha0
    have haE : a ∈ henselization w L := by
      rw [← hE]
      exact hlLE ha
    exact ((mem_henselization w L).1 haE).2 _ ((Valuation.pos_iff w).2 ha0)
  have RS1 := (hRankTranscendenceBounds l (l ⊔ L) le_sup_left).1 (by
    intro a ha ha0
    obtain ⟨b, hb, hab⟩ := happL a ha ha0
    obtain ⟨s, hs, hbs⟩ := hLMs b hb _ ((Valuation.pos_iff w).2 ha0)
    refine ⟨s, Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.isIntegral_mono hMl (mem_iff.1 hs).isIntegral, ?_⟩
    have : a - s = (a - b) + (b - s) := by ring
    rw [this]
    exact w.map_add_lt hab hbs)
  have RS2 := (hRankTranscendenceBounds L (l ⊔ L) le_sup_right).1 (by
    intro a ha ha0
    obtain ⟨b, hb, hab⟩ := happL a ha ha0
    exact ⟨b, isIntegral_algebraMap (x := (⟨b, hb⟩ : L)), hab⟩)
  exact ⟨RS1.1.trans RS2.1.symm, RS1.2.trans RS2.2.symm⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds

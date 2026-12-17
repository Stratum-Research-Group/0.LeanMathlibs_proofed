import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PrincipalBoundaryIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationLocalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem CubeSquareResolves.localBallCubeProperty_of_monomialCube (L : CubeTowers.AlgebraicLemmas vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hMC : CubeSquareResolves.MonomialsMapUnderCube vk) : CubeSquareResolves.LogBlowupPullbackCube vk := by
  intro A B i ι _ v N hcube s s' w ζ R S R' S' hs hs' _hw hζ hres hR hS _hgood hLogBlowupPoint hR' hS'
  have hB := L.base
  have lR := isLocalRing_of_hasCenter hR.2
  have lS := isLocalRing_of_hasCenter hS.2
  have lR' := isLocalRing_of_hasCenter hR'.2
  have lS' := isLocalRing_of_hasCenter hS'.2
  obtain ⟨hdSR, E, hEf, hEr, hSpecE⟩ := hLogBlowupPoint
  obtain ⟨p, hp⟩ := exists_boundaryIdeal_eq_span_singleton L A hR.1
  have hpR := hp R lR ⟨le_rfl, le_rfl⟩
  have hpS := hp S lS hdSR
  obtain ⟨-, hR'sp⟩ := hCC.1 A B i ι v N hcube s hs.1 ζ hζ w R R' p hres hR hR' hpR
  obtain ⟨-, hS'sp⟩ := hCC.1 A B i ι v N hcube s' hs'.1 ζ hζ w S S' p hres hS hS' hpS
  have hW1R' := le_of_mem_spec hR'sp
  have hW2S' := le_of_mem_spec hS'sp
  have hW12 : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set A.K) ∪
      (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) ≤ GlobalPrincipalization.normalization (Algebra.adjoin vk.integer
      (i '' (S : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) :=
    normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _
      (Set.image_mono (f := i) (fun x hx => hdSR.1 hx))))
  have hdom' : Dominates S' R' := dominates_of_hasCenter hR'sp (hW12.trans hW2S') hR'.2 hS'.2
  have hiR : ∀ x ∈ R, i x ∈ R' := fun x hx =>
    hW1R' (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hiS : ∀ x ∈ S, i x ∈ S' := fun x hx =>
    hW2S' (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hV : ∀ x ∈ Set.range v ∪ Set.range (fun a => i p ^ N a / v a), x ∈ R' := fun x hx =>
    hW1R' (le_normalization _ (Algebra.subset_adjoin (Or.inr hx)))
  have hdomRi : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR y hy
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx.1
      have hyn : ¬ IsUnitIn R y := fun hu => hx.2 ⟨hx.1, (map_ne_zero i).2 hu.2.1,
        by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨y⁻¹, hu.2.2, rfl⟩⟩
      have hlt : ζ.v (i y) < 1 := by
        rw [← hres.2]
        exact (hR.2.2 y hy).2.2 hyn
      exact ⟨hiR y hy, (hR'.2.2 _ (hiR y hy)).2.1 hlt⟩
  obtain ⟨R'₀, hR'₀, -, -, -, -, -, -, hd'₀⟩ := hR'.1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hR.1
  have hm := ((hMC A B i ι v N hcube R' lR' ⟨R'₀, hR'₀, hd'₀⟩).2 R lR ⟨R₀, hR₀, hd₀⟩ hdomRi).1
  refine ⟨hdom', i '' E, hEf.image _, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hEr e he
    exact ⟨i a, hm a ha, i b, hm b hb, map_div₀ i a b⟩
  · have hES : ∀ e ∈ E, e ∈ S := fun e he =>
      le_of_mem_spec hSpecE (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
    have hTS' : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R' : Set B.K) ∪ i '' E)) ≤ S' :=
      normalization_le_of_le_of_isNormal hB (Algebra.adjoin_le (Set.union_subset (fun x hx => hdom'.1 hx)
        (by rintro _ ⟨e, he, rfl⟩; exact hiS e (hES e he)))) (isNormal_of_mem_spec_normalization hB hS'sp)
    obtain ⟨Q, ⟨hQ, hdQ⟩, -⟩ := hB.centre lS' hTS'
    have hQn : IsNormal Q := isNormal_of_mem_spec_normalization hB hQ
    have hTQ := le_of_mem_spec hQ
    have hR'Q : ∀ x ∈ R', x ∈ Q := fun x hx =>
      hTQ (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
    have hN : ∀ x ∈ GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set A.K) ∪ E)),
        i x ∈ GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R' : Set B.K) ∪ i '' E)) := by
      intro x hx
      refine map_mem_normalization hB i (fun y hy => ?_) hx
      have : i y ∈ (Algebra.adjoin vk.integer ((R : Set A.K) ∪ E)).map
          (i.restrictScalars vk.integer) := Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
      rw [AlgHom.map_adjoin, Set.image_union] at this
      refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_) this
      rintro _ ⟨z, hz, rfl⟩
      exact hiR z hz
    have hiSQ : ∀ x ∈ S, i x ∈ Q := by
      intro x hx
      obtain ⟨-, hlo⟩ := hB.spec_iff.1 hSpecE
      obtain ⟨a, ha, b, hb2, hu, rfl⟩ := hlo.2 x hx
      have hv : w.v b = 1 := (isUnitIn_iff_valuation_eq_one hS.2 hu.1).1 hu
      have hibQ : i b ∈ Q := hTQ (hN b hb2)
      have hibU : IsUnitIn Q (i b) := by
        by_contra hn
        have h1 : i b ∈ nonunitsIn S' := hdQ.2 ⟨hibQ, hn⟩
        exact h1.2 ((isUnitIn_iff_valuation_eq_one hS'.2 h1.1).2 (by rw [← hres.2]; exact hv))
      rw [map_div₀, div_eq_mul_inv]
      exact mul_mem (hTQ (hN a ha)) hibU.2.2
    have hW2Q : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (S : Set A.K) ∪
        (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) ≤ Q :=
      normalization_le_of_le_of_isNormal hB (Algebra.adjoin_le (Set.union_subset
        (by rintro _ ⟨x, hx, rfl⟩; exact hiSQ x hx) (fun x hx => hR'Q x (hV x hx)))) hQn
    have hS'Q : S' ≤ Q := by
      intro x hx
      obtain ⟨-, hlo⟩ := hB.spec_iff.1 hS'sp
      obtain ⟨a, ha, b, hb2, hu, rfl⟩ := hlo.2 x hx
      have : IsUnitIn Q b := isUnitIn_of_dominates hdQ (hW2Q hb2) hu
      rw [div_eq_mul_inv]
      exact mul_mem (hW2Q ha) this.2.2
    rw [le_antisymm hS'Q hdQ.1]
    exact hQ
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

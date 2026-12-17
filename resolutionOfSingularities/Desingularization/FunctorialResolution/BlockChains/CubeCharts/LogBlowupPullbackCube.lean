import Desingularization.SemistableReduction.CubeCharts.LogBlowupPullbackCube
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.UniformizerIdealOfNormalization
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.NormalizationOfCharts
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace ExistsGoodModelOnProductCube
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.logBlowupPullbackCube_of_monomialsMapUnderCube (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hCC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hMC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.MonomialsMapUnderCube k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.LogBlowupPullbackCube k := by
  intro A B i ι _ v N hcube s s' w ζ R S R' S' hs hs' _hw hζ hres hR hS _hgood hLogBlowupPoint hR' hS'
  have hB := L.base
  have lR := isLocalSubalgebra_of_hasCenter hR.2
  have lS := isLocalSubalgebra_of_hasCenter hS.2
  have lR' := isLocalSubalgebra_of_hasCenter hR'.2
  have lS' := isLocalSubalgebra_of_hasCenter hS'.2
  obtain ⟨hdSR, E, hEf, hEr, hSE⟩ := hLogBlowupPoint
  obtain ⟨p, hp⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.NormalizationOfCharts.exists_uniformizerIdeal_eq_spanIn L A hR.1
  have hpR := hp R lR ⟨le_rfl, le_rfl⟩
  have hpS := hp S lS hdSR
  obtain ⟨-, hR'sp⟩ := hCC.1 A B i ι v N hcube s hs.1 ζ hζ w R R' p hres hR hR' hpR
  obtain ⟨-, hS'sp⟩ := hCC.1 A B i ι v N hcube s' hs'.1 ζ hζ w S S' p hres hS hS' hpS
  have hW1R' := le_of_mem_spec hR'sp
  have hW2S' := le_of_mem_spec hS'sp
  have hW12 : Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set A.K) ∪
      (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) ≤ Desingularization.LogRegularModels.normalization (Algebra.adjoin k
      (i '' (S : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) :=
    normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _
      (Set.image_mono (f := i) (fun x hx => hdSR.1 hx))))
  have hdom' : Desingularization.LogRegularModels.Dominates S' R' := dominates_of_hasCenter hR'sp (hW12.trans hW2S') hR'.2 hS'.2
  have hiR : ∀ x ∈ R, i x ∈ R' := fun x hx =>
    hW1R' (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hiS : ∀ x ∈ S, i x ∈ S' := fun x hx =>
    hW2S' (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hV : ∀ x ∈ Set.range v ∪ Set.range (fun a => i p ^ N a / v a), x ∈ R' := fun x hx =>
    hW1R' (le_normalization _ (Algebra.subset_adjoin (Or.inr hx)))
  have hdomRi : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx; exact hiR y hy
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx.1
      have hyn : ¬ Desingularization.LogRegularModels.IsUnitIn R y := fun hu => hx.2 ⟨hx.1, (map_ne_zero i).2 hu.2.1,
        by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨y⁻¹, hu.2.2, rfl⟩⟩
      have hlt : ζ.v (i y) < 1 := by rw [← hres.2]; exact (hR.2.2 y hy).2.2 hyn
      exact ⟨hiR y hy, (hR'.2.2 _ (hiR y hy)).2.1 hlt⟩
  obtain ⟨R'₀, hR'₀, -, -, -, -, -, -, hd'₀⟩ := hR'.1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hR.1
  have hm := ((hMC A B i ι v N hcube R' lR' ⟨R'₀, hR'₀, hd'₀⟩).2 R lR ⟨R₀, hR₀, hd₀⟩ hdomRi).1
  refine ⟨hdom', i '' E, hEf.image _, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hEr e he
    exact ⟨i a, hm a ha, i b, hm b hb, map_div₀ i a b⟩
  · have hES : ∀ e ∈ E, e ∈ S := fun e he =>
      le_of_mem_spec hSE (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
    have hTS' : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R' : Set B.K) ∪ i '' E)) ≤ S' :=
      normalization_le hB (Algebra.adjoin_le (Set.union_subset (fun x hx => hdom'.1 hx)
        (by rintro _ ⟨e, he, rfl⟩; exact hiS e (hES e he)))) (isNormal_of_mem_spec_normalization hB hS'sp)
    obtain ⟨Q, ⟨hQ, hdQ⟩, -⟩ := hB.centre lS' hTS'
    have hQn : IsNormal Q := isNormal_of_mem_spec_normalization hB hQ
    have hTQ := le_of_mem_spec hQ
    have hR'Q : ∀ x ∈ R', x ∈ Q := fun x hx =>
      hTQ (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
    have hN : ∀ x ∈ Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set A.K) ∪ E)),
        i x ∈ Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R' : Set B.K) ∪ i '' E)) := by
      intro x hx
      refine map_mem_normalization hB i (fun y hy => ?_) hx
      have : i y ∈ (Algebra.adjoin k ((R : Set A.K) ∪ E)).map i :=
        Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
      rw [AlgHom.map_adjoin, Set.image_union] at this
      refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_) this
      rintro _ ⟨z, hz, rfl⟩; exact hiR z hz
    have hiSQ : ∀ x ∈ S, i x ∈ Q := by
      intro x hx
      obtain ⟨-, hlo⟩ := hB.spec_iff.1 hSE
      obtain ⟨a, ha, b, hb2, hu, rfl⟩ := hlo.2 x hx
      have hv : w.v b = 1 := (isUnitIn_iff_of_hasCenter hS.2 hu.1).1 hu
      have hibQ : i b ∈ Q := hTQ (hN b hb2)
      have hibU : Desingularization.LogRegularModels.IsUnitIn Q (i b) := by
        by_contra hn
        have h1 : i b ∈ Desingularization.LogRegularModels.nonUnits S' := hdQ.2 ⟨hibQ, hn⟩
        exact h1.2 ((isUnitIn_iff_of_hasCenter hS'.2 h1.1).2 (by rw [← hres.2]; exact hv))
      rw [map_div₀, div_eq_mul_inv]; exact mul_mem (hTQ (hN a ha)) hibU.2.2
    have hW2Q : Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (S : Set A.K) ∪
        (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) ≤ Q :=
      normalization_le hB (Algebra.adjoin_le (Set.union_subset
        (by rintro _ ⟨x, hx, rfl⟩; exact hiSQ x hx) (fun x hx => hR'Q x (hV x hx)))) hQn
    have hS'Q : S' ≤ Q := by
      intro x hx
      obtain ⟨-, hlo⟩ := hB.spec_iff.1 hS'sp
      obtain ⟨a, ha, b, hb2, hu, rfl⟩ := hlo.2 x hx
      have : Desingularization.LogRegularModels.IsUnitIn Q b := isUnitIn_of_dominates hdQ (hW2Q hb2) hu
      rw [div_eq_mul_inv]; exact mul_mem (hW2Q ha) this.2.2
    rw [le_antisymm hS'Q hdQ.1]; exact hQ
end ExistsGoodModelOnProductCube
end Desingularization.SemistableReduction.CubeTranslations

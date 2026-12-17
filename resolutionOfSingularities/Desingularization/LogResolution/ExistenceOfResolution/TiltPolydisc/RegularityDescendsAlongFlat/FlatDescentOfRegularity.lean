import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.FlatDescentOfRegularity
section
open IsLocalRing

section

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
  [IsLocalHom (algebraMap O O')]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.exists_sub_mem_maximalIdeal_sq (hm : Ideal.map (algebraMap O O') (maximalIdeal O) = maximalIdeal O')
    (hk : Function.Surjective (ResidueField.map (algebraMap O O'))) (z : O')
    (hz : z ∈ maximalIdeal O') :
    ∃ x ∈ maximalIdeal O, z - algebraMap O O' x ∈ maximalIdeal O' ^ 2 := by
  let J : Ideal O' :=
    { carrier := {z | ∃ x ∈ maximalIdeal O, z - algebraMap O O' x ∈ maximalIdeal O' ^ 2}
      add_mem' := by
        rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
        refine ⟨x + y, Ideal.add_mem _ hx hy, ?_⟩
        have hs := Ideal.add_mem _ ha hb
        convert hs using 1
        simp only [map_add]
        ring
      zero_mem' := ⟨0, Ideal.zero_mem _, by simp⟩
      smul_mem' := by
        rintro c w ⟨x, hx, hw⟩
        obtain ⟨y, hy⟩ := hk (residue O' c)
        obtain ⟨a, rfl⟩ := residue_surjective y
        rw [ResidueField.map_residue] at hy
        have hca : c - algebraMap O O' a ∈ maximalIdeal O' := by
          rw [← Ideal.Quotient.eq]
          exact hy.symm
        have hfx : algebraMap O O' x ∈ maximalIdeal O' :=
          map_nonunit (algebraMap O O') x hx
        refine ⟨a * x, Ideal.mul_mem_left _ _ hx, ?_⟩
        have e : c • w - algebraMap O O' (a * x) =
            c * (w - algebraMap O O' x) + (c - algebraMap O O' a) * algebraMap O O' x := by
          simp only [smul_eq_mul, map_mul]
          ring
        rw [e]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) ?_
        rw [pow_two]
        exact Ideal.mul_mem_mul hca hfx }
  have hle : maximalIdeal O' ≤ J := by
    rw [← hm, Ideal.map_le_iff_le_comap]
    intro x hx
    exact ⟨x, hx, by simp⟩
  exact hle hz

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.spanFinrank_maximalIdeal_le [IsNoetherianRing O'] [Module.Flat O O']
    (hm : Ideal.map (algebraMap O O') (maximalIdeal O) = maximalIdeal O')
    (hk : Function.Surjective (ResidueField.map (algebraMap O O'))) :
    (maximalIdeal O).spanFinrank ≤ (maximalIdeal O').spanFinrank := by
  classical
  have : Module.FaithfullyFlat O O' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hfg : (maximalIdeal O').FG := (maximalIdeal O').fg_of_isNoetherianRing
  set G := (maximalIdeal O').generators with hGdef
  have hGfin : G.Finite := Submodule.FG.finite_generators hfg
  have hGspan : Ideal.span G = maximalIdeal O' := Submodule.span_generators _
  have hGsub : G ⊆ maximalIdeal O' := by
    intro z hz
    rw [← hGspan]
    exact Ideal.subset_span hz
  have hl : ∀ z : O', ∃ x : O, x ∈ maximalIdeal O ∧
      (z ∈ maximalIdeal O' → z - algebraMap O O' x ∈ maximalIdeal O' ^ 2) := by
    intro z
    by_cases hz : z ∈ maximalIdeal O'
    · obtain ⟨x, hx, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.exists_sub_mem_maximalIdeal_sq hm hk z hz
      exact ⟨x, hx, fun _ => h⟩
    · exact ⟨0, Ideal.zero_mem _, fun h => absurd h hz⟩
  choose g hgm hg using hl
  set T : Set O := g '' G
  set I : Ideal O := Ideal.span T
  have hIm : I ≤ maximalIdeal O := by
    rw [Ideal.span_le]
    rintro _ ⟨z, -, rfl⟩
    exact hgm z
  have hmapI : Ideal.map (algebraMap O O') I = maximalIdeal O' := by
    apply le_antisymm
    · rw [← hm]
      exact Ideal.map_mono hIm
    · have hjac : maximalIdeal O' ≤ Ideal.jacobson (⊥ : Ideal O') := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
      rw [← hGspan]
      nth_rewrite 1 [Ideal.span]
      rw [Submodule.span_le]
      intro z hz
      have h1 : algebraMap O O' (g z) ∈ Ideal.map (algebraMap O O') I :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨z, hz, rfl⟩)
      have h2 : z - algebraMap O O' (g z) ∈ Ideal.span G • Ideal.span G := by
        rw [hGspan, Ideal.smul_eq_mul, ← pow_two]
        exact hg z (hGsub hz)
      have hsplit : z = algebraMap O O' (g z) + (z - algebraMap O O' (g z)) := by ring
      rw [hsplit]
      exact Submodule.add_mem_sup h1 h2
  have hI : I = maximalIdeal O := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') I,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (maximalIdeal O), hmapI, hm]
  calc (maximalIdeal O).spanFinrank = I.spanFinrank := by rw [hI]
    _ ≤ T.ncard := Submodule.spanFinrank_span_le_ncard_of_finite (hGfin.image g)
    _ ≤ G.ncard := Set.ncard_image_le hGfin
    _ = (maximalIdeal O').spanFinrank := Submodule.FG.generators_ncard hfg

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.ringKrullDim_le_of_map_maximalIdeal [IsNoetherianRing O] [IsNoetherianRing O']
    (hm : Ideal.map (algebraMap O O') (maximalIdeal O) = maximalIdeal O') :
    ringKrullDim O' ≤ ringKrullDim O := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal O) (maximalIdeal O')
  rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  exact_mod_cast h

end

universe u in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.regularityDescendsAlongFlat : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.{u} := by
  intro O O' _ _ _ _ _ _ _ _ _ hm hk hreg
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc (((maximalIdeal O).spanFinrank : ℕ∞) : WithBot ℕ∞)
      ≤ (((maximalIdeal O').spanFinrank : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.spanFinrank_maximalIdeal_le hm hk.2
    _ = ringKrullDim O' := hreg.spanFinrank_maximalIdeal
    _ ≤ ringKrullDim O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.ringKrullDim_le_of_map_maximalIdeal hm

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.FlatDescentOfRegularity

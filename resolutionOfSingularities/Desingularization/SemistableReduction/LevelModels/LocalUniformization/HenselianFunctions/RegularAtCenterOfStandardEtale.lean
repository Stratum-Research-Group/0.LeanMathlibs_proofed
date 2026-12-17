import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ResidueAlgebraicIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ResidueTrdegAttained
noncomputable section
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
namespace BallDynamics
namespace Specialization
namespace PushedChart

theorem regularAtCenterOfStandardEtale {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : RegularAtCenterOfStandardEtale k Ω w := by
  classical
  intro K r c s π x0 x y W θ G hAff hind _ _ _ hGm hGc hroot hder hx0 hx hy
  haveI : IsAlgClosed k := hw.1
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_residue_algHom (k := k) (w := w)
  have hD1 := hAff.2.1
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l =>
    hD1 _ (Algebra.subset_adjoin (Or.inr (Or.inr ⟨Sum.inr (Sum.inr l), rfl⟩)))
  have hθ1 : w θ ≤ 1 := hD1 _ (Algebra.subset_adjoin (Or.inl rfl))
  have hWinj : Function.Injective W :=
    (hind.comp (fun l => Sum.inr (Sum.inr l)) fun a b h => Sum.inr_injective (Sum.inr_injective h)).injective
  have hu₀ : ∀ i, w ((Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) i) < 1 := by
    rintro (i | i | i)
    exacts [hx0, hx i, hy i]
  have hcard : (Finset.univ.image W).card = s := by
    rw [Finset.card_image_of_injective _ hWinj]; simp
  obtain ⟨n, m, v, hnm, hv, hgen, htd⟩ := exists_memIdealSpanSupMaximalIdealOfBase_adjoin_finset ρ hρ (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) hu₀
    (Finset.univ.image W) (by
      intro t ht
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
      exact hW1 l)
  have hset : ((Finset.univ.image W : Finset Ω) : Set Ω) ∪ Set.range (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) =
      insert x0 (Set.range (Sum.elim x (Sum.elim y W))) := by
    ext a
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.Sum.elim_range, Set.range_const, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset] at hv hgen htd
  have hS : ∀ a ∈ insert x0 (Set.range (Sum.elim x (Sum.elim y W))), w a ≤ 1 := fun a ha =>
    hD1 _ (Algebra.subset_adjoin (Or.inr ha))
  have hu : ∀ i, Sum.elim (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) v i ∈
      localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) ∧
      w (Sum.elim (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) v i) < 1 := by
    rintro (i | j)
    · exact ⟨le_centerSubalgebra _ (Algebra.subset_adjoin (hset ▸ Or.inr ⟨i, rfl⟩)), hu₀ i⟩
    · exact hv j
  obtain ⟨hgenD, htdD⟩ := memIdealSpanSupMaximalIdealOfBase_and_trdeg_eq_of_root ρ hρ (centerSubalgebra_adjoin_le_valuationSubalgebra hS) (centerSubalgebra_centerSubalgebra _) hu hgen hθ1 hGm
    (fun i => le_centerSubalgebra _ (hGc i)) hroot hder
  rw [← centerSubalgebra_adjoin_insert] at hgenD htdD
  obtain ⟨s', W', hW'm, hW'i, hW's, hs'⟩ := exists_residuesAlgebraicIndependent_card_eq_trdeg ρ hρ
    (S := insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) (Set.toFinite _)
    (fun a ha => hD1 _ (Algebra.subset_adjoin ha))
  have hsm : s' = m := by
    rw [htdD, htd] at hs'; exact_mod_cast hs'
  have hLocalizationLe : localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) ≤
      localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))) :=
    centerSubalgebra_mono (Algebra.adjoin_mono (Set.subset_insert _ _))
  refine ⟨c + n, s', Fin.append y v, W', by omega, fun j => ?_, hW'm, hW'i, hW's, fun f hf h1 => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact ⟨le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inr (Or.inr ⟨Sum.inr (Sum.inl i), rfl⟩))), hy i⟩
    · rw [Fin.append_right]; exact ⟨hLocalizationLe (hv i).1, (hv i).2⟩
  · refine MemIdealSpanSupMaximalIdealOfBase.trans le_rfl ?_ (hgenD f hf h1)
    rintro ((i | i | i) | i)
    · exact MemIdealSpanSupMaximalIdealOfBase.generator (z := Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x (Fin.append y v))) (Sum.inl i)
    · exact MemIdealSpanSupMaximalIdealOfBase.generator (z := Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x (Fin.append y v))) (Sum.inr (Sum.inl i))
    · have := MemIdealSpanSupMaximalIdealOfBase.generator (R := localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))))
        (z := Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x (Fin.append y v))) (Sum.inr (Sum.inr (Fin.castAdd n i)))
      simpa only [Sum.elim_inr, Sum.elim_inl, Fin.append_left] using this
    · have := MemIdealSpanSupMaximalIdealOfBase.generator (R := localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))))
        (z := Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x (Fin.append y v))) (Sum.inr (Sum.inr (Fin.natAdd c i)))
      simpa only [Sum.elim_inr, Sum.elim_inl, Fin.append_right] using this

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

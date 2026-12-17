import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.JoinedCoordinates
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

theorem levelFormOfEtaleLogChartIsLogChart_of_chartSpecDescends {kk : Type u} [Field kk] (hSpec : ChartSpecDescends.{u}) (g : RankOneBase kk) : LevelFormOfEtaleLogChartIsLogChart g := by
  classical
  intro K _ _ π A r c d e Q y W a₀ h
  obtain ⟨m, t, hm, rfl⟩ := h.2.1
  obtain ⟨G, hG1, hG2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.exists_finset_monomialTerm_generating Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated e h.2.1
  choose! fq hfq using hG1
  obtain ⟨sA, hsA⟩ := h.1.1
  refine ⟨(G.image fq).image Prod.fst,
    Finset.univ.image (fun i => (e i : K)) ∪ Finset.univ.image y ∪ Finset.univ.image W ∪ sA, fun L hL => ?_⟩
  have he : ∀ i, ∃ w : L.FormField, L.incl w = e i := fun i => hL.2 _ (by simp)
  have hy : ∀ i, ∃ w : L.FormField, L.incl w = y i := fun i => hL.2 _ (by simp)
  have hW : ∀ i, ∃ w : L.FormField, L.incl w = W i := fun i => hL.2 _ (by simp)
  have hsA' : ∀ x ∈ sA, ∃ w : L.FormField, L.incl w = x := fun x hx => hL.2 _ (by simp [hx])
  choose ew hew using he
  choose yw hyw using hy
  choose Ww hWw using hW
  have hew0 : ∀ i, ew i ≠ 0 := fun i h0 => (e i).ne_zero (by rw [← hew i, h0, map_zero])
  set e' : Fin r → L.FormFieldˣ := fun i => Units.mk0 (ew i) (hew0 i) with he'
  have hE : inclUnits L e' = e := funext fun i => Units.ext (by simp [inclUnits, he', hew])
  have hY : L.incl ∘ yw = y := funext fun i => hyw i
  have hWe : L.incl ∘ Ww = W := funext fun i => hWw i
  have h' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A (inclUnits L e') (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (L.incl ∘ yw) (L.incl ∘ Ww) a₀ := by
    rw [hE, hY, hWe]; exact h
  have hA : IsChartDefinedOverForm L A := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · have h1 : Algebra.adjoin g.vE.integer (sA : Set K) ≤ L.baseChangeSubalgebra (L.restrictSubalgebra A) := by
        refine Algebra.adjoin_le fun x hx => ?_
        obtain ⟨w, rfl⟩ := hsA' x hx
        refine Algebra.subset_adjoin ⟨w, ?_, rfl⟩
        show L.incl w ∈ A
        rw [← hsA]; exact Algebra.subset_adjoin hx
      rwa [hsA] at h1
    · rintro x ⟨w, hw, rfl⟩; exact hw
  let φ : L.E × (Fin r → ℤ) → g.Eb × (Fin r → ℤ) := fun q => (((q.1 : L.E) : g.Eb), q.2)
  have hφ : Function.Injective φ := fun a b hab => by
    simp only [φ, Prod.mk.injEq] at hab
    exact Prod.ext (Subtype.ext hab.1) hab.2
  let GLv := (G.image fq).preimage φ hφ.injOn
  have hGLv : ∀ q, q ∈ GLv ↔ φ q ∈ G.image fq := fun q => Finset.mem_preimage
  have hc1 : ∀ q ∈ GLv, (((q.1 : L.E) : g.Eb), q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.1 ((hGLv q).1 hq)
    rw [show (((q.1 : L.E) : g.Eb), q.2) = φ q from rfl, ← hxq]
    exact (hfq x hx).1
  have hc2 : ∀ T : Subalgebra g.vE.integer K, (∀ q ∈ GLv, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e') (((q.1 : L.E) : g.Eb), q.2) ∈ T) →
      ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e') q ∈ T := by
    intro T hT
    rw [hE] at hT ⊢
    refine hG2 T fun x hx => ?_
    have hmem : (fq x).1 ∈ L.E := hL.1 _ (Finset.mem_image.2 ⟨fq x, Finset.mem_image_of_mem _ hx, rfl⟩)
    have hq : ((⟨(fq x).1, hmem⟩ : L.E), (fq x).2) ∈ GLv := (hGLv _).2 (Finset.mem_image_of_mem _ hx)
    have := hT _ hq
    rw [(hfq x hx).2]
    exact this
  obtain ⟨hlg, hsp⟩ := isLogChartWith_restrictSubalgebra_and_image_spec hSpec L π A t hm e' yw Ww a₀ h' hA GLv hc1 hc2
  exact ⟨⟨r, c + d, m, t, e', joinCoordinates yw Ww, hlg⟩, hsp⟩

end Desingularization.SemistableReduction.LevelIdeals

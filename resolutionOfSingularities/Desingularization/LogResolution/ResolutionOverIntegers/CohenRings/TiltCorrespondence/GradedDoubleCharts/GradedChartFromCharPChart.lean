import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedChartOnBasicOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartAwayOfDvdLogCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight HasHomogeneousPrincipalNeighbourhoods)

universe u

variable {p : ℕ} [Fact p.Prime]

theorem existsGradedChartOnBasicOpen (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ExistsGradedChartOnBasicOpen Λ hB := by
  intro K₃ _ _ _ Kb _ _ _ jj r F₃ Fb AA AAb α X Xb eκ hIn zh hZH hco g l hgl hg0 hzh
  obtain ⟨h1, h2, -⟩ := id hIn
  obtain ⟨e', hxs', hco'⟩ := hco
  obtain ⟨-, 𝒢, hwt0, hσ⟩ := hZH
  have hzsub : spec zh.A ⊆ spec AA := by rw [← h2]; exact zh.sub
  have hAAzh : AA ≤ zh.A := fun x hx =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricRegularStrata.mem_of_forall_mem_spec fun R hR => NormalAffineChart.le_of_mem_spec (hzsub hR) hx
  let f : zh.A := ⟨g, hAAzh g.2⟩
  obtain ⟨S', instS', C', E', θ, 𝒢', -, hxs, hα, ht, -, -, -, hθι, hwt', -, hσ', -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.exists_gradedChartAway_of_dvd_logCoords F₃.G zh 𝒢 hσ f hg0 hgl ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
      (by rw [Finset.sdiff_empty]; exact zh.C.xs_ne)
  have heq : adjoinInverse AA (g : K₃) = Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv zh.A (f : K₃) := by
    apply le_antisymm
    · show Algebra.adjoin Λ ((AA : Set K₃) ∪ {(g : K₃)⁻¹}) ≤ _
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl (hAAzh hx))
      · exact Algebra.subset_adjoin (Or.inr hx)
    · show Algebra.adjoin Λ ((zh.A : Set K₃) ∪ {(g : K₃)⁻¹}) ≤ _
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact hzh hx
      · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact inv_mem_adjoinInverse _ _
  let eqv := Subalgebra.equivOfEq _ _ heq
  let ι : adjoinInverse AA (g : K₃) →+* S' ⧸ Ideal.span {C'.definingEquation p} := E'.ι.comp eqv.toRingEquiv.toRingHom
  have hια : ∀ x, ι x = E'.ι (eqv x) := fun _ => rfl
  have hα' : C'.α = zh.C.α := funext fun i => by rw [hα i]; simp
  refine ⟨S', instS', C', ι, 𝒢', by rw [hxs, Finset.sdiff_empty], hα', fun j hj => ?_, fun j hj => by
    rw [hwt']; exact hwt0 j hj, ⟨fun l a ha => ?_, fun l s hs M => ?_⟩, ⟨θ, fun j => (ht j).symm, fun a x s₀ hxa hs₀ => ?_⟩,
    fun πR hπR m => ⟨fun s => ?_, fun x hx => ?_⟩⟩
  · rw [hια, show eqv ⟨_, hj⟩ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv zh.A (f : K₃) (zh.xA j) from Subtype.ext rfl,
      ← hθι (zh.xA j) (zh.C.coord j) (zh.hx j).symm, ht j]
  · obtain ⟨s, hs, hs'⟩ := hσ'.1 l (eqv a) ha
    exact ⟨s, hs, by rw [hια]; exact hs'⟩
  · obtain ⟨a, ha, y, hy⟩ := hσ'.2 l s hs M
    refine ⟨eqv.symm a, ha, y, ?_⟩
    rw [hια, AlgEquiv.apply_symm_apply]; exact hy
  · rw [hια, show eqv x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv zh.A (f : K₃) a from Subtype.ext hxa, hθι a s₀ hs₀.symm]
  · obtain ⟨r', y, hy⟩ := (E'.modπ m).1 s
    refine ⟨eqv.symm r', y, ?_⟩
    rw [hια, AlgEquiv.apply_symm_apply]; exact hy
  · obtain ⟨y, hy⟩ := hx
    have hmem := (E'.modπ m).2 (eqv x) ⟨y, by rw [← hια]; exact hy⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hP : (∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv zh.A (f : K₃) (zh.xA i) ^ C'.α i) = eqv πR := by
      apply Subtype.ext
      show ((∏ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv zh.A (f : K₃) (zh.xA i) ^ C'.α i : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv zh.A (f : K₃)) : K₃)
        = (πR : K₃)
      rw [hπR, hα']
      push_cast
      rw [prod_pow_eq_prod_pow_of_embedding e' zh.C.xs hxs' zh.C.α α (fun i => (hco' i).2) (fun j hj => zh.C.α_zero j hj)]
      exact Finset.prod_congr rfl fun i _ => by show ((zh.xA (e' i) : zh.A) : K₃) ^ α i = _; rw [(hco' i).1]
    refine ⟨eqv.symm z, eqv.injective ?_⟩
    rw [map_mul, map_pow, AlgEquiv.apply_symm_apply, ← hP, ← hz, mul_comm]

theorem existsBaseDoubleChartFromZariskiChart_of_existsCharPChartMap (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hTay : ExistsCharPChartMap.{u} p) : ExistsBaseDoubleChartFromZariskiChart Λ hB :=
  existsBaseDoubleChartFromZariskiChart_of_existsGradedChartOnBasicOpen Λ hB hTay (existsGradedChartOnBasicOpen Λ hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

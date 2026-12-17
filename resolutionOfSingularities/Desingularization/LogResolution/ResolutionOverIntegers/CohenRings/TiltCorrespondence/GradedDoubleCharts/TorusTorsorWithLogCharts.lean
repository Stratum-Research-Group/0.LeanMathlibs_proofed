import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousChartMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsorGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorsorProductForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

theorem existsTorusTorsorWithLogCharts_of_torsorProductFormOverChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hg : GradingProperties Λ) (hm : ModelProperties Λ) (hD : ExistsBoundaryDivisorData Λ) (hL : LaurentChartProperties Λ)
    (hA : TorusTorsorIsAffine Λ) (hP : TorusCoordsSpanDistinctPrimes Λ) (hG : GradingExtendsToTorusTorsor Λ) (hZP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductFormOverChart Λ hB)
    (hZC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTorusTorsorWithLogCharts Λ hB := by
  intro K₁ _ _ _ jj F₁ A₁ hA₁ hX₁ hpF hsc1 hsnc _hZ
  subst hpF
  obtain ⟨r, N, E, α, B, x, hDD⟩ := hD K₁ jj F₁ A₁ hA₁ hX₁ hsnc
  have hDD' := isBoundaryDivisorData_congr hX₁ hDD
  have : FaithfulSMul Λ (RationalFunctionField (K₁ := K₁) r) := faithfulSMul_rationalFunctionField r
  obtain ⟨AA₀, hAA, hspec, hpre⟩ := hA K₁ (RationalFunctionField (K₁ := K₁) r) jj r N F₁.G A₁ (pullback F₁.X F₁.π) E α B x (indeterminate r)
    hA₁ hDD' (algebraicIndependent_indeterminate r) (adjoin_range_indeterminate_eq_top r)
  obtain ⟨G₂, hg1, hg2⟩ := hG K₁ jj F₁.G (RationalFunctionField (K₁ := K₁) r) r (indeterminate r) (algebraicIndependent_indeterminate r) (adjoin_range_indeterminate_eq_top r)
  have c : TorsorHypotheses F₁ A₁ E α B x (indeterminate r) AA₀ G₂ :=
    ⟨hb, hv, hg, hL, hA₁, hX₁, hsnc, hDD', algebraicIndependent_indeterminate r, adjoin_range_indeterminate_eq_top r, hAA, hspec, hpre, hg1, hg2⟩
  obtain ⟨hprime, hdist⟩ := hP K₁ (RationalFunctionField (K₁ := K₁) r) jj r N F₁.G A₁ (pullback F₁.X F₁.π) E α B x (indeterminate r) AA₀ hA₁ hDD'
    (algebraicIndependent_indeterminate r) (adjoin_range_indeterminate_eq_top r) hAA hspec c.coord_mem
  let F₂ : EquivariantBoundaryVariety Λ (RationalFunctionField (K₁ := K₁) r) (jj + r) :=
    { X := spec AA₀, G := G₂, π := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian.monomialIdeal (indeterminate r) α, var := hv.spec_var hAA, inv := c.isCoveredByHomogeneousCharts, idl := c.isCoherentIdeal_monomialIdeal,
      πinv := c.isHomogeneousIdeal_monomialIdeal, reg := c.isLogRegular_monomialIdeal_of_one_mem, p := F₁.p, p_prime := F₁.p_prime, p_nonunit := F₁.p_nonunit,
      pπ := c.residueChar_mem_monomialIdeal, πdeg0 := c.exists_homogeneous_chart_monomialIdeal_eq_spanIn_piece_zero }
  have hcons : IsTorsorConstruction F₁ A₁ E α B x (indeterminate r) AA₀ F₂ :=
    ⟨hA₁, hX₁, hsnc, hDD', algebraicIndependent_indeterminate r, adjoin_range_indeterminate_eq_top r, hAA, hspec, hpre, rfl, rfl, fun _ => rfl, hg1, hg2⟩
  have hup : ∀ R ∈ F₂.X, pullback F₂.X F₂.π R = pullToExtension F₁.X (pullback F₁.X F₁.π) R := fun R hR =>
    (c.pullback_monomialIdeal_eq_spanIn hR).trans (c.pullToExtension_pullback_eq_spanIn hR).symm
  have hprod := hZP K₁ (RationalFunctionField (K₁ := K₁) r) jj r N F₁ A₁ E α B x (indeterminate r) AA₀ F₂ rfl hsc1 hcons
  refine ⟨RationalFunctionField (K₁ := K₁) r, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, r, F₂, AA₀, α,
    fun i => ⟨indeterminate r i, c.coord_mem i⟩, hAA, rfl, c.isSurjectiveOnLocalRings, c.isLocallyProductAffineTorusGraded, rfl, hup, hDD'.2.2.1,
    fun R hR => c.pullback_monomialIdeal_eq_spanIn hR, hprime, hdist, hg1, hg2, fun R hR => c.isStrictNormalCrossingsPrincipal_pullback_monomialIdeal hR, ?_, hprod⟩
  intro R hR hbd
  obtain ⟨R₁, hR₁X, hdom⟩ := c.isSurjectiveOnLocalRings.1 R hR
  have hbd₁ : (1 : K₁) ∉ pullback F₁.X F₁.π R₁ := by
    intro h1; apply hbd; rw [hup R hR]
    exact Submodule.subset_span ⟨1, ⟨R₁, hR₁X, hdom, h1⟩, map_one _⟩
  let F₁F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₁ jj F₁.p t :=
    { toEquivariantBoundaryVariety := F₁, pe := rfl, algebraMap_mem_boundaryIdeal := hsc1, pinv := fun R' hR' => by
        obtain ⟨g', hg'⟩ := (hsnc R' hR').2
        exact ⟨g', (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.pullback_self_eq hb hg hv F₁.var F₁.idl hR').symm.trans hg'⟩ }
  have hpK : (F₁.p : K₁) ≠ 0 := fun h0 => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.p_ne_zero hB
    ((FaithfulSMul.algebraMap_injective Λ K₁) (by rw [map_natCast, map_zero]; exact h0))
  obtain ⟨zc₁, hR₁c, hinv, -, 𝒢, hxs, hg₁, hg₂⟩ := hZC F₁.p κ red e m s t φ hB K₁ jj F₁F F₁.X F₁.X R₁ hpK
    (hm.self F₁).1 ⟨subset_rfl, fun R' hR' => hv.pt F₁.var hR'⟩ F₁.inv hR₁X (hsnc R₁ hR₁X) hbd₁
  obtain ⟨a, la, zc₂, -, -, -, -, hR₂, -, -, hover⟩ := hprod R hR hbd zc₁ R₁ ⟨hinv, 𝒢, hxs, hg₁, hg₂⟩ hR₁c hdom
  obtain ⟨-, -, I, J, μ, lam', -, -, -, -, -, -, σ, Φ, hco, -, -, -, hxs₂, hα⟩ := hover
  refine ⟨zc₂, hR₂, ⟨fun i => σ.symm (Sum.inl i), σ.symm.injective.comp Sum.inl_injective⟩, ?_,
    fun i => ⟨?_, ?_⟩⟩
  · ext l
    rw [hxs₂ l, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Equiv.symm_apply_eq]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩
  · exact hco _ i (by simp)
  · exact hα _ i (by simp)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

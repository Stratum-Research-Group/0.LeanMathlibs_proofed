import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.RationalImageSubalgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.TorusLaw
universe u

theorem variableTorusIsFamily_of_gaussExtensionProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hG : GaussExtensionProperties k) : VariableTorusIsFamily k := by
  intro K K' _ _ _ _ s η η' i v c R₀ S₀ b τ' hV hg hc hR _ hcen hM hfr hSR hi hv
  have hR' : η'.R = ⊤ := ((hG.top hV hg (fun a => (hc a).1)).1).2 hR
  obtain ⟨R₀', hBle, hLoc', hCen', hM', hmin⟩ := exists_minimal_isLocalSubalgebra_hasCenter hg hc hR hR' R₀ hcen hM
  have hid : ∀ f, constantCoeff (toFinOne τ' f) = f := constantCoeff_toFinOne hi hv hV
  have hT : toFinOne τ' 1 = C 1 := by rw [map_one, map_one]
  have hfix : IsInvariantUnderUnitPolydisc η' (toFinOne τ') :=
    hG.tor (toFinOne τ') hV hg (fun a => (hc a).1.le) (toFinOne_map_eq_C hi hv) (mapsToUnitMultiple_bot_toFinOne hi hv)
  have hS'B : Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v) ≤
      Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hSR))
  refine ⟨toFinOne τ', hid, hT, R₀', fun f d => coeff_toFinOne τ' f d, hLoc', hCen', hM',
    ⟨fun f => compExpand_toFinOne_eq_subst_torusLaw hi hv hV f, by rw [η'.one], hfix,
      spansFractionField_of_isPureTranscendentalExtension i v hV S₀ hfr _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
        (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)),
      inHenselization_of_mem_polynomialSubalgebra _ R₀' _ (hS'B.trans hBle) (toFinOne_mem_polynomialSubalgebra_adjoin hi hv S₀)⟩,
    fun x hx => hBle (Algebra.subset_adjoin (Or.inl hx)),
    fun a => hBle (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)),
    hmin, fun R => ⟨preservesCoeffs_toFinOne_iff τ' R, fun m => mapsToUnitMultiple_toFinOne_iff τ' R m⟩, ?_⟩
  intro Ω _ _ _ _ N P' L' a l g _ _ _ hgi hgv
  exact represents_toFinOne hi hv hR' hV hfix P' a l g hgi hgv

end Desingularization.SemistableReduction.CubeTranslations

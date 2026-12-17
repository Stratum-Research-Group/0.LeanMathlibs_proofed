import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocalToricFormAtBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorPointDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TraceDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorChartExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LogBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorToroidal
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.BlowupModelSeparated
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorChartToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ}

theorem torsorChartPointIsLocallyToric [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hTorsorChartToric : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.RadiusTorsorChartIsLocalToricFormAtBoundary k tt)
    (hOK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p tt B) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints.TorsorChartPointIsLocallyToric V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  haveI : Fact (BoundaryContainsParameters B.F tt) := ⟨hOK.2.1⟩
  intro r₀ D Uc hUc z hz R₁ hR₁ W' hval hdW hdz
  have hb : ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k
  have hI : IdealSheafProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k
  have hv : VarietyProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k
  have hm : ModelProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties k
  have : FaithfulSMul k (T.Kf (i+2)) := (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K (T.Kf (i+2))]
    exact (algebraMap K _).injective.comp (FaithfulSMul.algebraMap_injective k K))
  have : FaithfulSMul k D.K₂ := (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K D.K₂]
    exact (algebraMap K _).injective.comp (FaithfulSMul.algebraMap_injective k K))
  obtain ⟨hTr, hadj, hX, hπX, -⟩ := D.rad
  rcases Nat.eq_zero_or_pos r₀ with h0 | hr
  · subst h0
    exact (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.not_isNormalVariety_radiusTorsorOfIdeals_zero _ _ _ _ hTr hadj D.X2.F.var hX).elim
  obtain ⟨R₂, hR₂X, hd12⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorPointDescent.radiusTorsorPointDominatesTorsorPoint (V := V) (tt := tt) r₀ D Uc hUc R₁ hR₁
  set F := (T.X' (i+2)).F with hF
  have hsc : BoundaryContainsParameters F tt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.boundaryContainsParameters_frameOverBase hb B.F hOK.2.1 (T.X' (i+2))
  have hR₁' := hR₁
  obtain ⟨A, m₁, m₂, hTD, hR₁A⟩ := hR₁'
  have hCR₁ : radiusTorsorChart A m₁ m₂ r₀ D.Tt ≤ R₁ := RadiusTorsor.le_of_mem_spec hR₁A
  have hAR₁ : A ≤ comapBase (K := T.Kf (i+2)) R₁ := fun a ha =>
    hCR₁ (NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hlocR₁ : IsLocalSubalgebra R₁ := (hb.spec_iff.1 hR₁A).1
  obtain ⟨R, ⟨hRA, hdR⟩, -⟩ := hb.centre (LaurentAdjoin.isLocalSubalgebra_comapBase (K := T.Kf (i+2)) hlocR₁) hAR₁
  obtain ⟨⟨W, hWm, hUW⟩, -, hsnc, -, -⟩ := hUc
  have hRU : R ∈ Uc := hTD.2.2.1 hRA
  have hO := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.mem_or_inv_mem_comapBase (K := T.Kf (i+2)) hval
  have hOR₁ : Dominates (comapBase (K := T.Kf (i+2)) W') (comapBase R₁) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.dominates_comapBase hdW
  have hOR : Dominates (comapBase (K := T.Kf (i+2)) W') R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.dominates_trans hOR₁ hdR
  have hRz : R = z := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.blowupModelSeparated k (T.Kf (i+2)) (i+2) F W hWm R (hUW.1 hRU) z (hUW.1 hz) _ hO hOR hdz
  subst hRz
  obtain ⟨R₀, hR₀, hd0⟩ := (hm.var hWm).2.2.1.1 R (hUW.1 hRU)
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt hXX F.idl hR).1
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.principal_of_mem_over_sncBase (T.X' (i+2)) R₀ hR₀
  have hlocR : IsLocalSubalgebra R := (hb.spec_iff.1 hRA).1
  have hpullR : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F R = spanIn R {g} := by
    show pullback F.X F.π R = _
    rw [hI.pull_at F.var hR₀ hlocR hd0, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd0.1]
  have hgR : g ∈ R := hd0.1 (hπR R₀ hR₀ (by rw [hg]; exact RadiusTorsor.mem_spanIn_self R₀ g))
  have hpg : (F.p : T.Kf (i+2)) ∈ spanIn R {g} := by
    rw [← hpullR]; exact Submodule.subset_span ⟨R₀, hR₀, hd0, F.pπ R₀ hR₀⟩
  have hp0 : ((F.p : ℕ) : T.Kf (i+2)) ≠ 0 := by
    rw [← map_natCast (algebraMap k (T.Kf (i+2)))]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k _)).2 (Nat.cast_ne_zero.2 F.p_prime.ne_zero)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨c, -, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn hpg
    exact hp0 (by rw [hc, mul_zero])
  have hAR : A ≤ R := (hb.spec_iff.1 hRA).2.1
  obtain ⟨hNR, hDR⟩ := hTD.2.2.2.2.2.2.2 R hRA
  have hm₁R : m₁ ∈ R := hAR hTD.2.2.2.1
  have hm₂R : m₂ ∈ R := hAR hTD.2.2.2.2.1
  have hs1 : spanIn R {g} = spanIn R {m₁} := hpullR.symm.trans hNR
  have hm₁0 : m₁ ≠ 0 := by
    rintro rfl
    have : g ∈ spanIn R {(0 : T.Kf (i+2))} := by rw [← hs1]; exact RadiusTorsor.mem_spanIn_self R g
    obtain ⟨c, -, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn this
    exact hg0 (by rw [hc, mul_zero])
  have h1m₂ : (1 : T.Kf (i+2)) ∈ spanIn R {m₂} := by rw [← hDR]; exact R.one_mem
  obtain ⟨c₂, -, hc₂⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn h1m₂
  have hm₂0 : m₂ ≠ 0 := by rintro rfl; rw [mul_zero] at hc₂; exact one_ne_zero hc₂
  have hm₁g : spanIn R {g} ⊆ radicalIn R {m₁} := by
    intro x hx
    have hx' : x ∈ spanIn R {m₁} := hs1 ▸ hx
    obtain ⟨c, hcR, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn hx'
    exact ⟨hc ▸ R.mul_mem hcR hm₁R, 1, by rw [pow_one]; exact hx'⟩
  have hm₂g : spanIn R {g} ⊆ radicalIn R {m₂} := by
    intro x hx
    have hxR : x ∈ R := by
      obtain ⟨c, hcR, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn hx
      rw [hc]; exact R.mul_mem hcR hgR
    refine ⟨hxR, 1, ?_⟩
    rw [pow_one, ← hDR]; exact hxR
  obtain ⟨C0, -⟩ := (hsnc R hRU).1
  have C : LogCoordinates R (spanIn R {g}) := hpullR ▸ C0
  have hR₂' := hR₂X
  rw [hX] at hR₂'
  obtain ⟨A₂, n₁, n₂, hTD₂, hR₂A₂⟩ := hR₂'
  have hA₂R₂ : A₂ ≤ comapBase (K := T.Kf (i+2)) R₂ := fun a ha =>
    RadiusTorsor.le_of_mem_spec hR₂A₂ (NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hlocR₂ : IsLocalSubalgebra R₂ := (hb.spec_iff.1 hR₂A₂).1
  obtain ⟨R₃, ⟨hR₃A₂, hdR₃⟩, -⟩ := hb.centre (LaurentAdjoin.isLocalSubalgebra_comapBase (K := T.Kf (i+2)) hlocR₂) hA₂R₂
  have hR₃X : R₃ ∈ F.X := hTD₂.2.2.1 hR₃A₂
  have hO₂ : Dominates (comapBase (K := T.Kf (i+2)) W') (comapBase R₂) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.dominates_comapBase (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.dominates_trans hdW hd12)
  have hR₃₀ : R₃ = R₀ := F.var.2 R₃ hR₃X R₀ hR₀ _ hO (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.dominates_trans hO₂ hdR₃) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.dominates_trans hOR hd0)
  subst hR₃₀
  have hset : {f | ∃ R'' ∈ F.X, Dominates (comapBase (K := T.Kf (i+2)) R₂) R'' ∧ f ∈ pullback F.X F.π R''} = F.π R₃ := by
    ext f; constructor
    · rintro ⟨R'', hR'', hd, hf⟩
      have heq : R'' = R₃ := F.var.2 R'' hR'' R₃ hR₃X _ hO (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.dominates_trans hO₂ hd) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm.dominates_trans hO₂ hdR₃)
      subst heq; rwa [hI.pull_self F.var F.idl hR''] at hf
    · intro hf; exact ⟨R₃, hR₃X, hdR₃, by rw [hI.pull_self F.var F.idl hR₃X]; exact hf⟩
  have hRR' : ∀ x ∈ R₃, algebraMap (T.Kf (i+2)) D.K₂ x ∈ R₁ := fun x hx => hdR.1 (hd0.1 hx)
  have hπ' : boundaryIdeal D R₁ = spanIn R₁ {algebraMap (T.Kf (i+2)) D.K₂ g} := by
    show pullback D.X2.F.X D.X2.F.π R₁ = _
    rw [hI.pull_at D.X2.F.var hR₂X hlocR₁ hd12, hπX R₂ hR₂X]
    unfold pullToExtension
    rw [hset, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd12.1, hg]
    apply Set.Subset.antisymm
    · have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.spanIn_image_subset_of_subset hRR' (S := spanIn R₃ {g}) (S' := {g})
        (ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le (le_refl R₃) {g}).le
      rwa [Set.image_singleton] at this
    · have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.spanIn_image_subset_of_subset hRR' (S := {g}) (S' := spanIn R₃ {g})
        (ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le (le_refl R₃) {g}).ge
      rwa [Set.image_singleton] at this
  have htg : ∀ l, algebraMap k (T.Kf (i+2)) (tt l) ∈ spanIn R {g} := by
    intro l
    rw [← hpullR]; exact Submodule.subset_span ⟨R₃, hR₃X, hd0, hsc R₃ hR₃X l⟩
  have hLC : Nonempty (LogCoordinates R₁ (spanIn R₁ {algebraMap (T.Kf (i+2)) D.K₂ g})) := by
    by_cases hgU : IsUnitIn R g
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.nonempty_logCoordinates_radiusTorsorChart_of_dominates k hb hRA hTD.1 C hgU hm₁R hm₁g hm₂R hm₂g hr hTr hadj hR₁A hdR
    · exact (hTorsorChartToric (T.Kf (i+2)) A R hRA hTD.1 g F.p F.p_prime F.p_nonunit hgR hpg htg ⟨C⟩ hgU m₁ m₂ hm₁R hm₁0 hm₁g hm₂R
        hm₂0 hm₂g r₀ hr D.K₂ D.Tt hTr hadj R₁ hR₁A hdR (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) hpullR (boundaryIdeal D) hπ').1
  have hLoc : IsChartPoint R₁ ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (R.map (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂))
      (algebraMap (T.Kf (i+2)) D.K₂ '' boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R ∪ {D.Tt}) (boundaryIdeal D) R₁ := by
    by_cases hgU : IsUnitIn R g
    · exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm.isLocalToricForm_radiusTorsorChart_of_isUnitIn k hb hRA hTD.1 C hgU hm₁R hm₁g hm₂R hm₂g hr hTr hadj hR₁A hdR
        (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) hπ'
    · exact (hTorsorChartToric (T.Kf (i+2)) A R hRA hTD.1 g F.p F.p_prime F.p_nonunit hgR hpg htg ⟨C⟩ hgU m₁ m₂ hm₁R hm₁0 hm₁g hm₂R
        hm₂0 hm₂g r₀ hr D.K₂ D.Tt hTr hadj R₁ hR₁A hdR (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) hpullR (boundaryIdeal D) hπ').2
  exact ⟨hLoc.1, by unfold IsLogRegular; rw [hπ']; exact hLC, ⟨R₂, hR₂X, hd12⟩, hLoc.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorChartToricForm

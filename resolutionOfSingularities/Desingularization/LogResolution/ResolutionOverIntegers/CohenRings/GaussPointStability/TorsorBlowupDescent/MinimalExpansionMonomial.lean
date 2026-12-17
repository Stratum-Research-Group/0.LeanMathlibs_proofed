import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.WeightIdealMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorToroidal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.MonomialExtensionOfGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalSpanComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToroidalWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
universe u

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.CubeLogBlowup.MonomialExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull in
theorem exists_monomialIdeal_extension_of_isOpenSubspace {k : Type u} [CommRing k] {mt : ℕ} {t : Fin mt → k} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k)
    (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hmin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t) (hper : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t)
    (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V W : PointSpace k K) (m : IdealSheaf k K) (p : ℕ)
    (hp : p.Prime) (hpu : ¬ IsUnit (p : k)) (hpX : ∀ R ∈ X, (p : K) ∈ π₀ R) (htX : ∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)
    (hgood : IsGoodOverBase X π₀ V) (hPr : ∀ R ∈ V, IsPrincipalAt (pullback X π₀) R) (hWV : IsOpenSubspace W V) (hWne : W.Nonempty) (hmW : IsCoherentIdeal W m)
    (hmono : ∀ R ∈ W, IsMonomialIdealAt (pullback X π₀) m R) :
    ∃ m', IsCoherentIdeal V m' ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) m' R) ∧ ∀ R ∈ W, m' R = m R := by
  obtain ⟨hX, hπ₀, hVv, -, -⟩ := id hgood
  have hWv : IsNormalVariety W := hV.openVar K W V hVv hWV hWne
  obtain ⟨hidl, hres, -, -⟩ := extensionByClosure_of_properties k hB hG hV (V := W) (W := V) (J := m) hVv hWv hmW
  refine ⟨extendByClosure W m, hidl, ?_, hres⟩
  have h1 : IsCoherentIdeal V unitIdeal := (hI.ops hidl hidl).2.2.2.2
  have h1m : ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) unitIdeal R := fun R _ => isMonomialIdealAt_unitIdeal (pullback_subset hX hπ₀ R)
  have hVn : ∀ R' ∈ V, R' ∈ normalizedBlowup V unitIdeal := fun R' hR' => (hN.of_princ hVv h1 hR').2 ⟨1, unitIdeal_eq_spanIn_one R'⟩
  intro R hR
  apply subset_antisymm
  · intro f hf
    obtain ⟨T, hTfin, hTM, hfT, hTmin⟩ := hmin K X π₀ V p hp hpu hpX htX hgood R hR (Or.inl (hPr R hR)) f hf.1
    have hTC : T ⊆ extendByClosure W m R := by
      intro t' ht
      refine ⟨(hTM ht).1, fun R' hR' hle => ?_⟩
      have hfm : f ∈ spanIn R' (m R' ∩ boundaryMonoid (pullback X π₀) R') := by
        have h := hf.2 R' hR' hle; rwa [hmono R' hR'] at h
      have hp' := hper K X π₀ V unitIdeal p hp hpu hpX htX hgood h1 h1m R hR (Or.inl (hPr R hR)) f hf.1 T hTfin hTM hfT hTmin R'
        (hVn R' (hWV.1 hR')) hle (m R' ∩ boundaryMonoid (pullback X π₀) R') Set.inter_subset_right hfm ht
      rw [hmono R' hR']; exact hp'
    exact spanIn_mono (S := T) (T := extendByClosure W m R ∩ boundaryMonoid (pullback X π₀) R) (fun t' ht => ⟨hTC ht, hTM ht⟩) hfT
  · exact spanIn_subset_extendByClosure (fun R' hR' => ⟨_, hmono R' hR'⟩) Set.inter_subset_left

theorem monomialEqUnitMulHomogeneous_of_minimalExpansion (k : Type u) [CommRing k] [IsLocalRing k] (hN : NormalizedBlowupProperties k)
    (hmin : EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsMinimalMonomialExpansion k t) (hper : EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MinimalExpansionPersists k t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.MonomialEqUnitMulHomogeneous k := by
  intro p _ κ _ _ red ee mt sb t ph hW0 hpu K _ _ _ j F W V hW hVW hinv hgood R hRV m hm
  have := hW0.isDomain; have := hW0.isNoetherianRing_of_frobeniusLiftBase
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := chartAxioms_of_isNoetherianRing k
  have hGr : GradingProperties k := gradingProperties_of_chartAxioms (k := k) hB
  have hVr : VarietyProperties k := varietyProperties_of_gradingProperties (k := k) hB hGr
  have hI : IdealSheafProperties k := idealSheafProperties_of_varietyProperties (k := k) hB hGr hVr
  have hKr : KrullDomainProperty k := krullDomainProperty_of_chartAxioms k hB
  obtain ⟨J, ⟨hJ, -, -⟩, hWeq⟩ := id hW
  have hWv : IsNormalVariety W := by rw [hWeq]; exact (hN.var F.var hJ).1
  have hVv : IsNormalVariety V := hVr.openVar K V W hWv hVW ⟨R, hRV⟩
  have hOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X := fun R₂ hR₂ => by
    have h := hVW.1 hR₂
    rw [hWeq] at h
    obtain ⟨R₃, hR₃, -, -, -, -, -, -, hd⟩ := h
    exact ⟨R₃, hR₃, hd⟩
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := (hI.pull_idl F.var (LocalToricChart.isOpenSubspace_self hVr hVv) hOver F.idl).1
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hVv hRV
  obtain ⟨S, hSfin, hSA, -, hS⟩ := hπV A hA hAV
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  have hloc := (hB.spec_iff.1 hRA).2
  have hc : ∀ s ∈ S, ∃ n : ℕ, ∃ c ∈ R, s ^ n = c * m := by
    intro s hs
    have hs' : s ∈ pullback F.X F.π R := by rw [hS R hRA]; exact Submodule.subset_span hs
    obtain ⟨-, n, hn⟩ := hmrad hs'
    obtain ⟨c, hcR, hce⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hn
    exact ⟨n, c, hcR, hce⟩
  choose! nf cf hcfR hcf using hc
  classical
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc (insert m (hSfin.toFinset.image cf)) (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_insert_iff,
      Set.mem_image] at hx
    rcases hx with rfl | ⟨s, hs, rfl⟩
    exacts [hmR, hcfR s hs])
  obtain ⟨hA₁, hspec₁⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₁ : R ∈ spec (away A d) := by rw [hspec₁]; exact ⟨hRA, hdU⟩
  have hA₁A : ∀ R'' ∈ spec (away A d), R'' ∈ spec A := fun R'' h => by rw [hspec₁] at h; exact h.1
  have hmA₁ : m ∈ away A d := hsub (by simp)
  have hcA₁ : ∀ s ∈ S, cf s ∈ away A d := fun s hs => hsub (by
    simp only [Finset.coe_insert, Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_insert_iff, Set.mem_image]
    exact Or.inr ⟨s, hs, rfl⟩)
  have hmono₁ : ∀ R'' ∈ spec (away A d), m ∈ boundaryMonoid (pullback F.X F.π) R'' := by
    intro R'' hR''
    have hR''A := hA₁A R'' hR''
    have hle : away A d ≤ R'' := (hB.spec_iff.1 hR'').2.1
    refine ⟨hle hmA₁, hm0, ?_⟩
    rw [hS R'' hR''A]
    apply MonomialHull.spanIn_subset_radicalIn
    intro s hs
    exact ⟨(hB.spec_iff.1 hR''A).2.1 (hSA hs), nf s,
      (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨cf s, hle (hcA₁ s hs), hcf s hs⟩⟩
  let m₀ : IdealSheaf k K := fun R'' => spanIn R'' {m}
  have hopen : IsOpenSubspace (spec (away A d)) V :=
    ⟨fun R'' h => hAV (hA₁A R'' h), fun R'' h => ⟨away A d, hA₁, h, subset_rfl⟩⟩
  have hidl : IsCoherentIdeal (spec (away A d)) m₀ := by
    intro A' _ hA'
    refine ⟨{m}, Set.finite_singleton m, ?_, ⟨m, rfl, hm0⟩, fun _ _ => rfl⟩
    rw [Set.singleton_subset_iff]
    refine hB.mem_local.2 fun R'' hR'' => ?_
    exact (hB.spec_iff.1 (hA' hR'')).2.1 hmA₁
  have hmmono : ∀ R'' ∈ spec (away A d), IsMonomialIdealAt (pullback F.X F.π) m₀ R'' := by
    intro R'' hR''
    have hmm : m ∈ spanIn R'' {m} := (MinimalExponents.mem_spanIn_singleton_iff (R := R'')).2 ⟨1, R''.one_mem, (one_mul m).symm⟩
    show spanIn R'' {m} = spanIn R'' (spanIn R'' {m} ∩ boundaryMonoid (pullback F.X F.π) R'')
    apply Set.Subset.antisymm
    · intro x hx
      have hsub' : ({m} : Set K) ⊆ spanIn R'' {m} ∩ boundaryMonoid (pullback F.X F.π) R'' :=
        Set.singleton_subset_iff.2 ⟨hmm, hmono₁ R'' hR''⟩
      exact (Submodule.span_mono (R := R'') hsub') hx
    · intro x hx
      have hle : Submodule.span R'' (spanIn R'' {m} ∩ boundaryMonoid (pullback F.X F.π) R'') ≤ Submodule.span R'' {m} :=
        Submodule.span_le.2 (fun y hy => hy.1)
      exact hle hx
  obtain ⟨m', hm'I, hm'mono, hm'eq⟩ := exists_monomialIdeal_extension_of_isOpenSubspace hB hGr hVr hI hN (hmin p κ red ee mt sb t ph hW0 hpu) (hper p κ red ee mt sb t ph hW0 hpu)
    K F.X F.π V (spec (away A d)) m₀ F.p F.p_prime F.p_nonunit F.pπ F.algebraMap_mem_boundaryIdeal (show IsGoodOverBase F.X F.π V from ⟨F.var, F.idl, hVv, hOver, fun R' h => (hgood R' h).1⟩)
    (fun R' h => (hgood R' h).2) hopen ⟨R, hRA₁⟩ hidl hmmono
  have hinvm := monomialIdealInvariant hB hGr hVr hKr K j F.toEquivariantBoundaryVariety W V m' hW hVW hinv (fun R' h => (hgood R' h).1) hm'I hm'mono
  obtain ⟨B, hB₁, hBinv, hRB, hBV⟩ := hinv R hRV
  obtain ⟨H, -, hHhom, hH⟩ := hinvm B hB₁ hBinv hBV
  have hspan : spanIn R H = spanIn R {m} := (hH R hRB).symm.trans (hm'eq R hRA₁)
  obtain ⟨s, hsH, hsU⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal.exists_mem_isUnitIn_div_of_spanIn_eq_singleton hB (hB.spec_iff.1 hRA).1 hm0 hspan
  have hs0 : s ≠ 0 := fun h0 => hsU.2.1 (by rw [h0, zero_div])
  refine ⟨(s / m)⁻¹, s, ⟨hsU.2.2, inv_ne_zero hsU.2.1, by rw [inv_inv]; exact hsU.1⟩, hHhom s hsH, ?_⟩
  field_simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm

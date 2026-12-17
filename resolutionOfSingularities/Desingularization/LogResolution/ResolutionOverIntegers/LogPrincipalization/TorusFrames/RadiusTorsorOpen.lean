import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorGenerator

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem normalizedBlowupChart_radiusTorsorChart (hB : ChartAxioms k) [FaithfulSMul k K] [FaithfulSMul k K'] (A : Subalgebra k K) (S : Set K) (t : K)
    (m₁ m₂ : K) (r : ℕ) (T : K') :
    normalizedBlowupChart (radiusTorsorChart A m₁ m₂ r T) (algebraMap K K' '' S) (algebraMap K K' t) =
      radiusTorsorChart (normalizedBlowupChart A S t) m₁ m₂ r T := by
  unfold normalizedBlowupChart radiusTorsorChart
  apply ToricExtensionNormalizedBlowup.normalization_congr hB
  intro O hO
  rw [Algebra.adjoin_le_iff, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.union_subset_iff,
    SetLike.coe_subset_coe, SetLike.coe_subset_coe, ToricExtensionNormalizedBlowup.normalization_le_iff hB hO, Algebra.adjoin_le_iff,
    Set.union_subset_iff, SetLike.coe_subset_coe, ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff, ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff,
    ToricExtensionNormalizedBlowup.normalization_le_iff hB (ToricExtensionNormalizedBlowup.isValuationSubalgebra_comapBase hO), Algebra.adjoin_le_iff, Set.union_subset_iff,
    SetLike.coe_subset_coe]
  have himg : ((fun f => f / algebraMap K K' t) '' (algebraMap K K' '' S) ⊆ (O : Set K')) ↔
      ((fun f => f / t) '' S ⊆ (comapBase (K := K) O : Set K)) := by
    constructor
    · rintro h _ ⟨f, hf, rfl⟩
      show algebraMap K K' (f / t) ∈ O
      rw [map_div₀]; exact h ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    · rintro h _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      have := h ⟨f, hf, rfl⟩
      show algebraMap K K' f / algebraMap K K' t ∈ O
      rw [← map_div₀]; exact this
  rw [himg]
  tauto

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_singleton_eq_of_isUnitIn {R : Subalgebra k K} {g : K} (hg : IsUnitIn R g) : spanIn R {g} = (R : Set K) := by
  apply Set.Subset.antisymm
  · exact RadiusTorsor.spanIn_subset (Set.singleton_subset_iff.2 hg.1)
  · intro x hx
    have hx' : x = (⟨x * g⁻¹, R.mul_mem hx hg.2.2⟩ : R) • g := by
      show x = x * g⁻¹ * g
      rw [mul_assoc, inv_mul_cancel₀ hg.2.1, mul_one]
    show x ∈ Submodule.span R {g}
    rw [hx']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isCoherentIdeal_mono {V W : PointSpace k K} {J : IdealSheaf k K} (h : V ⊆ W) (hJ : IsCoherentIdeal W J) : IsCoherentIdeal V J :=
  fun A hA hAV => hJ A hA (hAV.trans h)

theorem isHomogeneousIdeal_mono {j : ℕ} {G : TorusGrading k K j} {V W : PointSpace k K} {J : IdealSheaf k K} (h : V ⊆ W)
    (hJ : G.IsHomogeneousIdeal W J) : G.IsHomogeneousIdeal V J :=
  fun A hA hAi hAV => hJ A hA hAi (hAV.trans h)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem radiusTorsorHypotheses_of_generator (hI : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {W V' : PointSpace k K} {N : IdealSheaf k K} {r : ℕ}
    (hW : F.IsBlowupModel W) (hV'W : IsOpenSubspace V' W) (hne : V'.Nonempty) (hinv : F.G.IsCoveredByHomogeneousCharts V') (hr : 0 < r)
    (hNi : IsCoherentIdeal V' N) (hNinv : F.G.IsHomogeneousIdeal V' N)
    (hP : ∀ R ∈ V', N R ⊆ R ∧ pullback F.X F.π R ⊆ R ∧ ∃ g, g ≠ 0 ∧ g ∈ R ∧ N R = spanIn R {g} ∧
      pullback F.X F.π R ⊆ spanIn R {g}) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N unitIdeal r := by
  refine ⟨hW, hV'W, hne, hinv, hr, hNi, (hI.ops hNi hNi).2.2.2.2, hNinv,
    (hI.ops_inv hNi hNinv hNinv).2.2.2.2, fun R hR => (hP R hR).1, fun R hR => ?_⟩
  obtain ⟨-, h2, g, hg0, hgR, hN, hpg⟩ := hP R hR
  have hU1 : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  refine ⟨⟨g, ⟨hgR, hg0, fun x hx => ⟨h2 hx, 1, by rw [pow_one]; exact hpg hx⟩⟩, hN⟩,
    ⟨1, ⟨R.one_mem, one_ne_zero, fun x hx => ⟨h2 hx, 1, ?_⟩⟩, (spanIn_singleton_eq_of_isUnitIn hU1).symm⟩⟩
  rw [pow_one, spanIn_singleton_eq_of_isUnitIn hU1]; exact h2 hx

end

end RadiusTorsorGenerator

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator in
theorem torsorOpenInPulledModel {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] [FaithfulSMul Λ K]
    (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ) (hI : IdealSheafProperties Λ)
    (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) : TorsorOpenInPulledModel F F₂ := by
  intro V J r₀ T hJ hVo hVinv hPr hr hRad
  have : FaithfulSMul Λ K₂ := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := Λ) (K := K)
  obtain ⟨hTt, hTK, hX₂, -⟩ := hRad
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · subst hVe
    have h0 : radiusTorsor F (∅ : PointSpace Λ K) r₀ T = ∅ := by
      ext R'
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨A, m₁, m₂, hD, -⟩
      exact hD.2.2.1 (hb.top hD.1.2.1)
    have h1 : preimageOver (normalizedBlowup F₂.X (pullToExtension F.X J)) (∅ : PointSpace Λ K) = ∅ := by
      ext R'; simp [preimageOver]
    rw [h0, h1]
    exact ⟨rfl, Set.empty_subset _, fun R h => h.elim⟩
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  obtain ⟨hJi, hJinv, -⟩ := id hJ
  obtain ⟨hW₁var, hW₁mod, -, hW₁inv⟩ := hN.var F.var hJi
  have hW₁W₁ : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun _ hR => hv.pt hW₁var hR⟩
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt hXX F.idl hR).1
  have hgen : ∀ R₀ ∈ F.X, ∀ g, F.π R₀ = spanIn R₀ {g} → g ≠ 0 := by
    intro R₀ hR₀ g hg hg0
    obtain ⟨-, -, T', -, ⟨f, hfT, hf0⟩, hT'⟩ := hI.at_pt hXX F.idl hR₀
    have hf : f ∈ F.π R₀ := by rw [hT']; exact Submodule.subset_span hfT
    rw [hg, hg0] at hf
    have hf' : f ∈ Submodule.span R₀ ({0} : Set K) := hf
    rw [Submodule.span_zero_singleton] at hf'
    exact hf0 ((Submodule.mem_bot _).1 hf')
  have hWmod : F.IsBlowupModel (normalizedBlowup F.X J) := hm.isModel_blowup (hm.self F).1 hJ
  have hpI := hI.pull_idl F.var hW₁W₁ hW₁mod.1 F.idl
  have hpIdl : IsCoherentIdeal (normalizedBlowup F.X J) (frameBoundaryIdeal F) := hpI.1
  have hpInv : F.G.IsHomogeneousIdeal (normalizedBlowup F.X J) (frameBoundaryIdeal F) := hpI.2.2 F.G F.inv (hW₁inv F.G F.inv hJinv) F.πinv
  have hPW : ∀ R ∈ normalizedBlowup F.X J, frameBoundaryIdeal F R ⊆ R ∧ pullback F.X F.π R ⊆ R ∧ ∃ g, g ≠ 0 ∧ g ∈ R ∧
      frameBoundaryIdeal F R = spanIn R {g} ∧ pullback F.X F.π R ⊆ spanIn R {g} := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hW₁mod.1 R hR
    obtain ⟨g, hg⟩ := hPr R₀ hR₀
    obtain ⟨A, -, hRA, -⟩ := hv.pt hW₁var hR
    have hloc : IsLocalSubalgebra R := (hb.spec_iff.1 hRA).1
    have heq : pullback F.X F.π R = spanIn R {g} := by
      rw [hI.pull_at F.var hR₀ hloc hd, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]
    have hle : pullback F.X F.π R ⊆ R := RadiusTorsor.pullback_subset_of_forall hπR R
    have hgm : g ∈ pullback F.X F.π R := by rw [heq]; exact Submodule.subset_span rfl
    exact ⟨hle, hle, g, hgen R₀ hR₀ g hg, hle hgm, heq, heq.le⟩
  have hHX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r₀ := by
    refine radiusTorsorHypotheses_of_generator hI F (hm.self F).1 hXX ⟨⊤, hv.top F.var⟩ F.inv hr F.idl F.πinv (fun R hR => ?_)
    obtain ⟨g, hg⟩ := hPr R hR
    have hp := hI.pull_self F.var F.idl hR
    have hgm : g ∈ F.π R := by rw [hg]; exact Submodule.subset_span rfl
    exact ⟨hπR R hR, hp ▸ hπR R hR, g, hgen R hR g hg, hπR R hR hgm, hg, by rw [hp, hg]⟩
  have hH1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X J) (normalizedBlowup F.X J) (frameBoundaryIdeal F) unitIdeal r₀ :=
    radiusTorsorHypotheses_of_generator hI F hWmod hW₁W₁ ⟨_, hVo.1 hVne.some_mem⟩ (hW₁inv F.G F.inv hJinv) hr hpIdl hpInv hPW
  have hHV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ :=
    radiusTorsorHypotheses_of_generator hI F hWmod hVo hVne hVinv hr (isCoherentIdeal_mono hVo.1 hpIdl) (isHomogeneousIdeal_mono hVo.1 hpInv)
      (fun R hR => hPW R (hVo.1 hR))
  have setup : ∀ R₀ ∈ F.X, ∃ (A : Subalgebra Λ K) (n₁ n₂ : K) (S : Set K),
      IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ ∧ R₀ ∈ spec A ∧ S.Finite ∧ IsGeneratedOn A J S ∧ (∀ s ∈ S, IsHomogeneous F.G s) ∧
      (∀ s ∈ S, s ≠ 0) := by
    intro R₀ hR₀
    obtain ⟨A, n₁, n₂, hD, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F F.X F.X F.π unitIdeal r₀ hHX R₀ hR₀
    obtain ⟨S, hSf, hSg, hSh, hS0, -⟩ := hI.inv_fin hJi hJinv hD.1 hD.2.1 hD.2.2.1
    exact ⟨A, n₁, n₂, S, hD, hRA, hSf, hSg, hSh, hS0⟩
  have hX₂var : IsNormalVariety F₂.X := by
    rw [hX₂]; exact radiusTorsorIsVariety_of_krullDomainProperty (k := Λ) hb hgr hm hk hnf K j F F.X F.X F.π unitIdeal r₀ hHX K₂ T hTt hTK
  have htr := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk
  have trX : ∀ A n₁ n₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ → ∀ R' ∈ spec (radiusTorsorChart A n₁ n₂ r₀ T),
      comapBase (K := K) R' ∈ spec A := fun A n₁ n₂ hD R' hR' =>
    htr K j F F.X F.X F.π unitIdeal r₀ hHX K₂ T hTt hTK R' ⟨A, n₁, n₂, hD, hR'⟩ A n₁ n₂ hD hR'
  have trV : ∀ A n₁ n₂, IsRadiusTorsorChartData F.G V (frameBoundaryIdeal F) unitIdeal A n₁ n₂ → ∀ R' ∈ spec (radiusTorsorChart A n₁ n₂ r₀ T),
      comapBase (K := K) R' ∈ spec A := fun A n₁ n₂ hD R' hR' =>
    htr K j F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hHV K₂ T hTt hTK R' ⟨A, n₁, n₂, hD, hR'⟩ A n₁ n₂ hD hR'
  have blcD : ∀ (A : Subalgebra Λ K) n₁ n₂ (S : Set K), IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ → S.Finite →
      IsGeneratedOn A J S → (∀ s ∈ S, IsHomogeneous F.G s) → ∀ t ∈ S, t ≠ 0 →
      IsRadiusTorsorChartData F.G (normalizedBlowup F.X J) (frameBoundaryIdeal F) unitIdeal (normalizedBlowupChart A S t) n₁ n₂ := by
    intro A n₁ n₂ S hD hSf hSg hSh t ht ht0
    obtain ⟨hA, hAi, hAX, hn₁, hn₂, hd₁, hd₂, hgn⟩ := hD
    have hBc := hN.blc_chart (s := t) hA hSf
    have hspec : spec (normalizedBlowupChart A S t) ⊆ normalizedBlowup F.X J := fun R hR => ((hN.charts F.var hAX hSg).2 ⟨t, ht, ht0, hR⟩).1
    refine ⟨hBc.1, hBc.2 F.G hAi hSh (hSh t ht), hspec, ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t hn₁, ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t hn₂, hd₁,
      hd₂, fun R hR => ⟨ToricExtensionNormalizedBlowup.pullback_eq_spanIn_of_mem_normalizedBlowupChart hb hI F.var hAX (fun R hR => (hgn R hR).1) hR, ?_⟩⟩
    have hloc := (hb.spec_iff.1 hR).1
    obtain ⟨R₁, ⟨hR₁A, hd⟩, -⟩ := hb.centre hloc ((ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t).trans (RadiusTorsor.le_of_mem_spec hR))
    have hu : IsUnitIn R₁ n₂ := RadiusTorsor.isUnitIn_of_one_mem_spanIn (RadiusTorsor.le_of_mem_spec hR₁A hn₂)
      (by rw [← (hgn R₁ hR₁A).2]; exact R₁.one_mem)
    rw [spanIn_singleton_eq_of_isUnitIn (LaurentAdjoin.isUnitIn_of_le hd.1 hu)]; rfl
  have genC : ∀ (A : Subalgebra Λ K) n₁ n₂ (S : Set K), IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ → IsGeneratedOn A J S →
      IsGeneratedOn (radiusTorsorChart A n₁ n₂ r₀ T) (pullToExtension F.X J) (algebraMap K K₂ '' S) := by
    intro A n₁ n₂ S hD hSg
    refine ⟨?_, fun R'' hR'' => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩; exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A n₁ n₂ r₀ T ⟨f, hSg.1 hf, rfl⟩
    · have hRA := trX A n₁ n₂ hD R'' hR''
      have hRX := hD.2.2.1 hRA
      have hloc : IsLocalSubalgebra (comapBase (K := K) R'') := (hb.spec_iff.1 hRA).1
      exact ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRX (RadiusTorsor.dominates_refl _)
        (fun R₃ hR₃ hd₃ => hv.dom_eq F.var hR₃ hRX hloc hd₃ (RadiusTorsor.dominates_refl _)) (hSg.2 _ hRA)
  have specC : ∀ (A : Subalgebra Λ K) n₁ n₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ →
      spec (radiusTorsorChart A n₁ n₂ r₀ T) ⊆ F₂.X := by
    intro A n₁ n₂ hD R' hR'; rw [hX₂]; exact ⟨A, n₁, n₂, hD, hR'⟩
  have hDW : ∀ (A : Subalgebra Λ K) m₁ m₂, IsRadiusTorsorChartData F.G V (frameBoundaryIdeal F) unitIdeal A m₁ m₂ →
      IsRadiusTorsorChartData F.G (normalizedBlowup F.X J) (frameBoundaryIdeal F) unitIdeal A m₁ m₂ :=
    fun A m₁ m₂ hD => ⟨hD.1, hD.2.1, hD.2.2.1.trans hVo.1, hD.2.2.2⟩
  have heq : radiusTorsor F V r₀ T = preimageOver (normalizedBlowup F₂.X (pullToExtension F.X J)) V := by
    ext R'
    constructor
    · rintro ⟨A, m₁, m₂, hD, hR'⟩
      have hRA := trV A m₁ m₂ hD R' hR'
      have hRV : comapBase (K := K) R' ∈ V := hD.2.2.1 hRA
      refine ⟨?_, hRV⟩
      obtain ⟨R₀, hR₀, hd₀⟩ := hW₁mod.1 _ (hVo.1 hRV)
      obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hSf, hSg, hSh, hS0⟩ := setup R₀ hR₀
      obtain ⟨t, ht, ht0, hRB⟩ := (hN.charts F.var hD₀.2.2.1 hSg).1
        ⟨hVo.1 hRV, (RadiusTorsor.le_of_mem_spec hR₀A).trans hd₀.1⟩
      have hR'B := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH1 hTt hTK (hDW A m₁ m₂ hD)
        (blcD A₀ n₁ n₂ S hD₀ hSf hSg hSh t ht ht0) hR' hRB
      rw [← normalizedBlowupChart_radiusTorsorChart hb] at hR'B
      exact ((hN.charts hX₂var (specC A₀ n₁ n₂ hD₀) (genC A₀ n₁ n₂ S hD₀ hSg)).2
        ⟨_, ⟨t, ht, rfl⟩, (map_ne_zero _).2 ht0, hR'B⟩).1
    · rintro ⟨hR'n, hRV⟩
      obtain ⟨R₁', hR₁', -, -, -, -, -, -, hdom⟩ := id hR'n
      rw [hX₂] at hR₁'
      obtain ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ := hR₁'
      have hR₀ := trX A₁ p₁ p₂ hD₁ R₁' hR₁s
      obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hSf, hSg, hSh, hS0⟩ := setup _ (hD₁.2.2.1 hR₀)
      have hR₁C := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHX hTt hTK hD₁ hD₀ hR₁s hR₀A
      obtain ⟨s, ⟨t, ht, rfl⟩, -, hR'B⟩ := (hN.charts hX₂var (specC A₀ n₁ n₂ hD₀) (genC A₀ n₁ n₂ S hD₀ hSg)).1
        ⟨hR'n, (RadiusTorsor.le_of_mem_spec hR₁C).trans hdom.1⟩
      rw [normalizedBlowupChart_radiusTorsorChart hb] at hR'B
      obtain ⟨A, m₁, m₂, hD, hRA⟩ :=
        RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hHV _ hRV
      exact ⟨A, m₁, m₂, hD, LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH1 hTt hTK
        (blcD A₀ n₁ n₂ S hD₀ hSf hSg hSh t ht (hS0 t ht)) (hDW A m₁ m₂ hD) hR'B hRA⟩
  refine ⟨heq, fun R' h => by rw [heq] at h; exact h.1, fun R' hR' => ?_⟩
  obtain ⟨A, m₁, m₂, hD, hR'⟩ := hR'
  obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hHV
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  exact ⟨_, RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK, hR', fun R'' h => ⟨A, m₁, m₂, hD, h⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

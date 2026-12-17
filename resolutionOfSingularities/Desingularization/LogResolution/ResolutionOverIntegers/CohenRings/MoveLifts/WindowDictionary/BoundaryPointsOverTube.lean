import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NonUnitsUnderDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RestrictToBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem map_mem_spanIn_of_map_mem (φ : K →+* K') {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hR : ∀ r ∈ R₀, φ r ∈ R)
    {S : Set K} {T : Set K'} (hS : ∀ s ∈ S, φ s ∈ spanIn R T) : ∀ g ∈ spanIn R₀ S, φ g ∈ spanIn R T := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have e : φ a * φ y = (⟨φ a, hR a a.2⟩ : R) • φ y := by rw [Subalgebra.smul_def, smul_eq_mul]
      rw [e]; exact Submodule.smul_mem _ _ hy

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}

theorem mem_boundaryPoints_and_isCenter_of_liesOver_boundaryTube {F FV : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} (TD : TiltProductData Vp Λ kb red KV t j FV)
    (hX : FV.X = V) (hπ : FV.π = pullback F.X F.π) (hmod : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W)
    (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) :
    ∀ (P : UntiltPoint Vp Λ KV t) (Ph : UntiltPoint Vp Λ TD.Kh t) (w : LocalSeminorm Λ TD.Kh), IsImageUntiltPoint P Ph → Ph.LiesOver w →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube TD.T.F TD.T.F.X → P ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧ P.R ∈ V ∧
        ∃ (R' : Subalgebra Λ TD.Kh) (R₀ : Subalgebra Λ KV), w.IsCentredAt R' ∧ R' ∈ TD.T.F.X ∧ R₀ ∈ V ∧
          (1 : KV) ∉ pullback FV.X FV.π R₀ ∧ IsCenter P R₀ ∧ ∀ x ∈ R₀, TD.ι x ∈ R' := by
  intro P Ph w hq hw hwt
  obtain ⟨c1, -, -, c3, -, -, -, -, c8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cLP, -⟩ :=
    TD.clauses
  obtain ⟨W, ⟨Jm, ⟨hJmi, -, hJmc⟩, rfl⟩, hVW⟩ := hmod
  obtain ⟨wP, hwP⟩ := untiltPointHasSeminorm Λ t KV p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  obtain ⟨hwX, hπ1, R', ⟨hR', hb'⟩, hc'⟩ := hwt
  obtain ⟨-, hmem, -⟩ := id hq
  have dom1 : ∀ {R : Subalgebra Λ TD.Kh} {R₀ : Subalgebra Λ KV}, (∀ x ∈ R₀, TD.ι x ∈ R) →
      (∀ x ∈ nonUnitsIn R₀, TD.ι x ∈ nonUnitsIn R) → Dominates (comapBase R : Subalgebra Λ KV) R₀ := by
    intro R R₀ ha hb
    exact dominates_downK_iff.2 ⟨fun x hx => by rw [c1]; exact ha x hx, fun x hx => by rw [c1]; exact hb x hx⟩
  have hPR : P.R = comapBase w.R := by
    ext x; rw [mem_downK, hw.1]; exact hmem x
  have hPV : P.R ∈ V := by rw [hPR, ← hX]; exact comapBase_mem_of_isZariskiLocallyProduct cLP w.R hwX
  obtain ⟨R₀, h0, ha, hb⟩ := c3 w.R hwX
  have hd0 := dom1 ha hb
  have e8 := c8 w.R hwX R₀ h0 ha hb
  set G : Set KV := {f | ∃ R₃ ∈ F.X, Dominates (comapBase w.R : Subalgebra Λ KV) R₃ ∧ f ∈ F.π R₃} with hG
  have hGensMemR : ∀ f ∈ G, TD.ι f ∈ w.R := by
    rintro f ⟨R₃, hR₃, hd3, hf⟩
    rw [← c1, ← mem_downK]; exact hd3.1 (apply_subset_of_isCoherentIdeal F.var F.idl hR₃ hf)
  have h1 : (1 : TD.Kh) ∈ spanIn w.R (TD.ι '' G) := by
    have h1' : (1 : TD.Kh) ∈ pullback TD.T.F.X TD.T.F.π w.R := by
      rw [hI.pull_self TD.T.F.var TD.T.F.idl hwX]; exact hπ1
    rw [e8] at h1'
    refine map_mem_spanIn_of_map_mem (k := Λ) (RingHom.id TD.Kh) (R₀ := w.R) (fun r hr => hr) ?_ 1 h1'
    rintro _ ⟨g, hg, rfl⟩
    rw [hX, hπ] at hg
    refine map_mem_spanIn_of_map_mem (k := Λ) TD.ι.toRingHom (R₀ := R₀) (fun r hr => by show TD.ι r ∈ w.R; exact ha r hr)
      ?_ g hg
    rintro g' ⟨R₂, hR₂, hd2, hg'⟩
    refine map_mem_spanIn_of_map_mem (k := Λ) TD.ι.toRingHom (R₀ := R₂)
      (fun r hr => by show TD.ι r ∈ w.R; exact ha r (hd2.1 hr)) ?_ g' hg'
    rintro f ⟨R₃, hR₃, hd3, hf⟩
    exact Submodule.subset_span ⟨f, ⟨R₃, hR₃, dominates_trans (dominates_trans hd0 hd2) hd3, hf⟩, rfl⟩
  obtain ⟨_, ⟨f, ⟨R₃, hR₃, hd3, hf⟩, rfl⟩, hfU⟩ :=
    exists_isUnitIn_of_one_mem_spanIn (hPt.loc w) (by rintro _ ⟨f, hf, rfl⟩; exact hGensMemR f hf) h1
  have hfUP : IsUnitIn P.R f := by
    rw [hPR, isUnitIn_downK_iff, c1]; exact hfU
  have hd3P : Dominates P.R R₃ := by rw [hPR]; exact hd3
  have hLocalSubalgebra : IsLocalSubalgebra P.R := by rw [← hwP.1]; exact hPt.loc wP
  have hPX : P.R ∈ F.X := mem_space_of_mem_normalizedBlowup_of_isUnitIn hB hVa F hJmi hJmc (hVW.1 hPV) hLocalSubalgebra hR₃ hf hd3P hfUP
  have h1P : (1 : KV) ∈ F.π P.R := by
    rw [← hI.pull_self F.var F.idl hPX]
    have hfp : f ∈ pullback F.X F.π P.R := Submodule.subset_span ⟨R₃, hR₃, hd3P, hf⟩
    have : (1 : KV) = (⟨f⁻¹, hfUP.2.2⟩ : P.R) • f := by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hfUP.2.1).symm
    rw [this]; exact Submodule.smul_mem _ _ hfp
  obtain ⟨R₀', h0', ha', hb0'⟩ := c3 R' hR'
  have hd0' := dom1 ha' hb0'
  have hcP : wP.IsCentredAt R₀' := NormDescentAlongLocallyProductMap.isCentredAt_of_dominates_comapBase hq hwP hw hc' hd0'
  have hR₀'V : R₀' ∈ V := hX ▸ h0'
  have hcU : IsCenter P R₀' := (isCenter_iff_center_of_liesOver hwP R₀').2 hcP
  obtain ⟨R₁', hR₁', -, -, -, -, -, -, hd1'⟩ := hVW.1 hR₀'V
  have hc1 : wP.IsCentredAt R₁' := by
    refine ⟨hd1'.1.trans hcP.1, fun g hg => ⟨(hcP.2 g (hd1'.1 hg)).1, ?_⟩⟩
    constructor
    · intro hlt hU
      exact ((hcP.2 g (hd1'.1 hg)).2.1 hlt) ⟨hd1'.1 hg, hU.2.1, hd1'.1 hU.2.2⟩
    · intro hnU
      exact (hcP.2 g (hd1'.1 hg)).2.2 (hd1'.2 ⟨hg, hnU⟩).2
  obtain ⟨A₁, hA₁, hR₁A, hA₁X⟩ := (isOpenSubspace_self F.var).2 R₁' hR₁'
  obtain ⟨S, hSf, hSA, ⟨g0, hg0, -⟩, hSπ⟩ := F.idl A₁ hA₁ hA₁X
  have hSR : S ⊆ R₁' := fun x hx => le_of_mem_spec hR₁A (hSA hx)
  obtain ⟨⟨g, hgS, hgv⟩, -⟩ := hPt.norm F.var hR₁' hc1 hSf ⟨g0, hg0⟩ hSR (hSπ R₁' hR₁A)
  have hZ : ¬ IsUnitIn R₀' g := by
    intro hU
    apply hb'
    have hgπ : g ∈ F.π R₁' := by rw [hSπ R₁' hR₁A]; exact Submodule.subset_span hgS
    have hgp : g ∈ pullback FV.X FV.π R₀' := by
      rw [hX, hπ]
      exact Submodule.subset_span ⟨R₀', hR₀'V, ⟨le_rfl, le_rfl⟩, Submodule.subset_span ⟨R₁', hR₁', hd1', hgπ⟩⟩
    have hιg : TD.ι g ∈ pullback TD.T.F.X TD.T.F.π R' := by
      rw [c8 R' hR' R₀' h0' ha' hb0']; exact Submodule.subset_span ⟨g, hgp, rfl⟩
    have hιU : IsUnitIn R' (TD.ι g) := by
      rw [← c1]; exact isUnitIn_downK_iff.1 ⟨hd0'.1 hU.1, hU.2.1, hd0'.1 hU.2.2⟩
    have e1 : (1 : TD.Kh) = (⟨(TD.ι g)⁻¹, hιU.2.2⟩ : R') • TD.ι g := by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hιU.2.1).symm
    rw [e1]; exact Submodule.smul_mem _ _ hιg
  have hlt : untiltIdealNorm F.X F.π P < 1 := by
    rw [untiltIdealNorm_eq_idealNorm_of_liesOver hwP, hgv]
    exact (hcP.2 g (hd1'.1 (hSR hgS))).2.2 hZ
  refine ⟨⟨⟨hPX, h1P, ⟨R₀', hR₀'V, hcU⟩, hlt⟩, hlt⟩, hPV, R', R₀', hc', hR', hR₀'V, fun h1 => ?_, hcU, ha'⟩
  apply hb'
  rw [c8 R' hR' R₀' h0' ha' hb0']
  exact Submodule.subset_span ⟨1, h1, map_one _⟩

theorem mem_boundaryPoints_of_liesOver_boundaryTube {F FV : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} (TD : TiltProductData Vp Λ kb red KV t j FV)
    (hX : FV.X = V) (hπ : FV.π = pullback F.X F.π) (hmod : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W)
    (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) :
    ∀ (P : UntiltPoint Vp Λ KV t) (Ph : UntiltPoint Vp Λ TD.Kh t) (w : LocalSeminorm Λ TD.Kh), IsImageUntiltPoint P Ph → Ph.LiesOver w →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube TD.T.F TD.T.F.X → P ∈ boundaryPoints (Vp := Vp) (t := t) F V :=
  fun P Ph w hq hw hwt => (mem_boundaryPoints_and_isCenter_of_liesOver_boundaryTube TD hX hπ hmod hB hVa hI hPt P Ph w hq hw hwt).1

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

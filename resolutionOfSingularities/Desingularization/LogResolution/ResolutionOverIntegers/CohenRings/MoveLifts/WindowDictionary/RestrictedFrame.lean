import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousIdealDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem mem_downK {R : Subalgebra k K'} {x : K} : x ∈ (comapBase R : Subalgebra k K) ↔ algebraMap K K' x ∈ R := by
  simp [comapBase, Subalgebra.mem_comap]

theorem isUnitIn_downK_iff {R : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R : Subalgebra k K) x ↔ IsUnitIn R (algebraMap K K' x) := by
  unfold IsUnitIn
  rw [mem_downK, mem_downK, map_inv₀, map_ne_zero]

theorem dominates_downK_iff {R : Subalgebra k K'} {R₀ : Subalgebra k K} :
    Dominates (comapBase R : Subalgebra k K) R₀ ↔
      (∀ x ∈ R₀, algebraMap K K' x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, algebraMap K K' x ∈ nonUnitsIn R := by
  unfold Dominates nonUnitsIn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => mem_downK.1 (h1 hx), fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := h2 hx
    exact ⟨mem_downK.1 hx1, fun hU => hx2 (isUnitIn_downK_iff.2 hU)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => mem_downK.2 (h1 x hx), fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := h2 x hx
    exact ⟨mem_downK.2 hx1, fun hU => hx2 (isUnitIn_downK_iff.1 hU)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem tiltData_descentConditions (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) :
    IsSurjectiveOnLocalRings yy.FV.X yy.tiltData.T.F.X ∧
    (∀ R' ∈ yy.tiltData.T.F.X, pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R' = pullToExtension yy.FV.X (pullback yy.FV.X yy.FV.π) R') ∧
    {R' | R' ∈ yy.tiltData.T.F.X ∧ ∃ R ∈ V, Dominates (comapBase R' : Subalgebra Λ KV) R} = yy.tiltData.T.F.X ∧
    IsOpenSubspace V yy.FV.X ∧ yy.FV.G.IsCoveredByHomogeneousCharts V ∧ IsZariskiLocallyProduct yy.FV.X yy.tiltData.T.F.X ∧ HasGenericFibers yy.FV.X yy.tiltData.T.F.X ∧
    ∃ φ : (Fin j → ℤ) →+ (Fin (j + yy.tiltData.r) → ℤ), Function.Injective φ ∧
      ∀ (l : Fin j → ℤ) (x : KV), x ∈ yy.FV.G.pc l → algebraMap KV yy.tiltData.Kh x ∈ yy.tiltData.T.F.G.pc (φ l) := by
  obtain ⟨c1, -, -, c3, c4, -, -, -, c8, c9, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cLP, cGF,
    ⟨φ, hφi, hφ⟩, -⟩ := yy.tiltData.clauses
  have d1 : ∀ {R : Subalgebra Λ yy.tiltData.Kh} {R₀ : Subalgebra Λ KV}, (∀ x ∈ R₀, yy.tiltData.ι x ∈ R) →
      (∀ x ∈ nonUnitsIn R₀, yy.tiltData.ι x ∈ nonUnitsIn R) → Dominates (comapBase R : Subalgebra Λ KV) R₀ := by
    intro R R₀ ha hb
    exact dominates_downK_iff.2 ⟨fun x hx => by rw [c1]; exact ha x hx, fun x hx => by rw [c1]; exact hb x hx⟩
  have d2 : ∀ {R : Subalgebra Λ yy.tiltData.Kh} {R₀ : Subalgebra Λ KV}, Dominates (comapBase R : Subalgebra Λ KV) R₀ →
      (∀ x ∈ R₀, yy.tiltData.ι x ∈ R) ∧ (∀ x ∈ nonUnitsIn R₀, yy.tiltData.ι x ∈ nonUnitsIn R) := by
    intro R R₀ h
    obtain ⟨ha, hb⟩ := dominates_downK_iff.1 h
    exact ⟨fun x hx => by rw [← c1]; exact ha x hx, fun x hx => by rw [← c1]; exact hb x hx⟩
  have hOnto : IsSurjectiveOnLocalRings yy.FV.X yy.tiltData.T.F.X := by
    refine ⟨fun R' hR' => ?_, fun R₀ h0 => ?_⟩
    · obtain ⟨R₀, h0, ha, hb⟩ := c3 R' hR'
      exact ⟨R₀, h0, d1 ha hb⟩
    · obtain ⟨R, hR, ha, hb⟩ := c4 R₀ h0
      exact ⟨R, hR, d1 ha hb⟩
  refine ⟨hOnto, fun R' hR' => ?_, ?_, ?_, ?_, cLP, cGF, φ, hφi, fun l x hx => by rw [c1, hφ]; exact c9 l x hx⟩
  · obtain ⟨R₀, h0, ha, hb⟩ := c3 R' hR'
    have e0 := c8 R' hR' R₀ h0 ha hb
    apply Set.Subset.antisymm
    · rw [e0]
      intro y hy
      refine Submodule.span_mono ?_ hy
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, ⟨R₀, h0, d1 ha hb, hf⟩, c1 f⟩
    · intro y hy
      have H : (algebraMap KV yy.tiltData.Kh) '' {f | ∃ R ∈ yy.FV.X, Dominates (comapBase R' : Subalgebra Λ KV) R ∧
          f ∈ pullback yy.FV.X yy.FV.π R} ⊆ (Submodule.span R' (yy.tiltData.ι '' pullback yy.FV.X yy.FV.π R₀) : Set yy.tiltData.Kh) := by
        rintro _ ⟨f, ⟨R₁, h1, hd, hf⟩, rfl⟩
        obtain ⟨ha1, hb1⟩ := d2 hd
        have e1 := c8 R' hR' R₁ h1 ha1 hb1
        show _ ∈ spanIn R' (yy.tiltData.ι '' pullback yy.FV.X yy.FV.π R₀)
        rw [← e0, e1, c1]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
      have := (Submodule.span_le.2 H) hy
      rw [e0]
      exact this
  · ext R'
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨R₀, h0, hd⟩ := hOnto.1 R' h
    exact ⟨R₀, yy.FV_X ▸ h0, hd⟩
  · have := ExistsDescentOfBallConstTiltIdeal.isOpenSubspace_self yy.FV.var
    rw [yy.FV_X] at this ⊢
    exact this
  · have := yy.FV.inv
    rw [yy.FV_X] at this
    exact this

theorem boundaryContainsParameters_restrictedFrame (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (hmod : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (hsc : BoundaryContainsParameters F t) :
    BoundaryContainsParameters yy.FV t := by
  intro R hR i
  obtain ⟨W, ⟨Jm, -, rfl⟩, hVW⟩ := hmod
  rw [yy.FV_X] at hR
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hVW.1 hR
  rw [yy.FV_π]
  exact Submodule.subset_span ⟨R₁, hR₁, hd, hsc R₁ hR₁ i⟩

theorem isCosupportedIn_boundaryIdeal_of_restrictedFrame (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) {J : IdealSheaf Λ KV}
    (h : IsCosupportedIn V J (pullback yy.FV.X yy.FV.π)) : IsCosupportedIn V J (pullback F.X F.π) := by
  intro R hR f hf
  apply h R hR
  rw [yy.FV_X, yy.FV_π]
  exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, le_rfl⟩, hf⟩

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TiltPointComap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued untiltNorm UntiltRing UntiltField)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

section
variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] {jj : ℕ}

theorem pullback_subset_spanIn (Fb : EquivariantBoundaryVariety kb Kb jj) (g : Kb) (h7 : ∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {g})
    (R'' : Subalgebra kb Kb) : pullback Fb.X Fb.π R'' ⊆ spanIn R'' {g} := by
  intro x hx
  change x ∈ Submodule.span R'' _ at hx
  have hsub : {f | ∃ R ∈ Fb.X, Dominates R'' R ∧ f ∈ Fb.π R} ⊆ (Submodule.span R'' {g} : Set Kb) := by
    rintro f ⟨R₀, hR₀, hd, hf⟩
    have h1 : f ∈ pullback Fb.X Fb.π R₀ := Submodule.subset_span ⟨R₀, hR₀, dominates_refl R₀, hf⟩
    rw [h7 R₀ hR₀] at h1
    exact spanIn_subset_of_le hd.1 _ h1
  exact (Submodule.span_le.2 hsub) hx

theorem mem_pullback_of_dominates (Fb : EquivariantBoundaryVariety kb Kb jj) (g : Kb) (h7 : ∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {g})
    {R'' R₀ : Subalgebra kb Kb} (hR₀ : R₀ ∈ Fb.X) (hd : Dominates R'' R₀) : g ∈ pullback Fb.X Fb.π R'' := by
  apply pullback_pullback_subset Fb.X Fb.X Fb.π R''
  refine Submodule.subset_span ⟨R₀, hR₀, hd, ?_⟩
  rw [h7 R₀ hR₀]
  exact Submodule.subset_span (Set.mem_singleton g)

theorem pullback_subset (Fb : EquivariantBoundaryVariety kb Kb jj) (R : Subalgebra kb Kb) : pullback Fb.X Fb.π R ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨R₁, hR₁, hd, hy⟩ := hy
    exact hd.1 (idealSheaf_subset Fb.var Fb.idl hR₁ hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

end

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {jj jY : ℕ}

theorem isU_of_one_mem_boundaryIdeal (Fb : EquivariantBoundaryVariety kb Kb jj) (F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb K jY) (ib : Kb →ₐ[kb] K)
    (hπ : ∀ R' ∈ F.X, F.π R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (ib '' pullback Fb.X Fb.π (R'.comap ib)))
    (g : Kb) (h7 : ∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {g}) {R : Subalgebra kb K} (hR : R ∈ F.X)
    (h1 : (1 : K) ∈ F.π R) (hg : ib g ∈ R) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (ib g) := by
  rw [hπ R hR] at h1
  have hsub : ib '' pullback Fb.X Fb.π (R.comap ib) ⊆ (Submodule.span R {ib g} : Set K) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := pullback_subset_spanIn Fb g h7 (R.comap ib) hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    refine Submodule.mem_span_singleton.2 ⟨⟨ib r, r.2⟩, ?_⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
  have h1' : (1 : K) ∈ Submodule.span R {ib g} := (Submodule.span_le.2 hsub) h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1'
  have e : (a : K) * ib g = 1 := by rw [← ha]; rfl
  have hg0 : ib g ≠ 0 := fun h => by rw [h, mul_zero] at e; exact zero_ne_one e
  refine ⟨hg, hg0, ?_⟩
  rw [show (ib g)⁻¹ = (a : K) from (eq_inv_of_mul_eq_one_left e).symm]
  exact a.2

theorem not_isU_of_one_not_mem_pullback (Fb : EquivariantBoundaryVariety kb Kb jj) (F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb K jY) (ib : Kb →ₐ[kb] K)
    (hπ : ∀ R' ∈ F.X, F.π R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (ib '' pullback Fb.X Fb.π (R'.comap ib)))
    (g : Kb) (h7 : ∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {g}) {R : Subalgebra kb K} (hR : R ∈ F.X)
    (hb : (1 : K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback F.X F.π R) : ib g ∈ R ∧ ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (ib g) := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := F.var
  have hR2 := hR
  rw [e] at hR2
  obtain ⟨A₀, hA₀, hRA⟩ := Set.mem_iUnion₂.1 hR2
  obtain ⟨S, -, -, ⟨f₀, hf₀S, hf₀⟩, eS⟩ := F.idl A₀ (hc A₀ hA₀) (by rw [e]; exact Set.subset_biUnion_of_mem hA₀)
  have hf₀π : f₀ ∈ F.π R := by rw [eS R hRA]; exact Submodule.subset_span hf₀S
  rw [hπ R hR] at hf₀π
  have hex : ∃ y ∈ pullback Fb.X Fb.π (R.comap ib), y ≠ 0 := by
    by_contra hno
    push Not at hno
    have : Submodule.span R (ib '' pullback Fb.X Fb.π (R.comap ib)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨y, hy, rfl⟩
      rw [hno y hy, map_zero]
    have h0 : f₀ ∈ (⊥ : Submodule R K) := by rw [← this]; exact hf₀π
    exact hf₀ ((Submodule.mem_bot R).1 h0)
  obtain ⟨y, hy, hy0⟩ := hex
  have hex2 : ∃ f ∈ {f | ∃ R₀ ∈ Fb.X, Dominates (R.comap ib) R₀ ∧ f ∈ Fb.π R₀}, f ≠ 0 := by
    by_contra hno
    push Not at hno
    have : Submodule.span (R.comap ib) {f | ∃ R₀ ∈ Fb.X, Dominates (R.comap ib) R₀ ∧ f ∈ Fb.π R₀} = ⊥ :=
      Submodule.span_eq_bot.2 hno
    have h0 : y ∈ (⊥ : Submodule (R.comap ib) Kb) := by rw [← this]; exact hy
    exact hy0 ((Submodule.mem_bot _).1 h0)
  obtain ⟨-, ⟨R₀, hR₀, hd, -⟩, -⟩ := hex2
  have hgp : g ∈ pullback Fb.X Fb.π (R.comap ib) := mem_pullback_of_dominates Fb g h7 hR₀ hd
  have hgR : ib g ∈ R := pullback_subset Fb _ hgp
  have hgπ : ib g ∈ F.π R := by
    rw [hπ R hR]; exact Submodule.subset_span ⟨g, hgp, rfl⟩
  refine ⟨hgR, fun hu => hb ?_⟩
  have h1 : (1 : K) ∈ F.π R := by
    rw [hπ R hR] at hgπ ⊢
    have := Submodule.smul_mem (Submodule.span R (ib '' pullback Fb.X Fb.π (R.comap ib)))
      (⟨(ib g)⁻¹, hu.2.2⟩ : R) hgπ
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this
  exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, h1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder

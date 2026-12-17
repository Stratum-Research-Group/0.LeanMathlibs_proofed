import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousSupremumOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace BallSupremumNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_mono_subalgebra {R R' : Subalgebra k K} (h : R' ≤ R) (S : Set K) : spanIn R' S ⊆ spanIn R S := by
  intro x hx
  have hx' : x ∈ Submodule.span R' S := hx
  show x ∈ Submodule.span R S
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R S).add_mem ha hb
  | smul r a _ ha =>
    have e : (r • a : K) = (⟨(r : K), h r.2⟩ : R) • a := rfl
    rw [e]
    exact (Submodule.span R S).smul_mem _ ha

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ spanIn R B) : spanIn R A ⊆ spanIn R B :=
  SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h)

theorem dominates_trans {R1 R2 R3 : Subalgebra k K} (h12 : Dominates R1 R2) (h23 : Dominates R2 R3) :
    Dominates R1 R3 := ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem pullback_pullback_subset (V X : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) :
    pullback V (pullback X π) R ⊆ pullback X π R := by
  unfold pullback
  apply spanIn_subset_of_subset
  rintro _ ⟨R'', -, hd, hf⟩
  have h1 : spanIn R'' {g | ∃ R0 ∈ X, Dominates R'' R0 ∧ g ∈ π R0} ⊆
      spanIn R'' {g | ∃ R0 ∈ X, Dominates R R0 ∧ g ∈ π R0} :=
    SetLike.coe_subset_coe.mpr
      (Submodule.span_mono fun g ⟨R0, h0, hd0, hg⟩ => ⟨R0, h0, dominates_trans hd hd0, hg⟩)
  exact spanIn_mono_subalgebra hd.1 _ (h1 hf)

theorem subset_pullback_pullback_of_mem {V X : PointSpace k K} {π : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ V) :
    pullback X π R ⊆ pullback V (pullback X π) R := fun _ hf =>
  Submodule.subset_span ⟨R, hR, dominates_refl R, hf⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem localSeminorm_apply_zero (w : LocalSeminorm k K) : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem mem_and_toFun_eq_zero_of_mem_spanIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {S : Set K} (hS : S ⊆ R)
    (h0 : ∀ t ∈ S, w.v t = 0) {x : K} (hx : x ∈ spanIn R S) : x ∈ R ∧ w.v x = 0 := by
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact ⟨hS hy, h0 y hy⟩
  | zero => exact ⟨zero_mem _, localSeminorm_apply_zero w⟩
  | add a b _ _ ha hb =>
    refine ⟨add_mem ha.1 hb.1, le_antisymm ?_ (w.nonneg _)⟩
    have := w.add a (hc.1 ha.1) b (hc.1 hb.1)
    rw [ha.2, hb.2, max_self] at this
    exact this
  | smul r a _ ha =>
    have e : (r • a : K) = (r : K) * a := rfl
    rw [e]
    refine ⟨mul_mem r.2 ha.1, ?_⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 ha.1), ha.2, mul_zero]

theorem iSup_toFun_pos_of_boundaryIdeal_subset_radicalIn (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hVar : VarietyProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K}
    (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) {w : LocalSeminorm k K} (hw : w ∈ F.tube V) {R : Subalgebra k K} (hR : R ∈ V)
    (hc : w.IsCentredAt R) {T' : Finset K} (hT : ∀ f ∈ T', f ∈ R)
    (hcos : pullback F.X F.π R ⊆ radicalIn R (spanIn R (T' : Set K))) : 0 < ⨆ f ∈ T', w.v f := by
  have hvar := hM.var hW
  have hQ := hvar.2.2.2.1
  have hIdlV : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  have hCosV : IsCosupportedIn V (pullback F.X F.π) (pullback F.X F.π) := fun R hR => hQ.2.2 R (hVW.1 hR)
  have hpos := hM.pos hW hVW hIdlV hCosV hw
  have hVv : IsNormalVariety V := hVar.openVar K V W hvar.1 hVW ⟨R, hR⟩
  obtain ⟨R', hR', hc', g, hg, hgpos⟩ : ∃ R' ∈ V, w.IsCentredAt R' ∧ ∃ g ∈ pullback F.X F.π R', 0 < w.v g := by
    by_contra hne
    push_neg at hne
    have : idealNorm V (pullback F.X F.π) w ≤ 0 := Real.sSup_nonpos (by
      rintro t ⟨R', hR', hc', g, hg, rfl⟩
      exact hne R' hR' hc' g hg)
    linarith
  obtain rfl : R' = R := hPt.cen_uniq hVv hR' hR hc' hc
  obtain ⟨hgR, n, hn⟩ := hcos hg
  obtain ⟨t, ht, htpos⟩ : ∃ t ∈ T', 0 < w.v t := by
    by_contra hne
    push_neg at hne
    have h0 : ∀ t ∈ (T' : Set K), w.v t = 0 := fun t ht => le_antisymm (hne t ht) (w.nonneg t)
    have := (mem_and_toFun_eq_zero_of_mem_spanIn hc' (fun f hf => hT f hf) h0 (spanIn_subset_of_subset subset_rfl hn)).2
    rw [BoundaryComponentGluing.toFun_pow w (hc'.1 hgR) n] at this
    exact (pow_pos hgpos n).ne' this
  have hb : BddAbove (Set.range fun f => ⨆ (_ : f ∈ T'), w.v f) :=
    ⟨1, by
      rintro _ ⟨f, rfl⟩
      exact Real.iSup_le (fun hf => (hc'.2 f (hT f hf)).1) zero_le_one⟩
  calc (0 : ℝ) < w.v t := htpos
    _ = ⨆ (_ : t ∈ T'), w.v t := (ciSup_pos (f := fun _ => w.v t) ht).symm
    _ ≤ ⨆ f ∈ T', w.v f := le_ciSup hb t

end

end BallSupremumNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedDoubleChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace BoundaryParameters

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma boundaryContainsParameters_of_isOpenSubspace {j m : ℕ} (F : EquivariantBoundaryVariety Λ K j) (t : Fin m → Λ) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (W V : PointSpace Λ K)
    (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (FV : EquivariantBoundaryVariety Λ K j) (hX : FV.X = V) (hπ : FV.π = pullback F.X F.π) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t := by
  intro R hR i
  rw [hX] at hR
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hVW.1 hR
  rw [hπ]
  exact Submodule.subset_span ⟨R₀, hR₀, hd, hsc R₀ hR₀ i⟩

end BoundaryParameters

namespace Domination

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma dominates_refl (R : Subalgebra Λ K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

lemma dominates_trans {R R₁ R₀ : Subalgebra Λ K} (h : Dominates R R₁) (h' : Dominates R₁ R₀) : Dominates R R₀ :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

lemma spanIn_subset_spanIn_of_le {R₁ R : Subalgebra Λ K} (hle : R₁ ≤ R) (S : Set K) :
    spanIn R₁ S ⊆ spanIn R S := by
  intro x hx
  unfold spanIn at hx ⊢
  simp only [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : r • a = (⟨(r : K), hle r.2⟩ : R) • a := rfl
    rw [this]
    exact Submodule.smul_mem _ _ ha

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra Λ K} {S T : Set K} (h : T ⊆ spanIn R S) : spanIn R T ⊆ spanIn R S := by
  unfold spanIn at h ⊢
  exact Submodule.span_le.mpr h

lemma pullback_pullback_of_mem (X V : PointSpace Λ K) (π : IdealSheaf Λ K) {R : Subalgebra Λ K} (hR : R ∈ V) :
    pullback V (pullback X π) R = pullback X π R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro f ⟨R₁, -, hd, hf⟩
    refine spanIn_subset_spanIn_of_le hd.1 _ ?_
    have hsub : {g | ∃ R₀ ∈ X, Dominates R₁ R₀ ∧ g ∈ π R₀} ⊆ {g | ∃ R₀ ∈ X, Dominates R R₀ ∧ g ∈ π R₀} :=
      fun g ⟨R₀, h0, hd0, hg⟩ => ⟨R₀, h0, dominates_trans hd hd0, hg⟩
    unfold pullback at hf
    unfold spanIn at hf ⊢
    exact Submodule.span_mono hsub hf
  · intro f hf
    exact Submodule.subset_span ⟨R, hR, dominates_refl R, hf⟩

lemma isStrictNormalCrossingsPrincipal_congr {π π' : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : π R = π' R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at hs ⊢
  rw [← h]
  exact hs

lemma isBoundaryConnected_of_isBoundaryNonemptyConnected {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (FV : EquivariantBoundaryVariety Λ K j) (hX : FV.X = V)
    (hπ : FV.π = pullback F.X F.π) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected F V) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsBoundaryConnected FV := by
  have key : ∀ R ∈ FV.X, pullback FV.X FV.π R = pullback F.X F.π R := by
    intro R hR
    rw [hπ, hX]
    exact pullback_pullback_of_mem F.X V F.π (hX ▸ hR)
  have hset : {R | R ∈ FV.X ∧ (1 : K) ∉ pullback FV.X FV.π R} = {R | R ∈ V ∧ (1 : K) ∉ pullback F.X F.π R} := by
    ext R
    constructor
    · rintro ⟨hR, h1⟩
      exact ⟨hX ▸ hR, by rwa [key R hR] at h1⟩
    · rintro ⟨hR, h1⟩
      have hR' : R ∈ FV.X := hX ▸ hR
      exact ⟨hR', by rwa [key R hR']⟩
  intro A B h1 h2 h3 h4
  rw [hset]
  refine hc.2 A B ?_ h2 ?_ ?_
  · intro R hR hb
    have hR' : R ∈ FV.X := hX ▸ hR
    exact h1 R hR' (by rwa [key R hR'])
  · intro R hRA R' hR' hb hle
    have hR'' : R' ∈ FV.X := hX ▸ hR'
    exact h3 R hRA R' hR'' (by rwa [key R' hR'']) hle
  · intro R hRB R' hR' hb hle
    have hR'' : R' ∈ FV.X := hX ▸ hR'
    exact h4 R hRB R' hR'' (by rwa [key R' hR'']) hle

end Domination

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

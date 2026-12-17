import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WeightCoaction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace WeightGradingCoaction

open MvPolynomial DirectSum AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension

def colon {R : Type*} [CommRing R] (I J : Ideal R) : Ideal R where
  carrier := {s | ∀ G ∈ J, s * G ∈ I}
  add_mem' {a b} ha hb G hG := by rw [add_mul]; exact I.add_mem (ha G hG) (hb G hG)
  zero_mem' G _ := by rw [zero_mul]; exact I.zero_mem
  smul_mem' c s hs G hG := by rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left c (hs G hG)

theorem mem_colon_iff {R : Type*} [CommRing R] {I J : Ideal R} {s : R} : s ∈ colon I J ↔ ∀ G ∈ J, s * G ∈ I :=
  Iff.rfl

variable {κ : Type*} [CommRing κ] {σ : Type*} {M : Type*} [AddCommGroup M] [DecidableEq M] (w : σ → M)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem coe_decompose_weightedHomogeneousSubmodule (G : MvPolynomial σ κ) (m : M) :
    (decompose (weightedHomogeneousSubmodule κ w) G m : MvPolynomial σ κ) = weightedHomogeneousComponent w m G :=
  weightedDecomposition.decompose'_apply κ w G m

theorem isHomogeneous_iff_weightedHomogeneousComponent_mem (I : Ideal (MvPolynomial σ κ)) :
    I.IsHomogeneous (weightedHomogeneousSubmodule κ w) ↔
      ∀ G ∈ I, ∀ l, weightedHomogeneousComponent w l G ∈ I := by
  constructor
  · intro h G hG l; rw [← coe_decompose_weightedHomogeneousSubmodule]; exact h l hG
  · intro h l G hG; rw [coe_decompose_weightedHomogeneousSubmodule]; exact h G hG l

theorem sum_weightedHomogeneousComponent_image_weight (G : MvPolynomial σ κ) :
    ∑ m ∈ Finset.image (Finsupp.weight w) G.support, weightedHomogeneousComponent w m G = G := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent w G]
  rw [finsum_eq_sum_of_support_subset]
  intro m hm
  by_contra h
  exact hm (weightedHomogeneousComponent_eq_zero_of_notMem w G m h)

theorem weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous {g : MvPolynomial σ κ} {e : M} (hg : IsWeightedHomogeneous w g e)
    (h : MvPolynomial σ κ) (j : M) :
    weightedHomogeneousComponent w (j + e) (h * g) = weightedHomogeneousComponent w j h * g := by
  rw [← coe_decompose_weightedHomogeneousSubmodule, ← coe_decompose_weightedHomogeneousSubmodule]
  exact coe_decompose_mul_add_of_right_mem (𝒜 := weightedHomogeneousSubmodule κ w)
    ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hg)

theorem isHomogeneous_span_of_isWeightedHomogeneous {s : Set (MvPolynomial σ κ)} (hs : ∀ g ∈ s, ∃ l, IsWeightedHomogeneous w g l) :
    (Ideal.span s).IsHomogeneous (weightedHomogeneousSubmodule κ w) :=
  Ideal.homogeneous_span _ s fun g hg => by
    obtain ⟨l, hl⟩ := hs g hg
    exact ⟨l, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr hl⟩

theorem isHomogeneous_spanRange {K : ℕ} (S : Fin K → MvPolynomial σ κ) (hS : ∀ i, ∃ l, IsWeightedHomogeneous w (S i) l) :
    (FlatToricModelOfRegularQuotient.spanRange S).IsHomogeneous (weightedHomogeneousSubmodule κ w) :=
  isHomogeneous_span_of_isWeightedHomogeneous w (by rintro _ ⟨i, rfl⟩; exact hS i)

theorem eq_span_isWeightedHomogeneous_of_isHomogeneous {J : Ideal (MvPolynomial σ κ)} (hJ : J.IsHomogeneous (weightedHomogeneousSubmodule κ w)) :
    J = Ideal.span {g | g ∈ J ∧ ∃ l, IsWeightedHomogeneous w g l} := by
  apply le_antisymm
  · intro G hG
    rw [← sum_weightedHomogeneousComponent_image_weight w G]
    exact Ideal.sum_mem _ fun m _ => Ideal.subset_span
      ⟨(isHomogeneous_iff_weightedHomogeneousComponent_mem w J).mp hJ G hG m, m, weightedHomogeneousComponent_isWeightedHomogeneous m G⟩
  · exact Ideal.span_le.mpr fun g hg => hg.1

theorem isHomogeneous_ker_of_comp_eq {T : Type*} [CommRing T] {ρ : T →+* AddMonoidAlgebra T M} {ψ : MvPolynomial σ κ →+* T}
    (he : (mapCoeffRingHom ψ).comp (weightCoaction w) = ρ.comp ψ) : (RingHom.ker ψ).IsHomogeneous (weightedHomogeneousSubmodule κ w) := by
  rw [isHomogeneous_iff_weightedHomogeneousComponent_mem]
  intro G hG l
  rw [RingHom.mem_ker] at hG ⊢
  rw [map_weightedHomogeneousComponent_eq_coeff he, hG, map_zero]
  rfl

theorem isHomogeneous_colon {I J : Ideal (MvPolynomial σ κ)} (hI : I.IsHomogeneous (weightedHomogeneousSubmodule κ w))
    (hJ : J.IsHomogeneous (weightedHomogeneousSubmodule κ w)) :
    (colon I J).IsHomogeneous (weightedHomogeneousSubmodule κ w) := by
  rw [isHomogeneous_iff_weightedHomogeneousComponent_mem]
  intro s hs l G hG
  rw [eq_span_isWeightedHomogeneous_of_isHomogeneous w hJ] at hG
  have hle : Ideal.span {g | g ∈ J ∧ ∃ l, IsWeightedHomogeneous w g l} ≤
      Submodule.comap (LinearMap.mulLeft (MvPolynomial σ κ) (weightedHomogeneousComponent w l s)) I := by
    rw [Ideal.span_le]
    rintro g ⟨hgJ, e, he⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous w he]
    exact (isHomogeneous_iff_weightedHomogeneousComponent_mem w I).mp hI _ (hs g hgJ) _
  have := hle hG
  rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this

theorem exists_isWeightedHomogeneous_mem_not_mem {J : Ideal (MvPolynomial σ κ)} (hJ : J.IsHomogeneous (weightedHomogeneousSubmodule κ w))
    (z : Ideal (MvPolynomial σ κ)) (hJz : ¬ J ≤ z) :
    ∃ s ∈ J, s ∉ z ∧ ∃ l, IsWeightedHomogeneous w s l := by
  by_contra hc
  push_neg at hc
  apply hJz
  rw [eq_span_isWeightedHomogeneous_of_isHomogeneous w hJ, Ideal.span_le]
  rintro g ⟨hgJ, l, hl⟩
  by_contra hgz
  exact hc g hgJ hgz l hl

theorem exists_isWeightedHomogeneous_eq_spanRange [IsNoetherianRing (MvPolynomial σ κ)] {I : Ideal (MvPolynomial σ κ)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule κ w)) :
    ∃ (K : ℕ) (S : Fin K → MvPolynomial σ κ), (∀ i, ∃ l, IsWeightedHomogeneous w (S i) l) ∧ I = FlatToricModelOfRegularQuotient.spanRange S := by
  classical
  set T := {g | g ∈ I ∧ ∃ l, IsWeightedHomogeneous w g l} with hT
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian I : I.FG)
  have hfin : ∀ f : F, ∃ U : Finset (MvPolynomial σ κ), ↑U ⊆ T ∧ (f : MvPolynomial σ κ) ∈ Ideal.span (U : Set _) := by
    intro f
    have hf : (f : MvPolynomial σ κ) ∈ Ideal.span T := by
      rw [← eq_span_isWeightedHomogeneous_of_isHomogeneous w hI, ← hF]; exact Ideal.subset_span f.2
    exact Submodule.mem_span_finite_of_mem_span hf
  choose U hUT hfU using hfin
  set V := F.attach.biUnion U with hV
  have hVT : (V : Set (MvPolynomial σ κ)) ⊆ T := by
    intro g hg
    rw [hV, Finset.coe_biUnion] at hg
    simp only [Set.mem_iUnion] at hg
    obtain ⟨f, -, hgf⟩ := hg
    exact hUT f hgf
  have hIV : I = Ideal.span (V : Set (MvPolynomial σ κ)) := by
    apply le_antisymm
    · rw [← hF, Submodule.span_le]
      intro f hf
      exact Ideal.span_mono (fun g hg => by
        rw [hV, Finset.coe_biUnion]
        simp only [Set.mem_iUnion]
        exact ⟨⟨f, hf⟩, Finset.mem_attach _ _, hg⟩) (hfU ⟨f, hf⟩)
    · exact Ideal.span_le.mpr fun g hg => (hVT hg).1
  refine ⟨V.card, fun i => (V.equivFin.symm i : MvPolynomial σ κ), fun i => (hVT (V.equivFin.symm i).2).2, ?_⟩
  rw [hIV, FlatToricModelOfRegularQuotient.spanRange]
  congr 1
  ext g
  constructor
  · intro hg
    exact ⟨V.equivFin ⟨g, hg⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (V.equivFin.symm i).2

end WeightGradingCoaction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

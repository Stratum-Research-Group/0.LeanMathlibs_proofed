import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedBlowupNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ListProductPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryIdealWithDivisors_congr {m : ℕ} {π π' : IdealSheaf k K} (D : Fin m → Set (Subalgebra k K)) {R : Subalgebra k K}
    (h : π R = π' R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π' D R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
  rw [h]

theorem isSncWithDivisors_congr {m : ℕ} {π π' : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K}
    (h : π R = π' R) (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π' D R := by
  refine ⟨?_, hs.2⟩
  have hs1 := hs.1
  unfold IsSncAt at *
  rw [← boundaryIdealWithDivisors_congr D h]
  exact hs1

theorem isMonomialAt_congr {m : ℕ} {π π' : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} {J : IdealSheaf k K}
    {R : Subalgebra k K} (h : π R = π' R) (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π D J R) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π' D J R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt boundaryMonoid at *
  rw [← boundaryIdealWithDivisors_congr D h]
  exact hs

theorem isLogBlowup_congr {m : ℕ} {π π' : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} {V V' : PointSpace k K}
    (h : ∀ R ∈ V, π R = π' R) (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π D V V') : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π' D V V' := by
  obtain ⟨J, h1, h2, h3, h4⟩ := hs
  exact ⟨J, h1, fun R hR => isMonomialAt_congr (h R hR) (h2 R hR),
    fun R hR => by rw [← h R hR]; exact h3 R hR, h4⟩

theorem isPrincipalAt_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) (hs : IsPrincipalAt J R) :
    IsPrincipalAt J' R := by
  unfold IsPrincipalAt at *
  rw [← h]
  exact hs

theorem isPrincipalAt_idealMul_pullback (X : PointSpace k K) {R : Subalgebra k K} {x y : IdealSheaf k K} (hx : IsPrincipalAt (pullback X x) R)
    (hy : IsPrincipalAt (pullback X y) R) : IsPrincipalAt (idealMul (pullback X x) (pullback X y)) R := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨h, hh⟩ := hy
  refine ⟨g * h, ?_⟩
  rw [IdealListProducts.idealMul_pullback_eq_span_mul]
  have hP : Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ x R0} = Submodule.span R {g} :=
    SetLike.coe_injective hg
  have hQ : Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ y R0} = Submodule.span R {h} :=
    SetLike.coe_injective hh
  rw [hP, hQ, Submodule.span_mul_span, Set.singleton_mul_singleton]
  rfl

theorem isPrincipalAt_pullback_unitIdeal {X : PointSpace k K} {R R0 : Subalgebra k K} (h0 : R0 ∈ X) (hd : Dominates R R0) :
    IsPrincipalAt (pullback X unitIdeal) R := by
  refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro f ⟨R1, -, hd1, hf⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨f, hd1.1 hf⟩, by simp [Subalgebra.smul_def]⟩
  · exact SetLike.coe_subset_coe.2 (Submodule.span_mono
      (Set.singleton_subset_iff.2 ⟨R0, h0, hd, R0.one_mem⟩))

theorem isPrincipalAt_pullback_listProd {X : PointSpace k K} {R : Subalgebra k K}
    (hops : ∀ x y : IdealSheaf k K, pullback X (idealMul x y) R = idealMul (pullback X x) (pullback X y) R)
    (h1 : IsPrincipalAt (pullback X unitIdeal) R) :
    ∀ L : List (IdealSheaf k K), (∀ x ∈ L, IsPrincipalAt (pullback X x) R) → IsPrincipalAt (pullback X (IdealListProducts.listProd L)) R
  | [], _ => h1
  | x :: l, hL => by
    show IsPrincipalAt (pullback X (idealMul x (IdealListProducts.listProd l))) R
    refine isPrincipalAt_congr (hops _ _).symm ?_
    exact isPrincipalAt_idealMul_pullback X (hL x List.mem_cons_self)
      (isPrincipalAt_pullback_listProd hops h1 l (fun y hy => hL y (List.mem_cons_of_mem _ hy)))

variable [FaithfulSMul k K]

theorem sublevelSet_modelFrame_pullback (hI : IdealSheafProperties k) (hM : ModelProperties k) (hP : ValuativePointProperties k) (F : EquivariantBoundaryVariety k K 0) {W : PointSpace k K}
    (hW : F.IsBlowupModel W) {a b : IdealSheaf k K} (ha : IsCoherentIdeal F.X a) (hb : IsCoherentIdeal F.X b) (x : ℝ) :
    sublevelSet (modelFrame hI hM F W hW) (pullback F.X a) (pullback F.X b) x = sublevelSet F a b x := by
  ext w
  show (w ∈ (modelFrame hI hM F W hW).normSphere ∧ idealNorm W (pullback F.X a) w ≤ x * idealNorm W (pullback F.X b) w) ↔
    (w ∈ F.normSphere ∧ idealNorm F.X a w ≤ x * idealNorm F.X b w)
  rw [modelFrame_normSphere hI hM F W hW hP]
  refine and_congr_right fun hw => ?_
  have hc := exists_isCentredAt_of_mem_normSphere hI hM F W hW hw
  rw [hP.norm_pull F.var (hM.var hW).1 (hM.var hW).2.2.1.1 ha hc,
    hP.norm_pull F.var (hM.var hW).1 (hM.var hW).2.2.1.1 hb hc]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelFrame

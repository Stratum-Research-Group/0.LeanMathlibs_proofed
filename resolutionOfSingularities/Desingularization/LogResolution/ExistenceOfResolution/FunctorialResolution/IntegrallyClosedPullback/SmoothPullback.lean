import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.BaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_iff_integral_over {R : Type u} [CommRing R] (I : Ideal R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal I ↔ ∀ r, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := R) I r → r ∈ I := by
  constructor
  · rintro h r ⟨n, a, ha, he⟩
    refine h r ⟨n + 1, a, Nat.succ_pos n, ha, ?_⟩
    rw [← he]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    congr 2 <;> omega
  · rintro h r ⟨n, c, hn, hc, he⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine h r ⟨m, c, hc, ?_⟩
    rw [← he]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    congr 2 <;> omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_iff_integralClosure_le {R : Type u} [CommRing R] (I : Ideal R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal I ↔ ∀ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I, r ∈ I := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_iff_integral_over]
  exact forall_congr' fun r => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_map_of_smooth {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] (φ : A →+* B)
    (hφ : φ.Smooth) (I : Ideal A) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (I.map φ) := by
  letI := φ.toAlgebra
  haveI : Algebra.Smooth A B := hφ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_iff_integralClosure_le] at hI ⊢
  intro r hr
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.integralClosureIdealSmoothBaseChange A B I
  have hr' : r ∈ (Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I) : Set B) := by
    rw [h]; exact hr
  refine (Ideal.span_le.2 ?_) hr'
  rintro _ ⟨x, hx, rfl⟩
  exact Ideal.mem_map_of_mem _ (hI x hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.map_integral_equation {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (I : Ideal R) (r : R) (n : ℕ) (c : ℕ → R)
    (hc : ∀ i, c i ∈ I ^ i) (he : r ^ n + ∑ i ∈ Finset.range n, c (n - i) * r ^ i = 0) :
    (∀ i, φ (c i) ∈ (I.map φ) ^ i) ∧ φ r ^ n + ∑ i ∈ Finset.range n, φ (c (n - i)) * φ r ^ i = 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hc i)
  · have := congrArg φ he
    simpa [map_add, map_sum, map_mul, map_pow] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_of_away_cover {R : Type u} [CommRing R] (I : Ideal R) (F : Set R) (hF : Ideal.span F = ⊤)
    (h : ∀ f ∈ F, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : IsLocalization.Away f B),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (I.map (algebraMap R B))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal I := by
  rintro x ⟨n, c, hn, hc, he⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem I F hF x fun ⟨f, hf⟩ => ?_
  obtain ⟨B, _, _, _, hB⟩ := h f hf
  obtain ⟨hc', he'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.map_integral_equation (algebraMap R B) I x n c hc he
  have hxB : algebraMap R B x ∈ I.map (algebraMap R B) :=
    hB _ ⟨n, fun i => algebraMap R B (c i), hn, hc', he'⟩
  obtain ⟨⟨j, ⟨_, k, rfl⟩⟩, hj⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) B).1 hxB
  have h0 : algebraMap R B (x * f ^ k - j) = 0 := by
    rw [map_sub, map_mul, hj, sub_self]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B _).1 h0
  refine ⟨m + k, ?_⟩
  have : f ^ (m + k) • x = f ^ m * j := by
    rw [smul_eq_mul, pow_add]
    have := hm
    simp only at this
    linear_combination this
  rw [this]
  exact I.mul_mem_left _ j.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth {X Y : Scheme.{u}} (f : Y ⟶ X) [Smooth f] [IsLocallyNoetherian X] (J : X.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (J.comap f) := by
  intro V
  let F : Set Γ(Y, V.1) := {h | ∃ U : X.affineOpens, Y.basicOpen h ≤ f ⁻¹ᵁ U.1}
  have hF : Ideal.span F = ⊤ := by
    rw [← V.2.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
    obtain ⟨h, hle, hxh⟩ := V.2.exists_basicOpen_le (V := f ⁻¹ᵁ U) ⟨x, hxU⟩ hx
    have hmem : h ∈ F := ⟨⟨U, hU⟩, hle⟩
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨h, hmem⟩, hxh⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_of_away_cover _ F hF fun h hh => ?_
  obtain ⟨U, hU⟩ := hh
  letI : Algebra Γ(Y, V.1) Γ(Y, Y.basicOpen h) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom.toAlgebra
  haveI := V.2.isLocalization_basicOpen h
  refine ⟨Γ(Y, Y.basicOpen h), inferInstance, inferInstance, inferInstance, ?_⟩
  have hB : ((J.comap f).ideal V).map (algebraMap Γ(Y, V.1) Γ(Y, Y.basicOpen h)) =
      (J.comap f).ideal (Y.affineBasicOpen h) :=
    (J.comap f).map_ideal (U := Y.affineBasicOpen h) (V := V) (Y.affineBasicOpen_le h)
  rw [hB, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J f U (Y.affineBasicOpen h) hU]
  haveI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_map_of_smooth _ (HasRingHomProperty.appLE (P := @Smooth) f inferInstance U _ hU) _ (hJ U)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback

import Desingularization.FunctorialResolution.TorusInvariantDescent.FractionMap
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.FunctorialResolution.ChainConstruction.FiniteIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.NormalizedChartIdeals Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  (𝔟 : Ideal A) (b : A) (hb : b ∈ nonZeroDivisors A) {mc : ℕ} (cc : Fin mc → A)
  (hspan : Ideal.span (Set.range cc) = 𝔟) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b)

private lemma awayToFraction_algebraMap_field (x : A) (hx : x ∈ nonZeroDivisors A) (z : K) :
    awayToFraction x hx (algebraMap K (Localization.Away (algebraMap A K x)) z) = z := by
  rw [awayToFraction.eq_1]
  exact IsLocalization.Away.lift_eq _ _ z

private lemma awayToFraction_algebraMap_base (x : A) (hx : x ∈ nonZeroDivisors A) (a : A) :
    awayToFraction x hx (algebraMap A (Localization.Away (algebraMap A K x)) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K x)), awayToFraction_algebraMap_field]

private lemma awayToFraction_invSelf_eq (x : A) (hx : x ∈ nonZeroDivisors A) :
    awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x)) = Ring.inverse (algebraMap A K x) := by
  have hu : IsUnit (algebraMap A K x) := IsLocalization.map_units K (⟨x, hx⟩ : nonZeroDivisors A)
  have h1 : algebraMap A K x * awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x)) = 1 := by
    have h := congrArg (awayToFraction x hx)
      (IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K x)) (algebraMap A K x))
    rwa [map_mul, map_one, awayToFraction_algebraMap_field] at h
  calc awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x))
      = Ring.inverse (algebraMap A K x) *
          (algebraMap A K x * awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x))) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (algebraMap A K x) := by rw [h1, mul_one]

private lemma awayToFraction_mem_centerChart {I : Ideal A} {x : A} (hx : x ∈ nonZeroDivisors A) {m : ℕ}
    (c : Fin m → A) (hc : Ideal.span (Set.range c) = I)
    (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) I x) :
    awayToFraction x hx (y : Localization.Away (algebraMap A K x)) ∈ centerChart (K := K) c x := by
  let S : Subalgebra A K := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse (algebraMap A K x)) '' Set.range (algebraMap A K ∘ c))
  let S₁ : Subalgebra A (Localization.Away (algebraMap A K x)) := Algebra.adjoin A
    {z | ∃ a ∈ I, z = algebraMap A (Localization.Away (algebraMap A K x)) a *
      IsLocalization.Away.invSelf (algebraMap A K x)}
  have hgen : ∀ a ∈ I, algebraMap A K a * Ring.inverse (algebraMap A K x) ∈ S := by
    intro a ha
    rw [← hc] at ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (c i), ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add, add_mul]
      exact S.add_mem hu hv
    | smul r u _ hu =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact S.mul_mem (S.algebraMap_mem r) hu
  have hS₁ : ∀ z ∈ S₁, awayToFraction x hx z ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨a, ha, rfl⟩ := hw
      rw [map_mul, awayToFraction_algebraMap_base, awayToFraction_invSelf_eq]
      exact hgen a ha
    | algebraMap a =>
      rw [awayToFraction_algebraMap_base]
      exact S.algebraMap_mem a
    | add u v _ _ hu hv =>
      rw [map_add]
      exact S.add_mem hu hv
    | mul u v _ _ hu hv =>
      rw [map_mul]
      exact S.mul_mem hu hv
  have hy : IsIntegral S₁ (y : Localization.Away (algebraMap A K x)) := by
    obtain ⟨z, hz⟩ := y
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart.eq_1,
      Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz
    exact hz
  have hint : IsIntegral S (awayToFraction x hx (y : Localization.Away (algebraMap A K x))) :=
    IsIntegral.map_of_comp_eq ((awayToFraction x hx).restrict S₁ S hS₁) (awayToFraction x hx)
      (RingHom.ext fun _ => rfl) hy
  rw [centerChart.eq_1, _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1]
  exact hint

include hspan in
theorem isNoetherianRing_generatorChart (k : Type u) [Field k] [PerfectField k] [Algebra k A] (hft : Algebra.FiniteType k A)
    (hred : IsReduced A) (nn : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b)) : IsNoetherianRing (generatorChart 𝔟 b hb cc g nn) := by
  classical
  set R : Subalgebra A K := centerChart (K := K) cc b with hRdef
  have hRfg : R.FG := chart_fg ChainConstruction.integralClosure_fg k hft hred cc b
  haveI : IsNoetherianRing R := isNoetherianRing_of_fg k hft R hRfg
  let ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b → R :=
    fun y => ⟨awayToFraction b hb (y : Localization.Away (algebraMap A K b)),
      awayToFraction_mem_centerChart hb cc hspan y⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (Ideal.span (ψ '' (nn : Set _)))
  have hsub : ∀ t ∈ s, ∃ T : Finset R, (T : Set R) ⊆ ψ '' (nn : Set _) ∧ t ∈ Submodule.span R (T : Set R) := by
    intro t ht
    have htJ : t ∈ Ideal.span (ψ '' (nn : Set _)) := hs ▸ Submodule.subset_span ht
    exact Submodule.mem_span_finite_of_mem_span htJ
  choose! T hTsub hTmem using hsub
  have hUsub : ((s.biUnion T : Finset R) : Set R) ⊆ ψ '' (nn : Set _) := by
    intro u hu
    rw [Finset.coe_biUnion] at hu
    simp only [Set.mem_iUnion] at hu
    obtain ⟨t, ht, hu⟩ := hu
    exact hTsub t ht hu
  have hJU : Ideal.span (ψ '' (nn : Set _)) ≤ Submodule.span R ((s.biUnion T : Finset R) : Set R) := by
    rw [← hs, Submodule.span_le]
    intro t ht
    refine Submodule.span_mono ?_ (hTmem t ht)
    intro u hu
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion ht hu
  let F : Set K := (fun r : R => (r : K)) '' ((s.biUnion T : Finset R) : Set R)
  let G : Set K := (fun y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b =>
    awayToFraction b hb (y : Localization.Away (algebraMap A K b))) '' (nn : Set _)
  let g' : K := awayToFraction b hb (g : Localization.Away (algebraMap A K b))
  have hFfin : F.Finite := (s.biUnion T).finite_toSet.image _
  have hFG : F ⊆ G := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hUsub hu
    exact ⟨y, hy, rfl⟩
  have hkey : ∀ r ∈ Submodule.span R ((s.biUnion T : Finset R) : Set R),
      (r : K) * Ring.inverse g' ∈ Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse g') '' F) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem u hu => exact Algebra.subset_adjoin (Or.inr ⟨(u : K), ⟨u, hu, rfl⟩, rfl⟩)
    | zero => simp
    | add u v _ _ hu hv =>
      rw [Subalgebra.coe_add, add_mul]
      exact Subalgebra.add_mem _ hu hv
    | smul r u _ hu =>
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl r.2)) hu
  have hadj : Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse g') '' G) =
      Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse g') '' F) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro z (hz | ⟨w, ⟨y, hy, rfl⟩, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hz)
      · exact hkey (ψ y) (hJU (Submodule.subset_span ⟨y, hy, rfl⟩))
    · exact Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono hFG))
  have hfg : (generatorChart 𝔟 b hb cc g nn).FG := by
    have h := blowupChart_fg ChainConstruction.integralClosure_fg k hft hred (R : Set K) F g'
      (by rw [Algebra.adjoin_eq]; exact hRfg) hFfin
    rw [integralClosureOfBlowupAlgebra.eq_1] at h
    rw [generatorChart.eq_1, _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1]
    have transfer : ∀ S₀ T₀ : Subalgebra A K, S₀ = T₀ →
        (Subalgebra.restrictScalars A (integralClosure T₀ K)).FG →
          (Subalgebra.restrictScalars A (integralClosure S₀ K)).FG := by
      rintro S₀ T₀ rfl hT
      exact hT
    exact transfer _ _ hadj h
  exact isNoetherianRing_of_fg k hft _ hfg

end

end Desingularization.FunctorialResolution.TorusInvariantDescent

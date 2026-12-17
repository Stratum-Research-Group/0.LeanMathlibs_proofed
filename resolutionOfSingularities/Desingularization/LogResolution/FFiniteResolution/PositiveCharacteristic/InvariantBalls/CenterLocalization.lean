import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SeminormPointLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CenterLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem essFiniteType_of_fg_of_isFractionSubalgebra {A : Subalgebra k K} (hfg : A.FG) (hfr : IsFractionSubalgebra A) : Algebra.EssFiniteType k K := by
  obtain ⟨s, hs⟩ := hfg
  rw [Algebra.essFiniteType_iff]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  rw [hs]
  refine ⟨b, hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
  rwa [div_mul_cancel₀ a hb0]

theorem mem_support_of_eq_top {η : SeminormPoint k K} (hR : η.R = ⊤) (x : K) : x ∈ η.R := hR ▸ Algebra.mem_top

theorem isUnitIn_localizationAt_div {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩,
    div_ne_zero (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.coe_ne_zero_of_not_mem ha) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.coe_ne_zero_of_not_mem hb),
    (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have key := isUnitIn_localizationAt_div hp hba hb
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [sub_div, div_self (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.coe_ne_zero_of_not_mem hb)]] at key
  · exact Or.inl (isUnitIn_localizationAt_div hp ha hb)

theorem exists_lt_one_bound {α : Type*} (f : α → ℝ) (t : Finset α) (h : ∀ g ∈ t, f g < 1) :
    ∃ c : ℝ, c < 1 ∧ 0 ≤ c ∧ ∀ g ∈ t, f g ≤ c := by
  by_cases ht : t.Nonempty
  · obtain ⟨g₀, hg₀, hmax⟩ := t.exists_max_image f ht
    exact ⟨max 0 (f g₀), max_lt (by norm_num) (h g₀ hg₀), le_max_left _ _,
      fun g hg => (hmax g hg).trans (le_max_right _ _)⟩
  · exact ⟨0, by norm_num, le_rfl, fun g hg => (ht ⟨g, hg⟩).elim⟩

theorem localizationAt_le_of_hasCenter {η : SeminormPoint k K} {A R : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hc : η.HasCenterOn (localizationAt A p)) (hR : η.HasCenterOn R) (hAR : A ≤ R) : localizationAt A p ≤ R := by
  unfold localizationAt
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAR hx
  · have hbR : (b : K) ∈ R := hAR b.2
    have h1 : ¬ η.v b < 1 := fun h =>
      ((hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p b.2)).2.1 h) ((Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.isUnitIn_localizationAt_iff hp b).2 hb)
    by_contra hn
    exact h1 ((hR.2 _ hbR).2.2 (fun hu => hn hu.2.2))

theorem maximalIdealNormBounded_localizationAt {η : SeminormPoint k K} {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (hR : η.R = ⊤) (hfg : A.FG)
    (hc : η.HasCenterOn (localizationAt A p)) : MaximalIdealNormBounded η (localizationAt A p) := by
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian p : p.FG)
  have hA : ∀ x : A, η.v x ≤ 1 := fun x => (hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p x.2)).1
  have hg : ∀ g ∈ s, η.v g < 1 := by
    intro g hg
    have hgp : g ∈ p := hs ▸ Ideal.subset_span hg
    exact (hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p g.2)).2.2
      (fun hu => ((Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.isUnitIn_localizationAt_iff hp g).1 hu) hgp)
  obtain ⟨c, hc1, hc0, hcs⟩ := exists_lt_one_bound (fun g : A => η.v g) s hg
  have hspan : ∀ x ∈ p, η.v x ≤ c := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x h => exact hcs x h
    | zero =>
      have h0 : η.v 0 = 0 := (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)
      simpa [h0] using hc0
    | add x y _ _ hx hy =>
      have hadd := η.add x (mem_support_of_eq_top hR _) y (mem_support_of_eq_top hR _)
      push_cast
      exact hadd.trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, η.mul _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)]
      calc η.v a * η.v x ≤ 1 * η.v x := mul_le_mul_of_nonneg_right (hA a) (η.nonneg _)
        _ ≤ c := by rw [one_mul]; exact hx
  refine ⟨c, hc1, fun f hf => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).1 hf.1
  have ha : a ∈ p := by
    by_contra ha
    exact hf.2 (isUnitIn_localizationAt_div hp ha hb)
  have hbi : η.v (b : K)⁻¹ ≤ 1 := (hc.2 _ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.inv_mem_localizationAt b hb)).1
  rw [div_eq_mul_inv, η.mul _ (mem_support_of_eq_top hR _) _ (mem_support_of_eq_top hR _)]
  calc η.v a * η.v (b : K)⁻¹ ≤ η.v a * 1 := mul_le_mul_of_nonneg_left hbi (η.nonneg _)
    _ ≤ c := by rw [mul_one]; exact hspan a ha

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CenterLocalization

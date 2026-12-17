import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftAction
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

theorem isUniversal_of {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hUE : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) (big : LargeAction k P) (N : Subfield P) (small : SmallSet (N : Set P))
    (M : Subfield P) (x : M →+* P) (hMN : M ≤ N) (hk : ∀ c : k, algebraMap k P c ∈ M)
    (hx : ∀ g, ‖x g‖ = ‖(g : P)‖) (hxk : ∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z := by
  have hmax : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsMaximallyComplete P := ⟨big.ac, big.sph, big.onto⟩
  have hcard : Cardinal.mk M < Cardinal.mk (residue P) :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (fun z hz => hMN hz)) small.2
  obtain ⟨g, hg, hgx⟩ := hUE P hmax M x hx (Or.inl ⟨small.1, hcard⟩)
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun c => ?_, hg, fun z => hgx z⟩
  have hc := hgx ⟨_, hk c⟩
  rw [hxk c (hk c)] at hc
  exact hc

lemma norm_eq_of_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a c : P} (h : ‖a - c‖ < ‖a‖) :
    ‖c‖ = ‖a‖ := by
  have e : c = a - (a - c) := by ring
  rw [e, sub_eq_add_neg]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact (ne_of_lt h).symm),
    norm_neg, max_eq_left h.le]

theorem eq_const_of {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} (ι : K' →+* P)
    {c₀ : ℝ} (hc₀ : c₀ < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ c₀ * ‖(g : P)‖) {a : P} {e : ℕ} (ha : a ≠ 0)
    {c : P} (hc : c ∈ K') (hlt : ‖a ^ e - c‖ < ‖a‖ ^ e) :
    ∃ c' ∈ ι.fieldRange, ‖a ^ e - c'‖ < ‖a‖ ^ e := by
  refine ⟨ι ⟨c, hc⟩, ⟨_, rfl⟩, ?_⟩
  have hpos : 0 < ‖a‖ ^ e := pow_pos (norm_pos_iff.2 ha) e
  have hcn : ‖c‖ = ‖a‖ ^ e := by rw [← norm_pow]; exact norm_eq_of_lt (by rwa [norm_pow])
  have h2 : ‖c - ι ⟨c, hc⟩‖ < ‖a‖ ^ e := by
    rw [norm_sub_rev]
    refine lt_of_le_of_lt (hι ⟨c, hc⟩) ?_
    change c₀ * ‖c‖ < ‖a‖ ^ e
    rw [hcn]
    rcases le_or_gt c₀ 0 with h0 | h0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h0 hpos.le) hpos
    · exact (mul_lt_iff_lt_one_left hpos).2 hc₀
  have e' : a ^ e - ι ⟨c, hc⟩ = (a ^ e - c) + (c - ι ⟨c, hc⟩) := by ring
  rw [e']
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt h2)

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (G : CurveActionData U) (hI : descendedIdeal U.K' U.x U.I)
include hI

lemma restriction_inclusion (g : valuationField U.K') :
    representationRing U.K' U.x U.I (G.ι (g : U.K')) (C (IsLocalRing.residue _ g)) := by
  obtain ⟨c, hc, hι⟩ := G.ι_near
  have hg := norm_uniformizer_pow U.K' g
  refine (representationRing.const hI g).congr hI ?_ ?_
  · rw [norm_eq_of_near hc (hι _)]; exact hg
  · rw [norm_sub_rev]; exact lt_of_le_of_lt (hι _) (dist_lt_of_near hc (norm_nonneg _) hg)

lemma baseHypothesis_of : ∀ z : G.C, (z : P) ∈ G.ι.fieldRange → ‖(z : P)‖ ≤ 1 →
    ∃ c : residue U.K', representationRing U.K' U.x U.I z (C c) := by
  rintro z ⟨g, hg⟩ hz
  obtain ⟨c, hc, hι⟩ := G.ι_near
  have hgn : ‖(g : P)‖ ≤ 1 := by rw [← norm_eq_of_near hc (hι g), hg]; exact hz
  refine ⟨IsLocalRing.residue _ (⟨g, mem_valuationSubring_iff_norm_le_one.2 hgn⟩ : valuationField U.K'), ?_⟩
  have hr := restriction_inclusion G hI ⟨g, mem_valuationSubring_iff_norm_le_one.2 hgn⟩
  rwa [show ((⟨g, mem_valuationSubring_iff_norm_le_one.2 hgn⟩ : valuationField U.K') : U.K') = g from rfl, hg] at hr

lemma fieldHypothesis_of (x : G.C →+* P) (hx : IsGoodReduction G.ι.fieldRange G.C x) (q : residue U.K') :
    ∃ c : G.C, representationRing U.K' U.x U.I (c : P) (C q) ∧ restrictScalars (x c) = smallRadius U.K' q := by
  obtain ⟨c₀, hc₀, hι⟩ := G.ι_near
  obtain ⟨c₁, hc₁, hx2⟩ := hx.2
  let a := liftReduction q
  have ha := norm_uniformizer_pow U.K' a
  have hR := restriction_inclusion G hI a
  rw [ringLift_spec] at hR
  refine ⟨⟨G.ι (a : U.K'), G.ι_mem _⟩, hR, ?_⟩
  have hcn : ‖G.ι (a : U.K')‖ ≤ 1 := by rw [norm_eq_of_near hc₀ (hι _)]; exact ha
  have h1 : ‖x ⟨G.ι (a : U.K'), G.ι_mem _⟩ - G.ι (a : U.K')‖ < 1 :=
    lt_of_le_of_lt (hx2 _ ⟨_, rfl⟩) (dist_lt_of_near hc₁ (norm_nonneg _) hcn)
  rw [residue_congr ((hx.1 _).trans hcn) hcn h1, ← ringLift_spec q, residue_epsilon]
  refine residue_congr hcn ha ?_
  exact lt_of_le_of_lt (hι _) (dist_lt_of_near hc₀ (norm_nonneg _) ha)

lemma closure_coe [CompleteSpace P] : ∀ z ∈ G.C, ‖z‖ ≤ 1 → ∃ W ∈ G.Cb, representationRing U.K' U.x U.I z W := by
  intro z hz hz1
  obtain ⟨Y, hR, hlt⟩ := representationRing.exists_affine hI U.aff (G.le hz) hz1
  exact ⟨reduceIntegral U.K' Y, (G.Cb_eq _).2 ⟨_, reduction_coe U.K' Y, z, hz, hlt⟩, hR⟩
end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma section_eq {M : ℕ} (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖) (A : Fin M → P) (hA : ∀ a, A a ≠ 0)
    (α β : Fin M →₀ ℕ) {t : P} (ht : ‖t‖ ≤ 1) :
    let w : Fin M → P := fun a => h (A a) / A a
    let lam := (∏ a, A a ^ α a) / ∏ a, A a ^ β a
    ‖h (lam * t) / lam‖ ≤ 1 ∧
      restrictScalars (h (lam * t) / lam) = restrictScalars (∏ a, w a ^ α a) / restrictScalars (∏ a, w a ^ β a) * heightBound h hiso (restrictScalars t) := by
  intro w lam
  have hw : ∀ a, ‖w a‖ = 1 := fun a => by
    simp only [w, norm_div, hiso]; exact div_self (norm_ne_zero_iff.2 (hA a))
  have hW : ∀ γ : Fin M →₀ ℕ, ‖∏ a, w a ^ γ a‖ = 1 := fun γ => by simp [norm_prod, hw]
  have hc : ∀ γ : Fin M →₀ ℕ, h (∏ a, A a ^ γ a) / (∏ a, A a ^ γ a) = ∏ a, w a ^ γ a := fun γ => by
    simp only [w, map_prod, map_pow, div_pow]
    rw [Finset.prod_div_distrib]
  have hne : ∀ γ : Fin M →₀ ℕ, (∏ a, A a ^ γ a) ≠ 0 := fun γ =>
    Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hA a)
  have e : h (lam * t) / lam = (∏ a, w a ^ α a) / (∏ a, w a ^ β a) * h t := by
    rw [← hc α, ← hc β]
    simp only [lam, map_mul, map_div₀]
    field_simp [hne α, hne β]
  rw [e]
  have hht : ‖h t‖ ≤ 1 := by rw [hiso]; exact ht
  have hq : ‖(∏ a, w a ^ α a) / (∏ a, w a ^ β a)‖ = 1 := by rw [norm_div, hW, hW, div_one]
  refine ⟨by rw [norm_mul, hq, one_mul]; exact hht, ?_⟩
  rw [residue_mul hq.le hht, div_eq_mul_inv, residue_mul (hW α).le (by rw [norm_inv, hW, inv_one]),
    residue_inv (hW β), residue_le_bound h hiso ht, div_eq_mul_inv]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting

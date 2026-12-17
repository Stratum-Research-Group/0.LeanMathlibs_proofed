import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartAwayOfDvdLogCoords
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedRingAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart   

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers.castIdeal {S : Type u} [CommRing S] {I I' : Ideal S} {J : ℕ}
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers S I J) (h : I = I') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers S I' J :=
  ⟨𝒢.𝒜, by subst h; exact 𝒢.graded, by subst h; exact 𝒢.closed⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.exists_gradedChartAway_of_dvd_logCoords {π : IdealSheaf k K} {V : PointSpace k K} {j : ℕ} (G : TorusGrading k K j) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C j) (hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 G c.A (c.C.definingEquation p) c.fch.ι)
    (f : c.A) (h0 : (f : K) ≠ 0) {d : Fin j → ℤ} (hf : (f : K) ∈ G.pc d) (Ud : Finset (Fin c.n))
    (hUd : ∀ i ∈ Ud, c.xA i ∣ f) (hne : (c.C.xs \ Ud).Nonempty) :
    ∃ (S' : Type u) (_ : CommRing S') (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p c.n S')
      (E' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C' (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) (Ideal.span {∏ i, toAdjoinInv c.A f (c.xA i) ^ C'.α i}))
      (θ : c.S →+* S') (𝒢' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C' j) (h : c.S),
      C'.xs = c.C.xs \ Ud ∧ (∀ i, C'.α i = if i ∈ Ud then 0 else c.C.α i) ∧
      (∀ i, C'.coord i = θ (c.C.coord i)) ∧ C'.definingEquation p = θ (c.C.definingEquation p) ∧ C'.completionIdeal = c.C.completionIdeal.map θ ∧
      (∃ w, IsUnit w ∧ θ c.C.monomial = C'.monomial * w) ∧
      (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → Ideal.Quotient.mk _ (θ s) = E'.ι (toAdjoinInv c.A f a)) ∧
      𝒢'.wt = 𝒢.wt ∧ (∀ l s, s ∈ 𝒢.𝒜 l → θ s ∈ 𝒢'.𝒜 l) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢' G (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) (C'.definingEquation p) E'.ι ∧
      Ideal.Quotient.mk _ h = c.fch.ι f ∧ IsUnit (θ h) ∧
      (∀ (M : ℕ) (z : S'), ∃ (s : c.S) (n : ℕ), z * θ h ^ n - θ s ∈ (c.C.completionIdeal.map θ) ^ M) ∧
      ∀ (M : ℕ) (s : c.S), θ s ∈ (c.C.completionIdeal.map θ) ^ M → ∃ n : ℕ, h ^ n * s ∈ c.C.completionIdeal ^ M := by
  obtain ⟨h, hh, hfh⟩ := hσ.1 d f hf
  obtain ⟨S', _, C', E', θ, hxs, hα, ht, hFF, hcc, ⟨w, hw, hxw⟩, hE, hu, hs, hi⟩ := exists_chartAway_of_dvd_logCoords c f h0 h hfh Ud hUd hne
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  let 𝒢₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers c.S c.C.completionIdeal j := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  obtain ⟨𝒢₁, hin, hout⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization.exists_gradedModPowers_away 𝒢₀ θ hh hv hs hi
  have hθ : ∀ l s, s ∈ 𝒢.𝒜 l → θ s ∈ 𝒢₁.𝒜 l := fun l s hs' => by
    simpa using hin l s 0 (by simpa using hs')
  let 𝒢' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C' j :=
    { 𝒜 := (𝒢₁.castIdeal hcc.symm).𝒜, graded := fun M => (𝒢₁.castIdeal hcc.symm).graded M, closed := (𝒢₁.castIdeal hcc.symm).closed, wt := 𝒢.wt,
      ht := fun i => by rw [ht]; exact hθ _ _ (𝒢.ht i), equation_mem_zero := by rw [hFF]; exact hθ _ _ 𝒢.equation_mem_zero }
  let fi : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f := ⟨(f : K)⁻¹, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.inv_mem_adjoinInv _ _⟩
  have hfi : toAdjoinInv c.A f f * fi = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have hEv : E'.ι fi = Ideal.Quotient.mk _ v := by
    have e1 : Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (θ h) * E'.ι fi = 1 := by rw [hE f h hfh, ← map_mul, hfi, map_one]
    calc E'.ι fi = Ideal.Quotient.mk _ (θ h * v) * E'.ι fi := by rw [hv, map_one, one_mul]
      _ = Ideal.Quotient.mk _ v * (Ideal.Quotient.mk _ (θ h) * E'.ι fi) := by rw [map_mul]; ring
      _ = _ := by rw [e1, mul_one]
  refine ⟨S', inferInstance, C', E', θ, 𝒢', h, hxs, hα, ht, hFF, hcc, ⟨w, hw, hxw⟩, hE, rfl, hθ, ⟨?_, ?_⟩, hfh, hu, hs, hi⟩
  · intro l a' ha'
    obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff f.2 h0).1 a'.2
    have hw' : (f : K) ^ n * a' ∈ G.pc (l + n • d) := by
      rw [add_comm]; exact G.mul _ _ _ _ (pow_mem_piece G hf n) ha'
    obtain ⟨s, hs', e⟩ := hσ.1 _ ⟨_, hn⟩ hw'
    refine ⟨θ s * v ^ n, hin l s n hs', ?_⟩
    have e2 : a' = toAdjoinInv c.A f ⟨_, hn⟩ * fi ^ n := Subtype.ext (by
      show (a' : K) = (f : K) ^ n * a' * ((f : K)⁻¹) ^ n
      rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul])
    rw [map_mul, map_pow, hE _ _ e, ← hEv, ← map_pow, ← map_mul, ← e2]
  · intro l z hz M
    obtain ⟨s, n, hs', e⟩ := hout l z hz M
    obtain ⟨a, ha, y, e1⟩ := hσ.2 _ s hs' M
    refine ⟨toAdjoinInv c.A f a * fi ^ n, ?_, ?_⟩
    · have := G.mul _ _ _ _ ha (pow_mem_piece G (G.inv _ _ hf) n)
      rwa [smul_neg, add_neg_cancel_right] at this
    · obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
      rw [← hsa, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at e1
      obtain ⟨r, hr⟩ := e1
      rw [← hcc] at e
      obtain ⟨_, h1, _, h2, e3⟩ := Submodule.mem_sup.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.span_pair_pow_le_span_sub_mul_sup (p : S') C'.monomial C'.g M e)
      obtain ⟨r1, rfl⟩ := Ideal.mem_span_singleton'.1 h1
      obtain ⟨r2, rfl⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨r2 + w ^ M * θ y * v ^ n, ?_⟩
      rw [map_mul, map_pow, hEv, ← hE a sa hsa, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq,
        Ideal.mem_span_singleton']
      have e4 : θ s = θ sa + (C'.monomial * w) ^ M * θ y + θ r * C'.definingEquation p := by
        rw [← hxw, hFF, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, hr]; congr 1; ring
      refine ⟨r1 + θ r * v ^ n, ?_⟩
      have e5 : C'.definingEquation p = (p : S') - C'.monomial * C'.g := rfl
      rw [← e5] at e3
      rw [mul_pow] at e4
      linear_combination e3 - v ^ n * e4

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.adjoinInvZariskiChart {π : IdealSheaf k K} {V : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) (f : c.A) (h0 : (f : K) ≠ 0)
    (Ud : Finset (Fin c.n)) (hUd : ∀ i ∈ Ud, c.xA i ∣ f) {S' : Type u} [CommRing S'] (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p c.n S')
    (E' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C' (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) (Ideal.span {∏ i, toAdjoinInv c.A f (c.xA i) ^ C'.α i}))
    (hα : ∀ i, C'.α i = if i ∈ Ud then 0 else c.C.α i)
    (hx : ∀ i, E'.ι (toAdjoinInv c.A f (c.xA i)) = Ideal.Quotient.mk _ (C'.coord i)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V where
  n := c.n
  S := S'
  C := C'
  A := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f
  chart := (isNormalAffineChart_adjoinInv_and_spec_eq c.chart f.2 h0).1
  sub := fun R' hR' => c.sub (by rw [(isNormalAffineChart_adjoinInv_and_spec_eq c.chart f.2 h0).2] at hR'; exact hR'.1)
  xA := fun i => toAdjoinInv c.A f (c.xA i)
  fch := E'
  hx := hx
  pi := by
    classical
    intro R' hR'
    rw [(isNormalAffineChart_adjoinInv_and_spec_eq c.chart f.2 h0).2] at hR'
    obtain ⟨h1, hu⟩ := hR'
    have hAR : c.A ≤ R' := le_of_mem_spec h1
    have e : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) = (∏ i ∈ Ud, ((c.xA i : c.A) : K) ^ c.C.α i) *
        ((∏ i, toAdjoinInv c.A f (c.xA i) ^ C'.α i : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A f) : K) := by
      simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
      rw [← Finset.univ_inter Ud, ← Finset.prod_ite_mem, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hα]
      show _ = _ * ((c.xA i : c.A) : K) ^ _
      split_ifs <;> simp
    have key : ∀ {u a : K}, IsUnitIn R' u → spanIn R' {u * a} = spanIn R' {a} := fun {u a} hu =>
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.spanIn_singleton_eq_of_mul_eq_of_mul_eq hu.2.2 hu.1 (by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]) rfl
    rw [c.pi R' h1, e, key]
    refine Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_prod _ _ fun i hi => isUnitIn_pow ?_ _
    obtain ⟨g, hg⟩ := hUd i hi
    rw [hg] at hu
    have hx0 : ((c.xA i : c.A) : K) ≠ 0 := left_ne_zero_of_mul hu.2.1
    have hg0 : ((g : c.A) : K) ≠ 0 := right_ne_zero_of_mul hu.2.1
    refine ⟨hAR (c.xA i).2, hx0, ?_⟩
    have e2 : ((c.xA i : c.A) : K)⁻¹ = (g : K) * (((c.xA i : c.A) : K) * (g : K))⁻¹ := by field_simp
    rw [e2]; exact mul_mem (hAR g.2) hu.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.exists_chartAt_containing_adjoinInv_of_isUnitIn (hg : GradingProperties k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (R : Subalgebra k K)
    (h1 : (1 : K) ∉ pullback F.X F.π R)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (hmem : R ∈ spec c.A) (hinv : F.G.IsHomogeneous c.A)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C j) (hwt : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i))
    (hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 F.G c.A (c.C.definingEquation p) c.fch.ι)
    (H : c.A) (dH : Fin j → ℤ) (hH : (H : K) ∈ F.G.pc dH) (hHu : IsUnitIn R (H : K)) :
    ∃ D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p F V R, ∀ x, x ∈ adjoinInv c.A (H : K) → x ∈ D.c.A := by
  classical
  have hAR : c.A ≤ R := le_of_mem_spec hmem
  let Ud : Finset (Fin c.n) := c.C.xs.filter (fun i => IsUnitIn R ((c.xA i : c.A) : K))
  have hUd_mem : ∀ i, i ∈ Ud ↔ i ∈ c.C.xs ∧ IsUnitIn R ((c.xA i : c.A) : K) := fun i => Finset.mem_filter
  set f : c.A := H * ∏ i ∈ Ud, c.xA i with hdef
  have hfK : (f : K) = (H : K) * ∏ i ∈ Ud, ((c.xA i : c.A) : K) := by
    rw [hdef, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd]
  have hprod : ∀ U : Finset (Fin c.n), U ⊆ c.C.xs → (∏ i ∈ U, ((c.xA i : c.A) : K)) ∈ F.G.pc (∑ i ∈ U, 𝒢.wt i) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simpa using F.G.one
    | insert i U hi ih =>
      intro hU
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact F.G.mul _ _ _ _ (hwt i (hU (Finset.mem_insert_self _ _))) (ih ((Finset.subset_insert _ _).trans hU))
  have hf : (f : K) ∈ F.G.pc (dH + ∑ i ∈ Ud, 𝒢.wt i) := by
    rw [hfK]; exact F.G.mul _ _ _ _ hH (hprod Ud (Finset.filter_subset _ _))
  have hfu : IsUnitIn R (f : K) := by
    rw [hfK]; exact isUnitIn_mul hHu (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_prod _ _ fun i hi => ((hUd_mem i).1 hi).2)
  have h0 : (f : K) ≠ 0 := hfu.2.1
  have hUd : ∀ i ∈ Ud, c.xA i ∣ f := fun i hi => (Finset.dvd_prod_of_mem _ hi).mul_left _
  have hne : (c.C.xs \ Ud).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hn
    apply h1
    have hu : IsUnitIn R (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) := by
      simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
      refine Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_prod _ _ fun i _ => ?_
      by_cases hi : i ∈ c.C.xs
      · exact isUnitIn_pow ((hUd_mem i).1 (hn hi)).2 _
      · rw [c.C.α_zero i hi, pow_zero]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    rw [c.pi R hmem, spanIn, SetLike.mem_coe]
    have hm := Submodule.smul_mem (Submodule.span R {(((∏ i, c.xA i ^ c.C.α i : c.A)) : K)}) (⟨_, hu.2.2⟩ : R)
      (Submodule.subset_span (Set.mem_singleton _))
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at hm
  obtain ⟨S', _, C', E', θ, 𝒢', h, hxs, hα, ht, -, -, -, hE, hw, -, hσ', -⟩ := exists_gradedChartAway_of_dvd_logCoords F.G c 𝒢 hσ f h0 hf Ud hUd hne
  let c' := adjoinInvZariskiChart c f h0 Ud hUd C' E' hα (fun i => by rw [ht]; exact (hE _ _ (c.hx i).symm).symm)
  refine ⟨⟨c', ?_, ?_, 𝒢', fun i hi => ?_, hσ', fun i hi => ?_⟩, ?_⟩
  · show R ∈ spec (adjoinInv c.A (f : K))
    rw [(isNormalAffineChart_adjoinInv_and_spec_eq c.chart f.2 h0).2]; exact ⟨hmem, hfu⟩
  · exact hg.adjoin (S := {(f : K)⁻¹}) hinv (fun g hg' => by
      rw [Set.mem_singleton_iff.1 hg']; exact ⟨_, F.G.inv _ _ hf⟩)
  · have hi' : i ∈ c.C.xs \ Ud := hxs ▸ hi
    rw [hw]; exact hwt i (Finset.mem_sdiff.1 hi').1
  · have hi' : i ∈ c.C.xs \ Ud := hxs ▸ hi
    have hi2 := Finset.mem_sdiff.1 hi'
    exact ⟨hAR (c.xA i).2, fun hu => hi2.2 ((hUd_mem i).2 ⟨hi2.1, hu⟩)⟩
  · intro x hx
    obtain ⟨m, hm⟩ := (mem_adjoinInv_iff H.2 hHu.2.1).1 hx
    show x ∈ adjoinInv c.A (f : K)
    refine (mem_adjoinInv_iff f.2 h0).2 ⟨m, ?_⟩
    have e : (f : K) ^ m * x = (∏ i ∈ Ud, ((c.xA i : c.A) : K)) ^ m * ((H : K) ^ m * x) := by
      rw [hfK]; ring
    rw [e]
    exact c.A.mul_mem (c.A.pow_mem (c.A.prod_mem fun i _ => (c.xA i).2) _) hm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway

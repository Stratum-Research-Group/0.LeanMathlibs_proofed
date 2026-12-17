import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.BoundsOfRowReduction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.ChainRule
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.LinearTerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.SumsInImage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.TeichmullerForms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.Basic
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.AmbientRefinement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S'']
    [Algebra.FormallyEtale χ.S S''] [Algebra.EssFiniteType χ.S S'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_coord (i : Fin χ.n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ S'').coord i = algebraMap χ.S S'' (χ.C.coord i) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_fibreFunction : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ S'').equation p = algebraMap χ.S S'' (χ.C.equation p) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_coord, map_sub, map_mul, map_prod, map_pow, map_natCast]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.isPointLift_extendChart (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j₁ : χ.S →+* WittVector p O) (j'' : S'' →+* WittVector p O)
    (hj : j''.comp (algebraMap χ.S S'') = j₁) (τ₀ : Fin χ.n → O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j₁ τ₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ S'') j'' τ₀ := by
  refine ⟨fun i hi => ?_, h.2.1, h.2.2⟩
  obtain ⟨w, hw, e⟩ := h.1 i hi
  refine ⟨w, hw, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_coord, ← e, ← hj]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.linearPart_algebraMap (j₁ : χ.S →+* WittVector p O) (j'' : S'' →+* WittVector p O) (hj : j''.comp (algebraMap χ.S S'') = j₁)
    (Jg₁ : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (hJ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j₁ Jg₁)
    (J'' : S'' →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (hJ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ S'') j'' J'') (s : χ.S) (i : Fin χ.n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (algebraMap χ.S S'' s) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ s i := by
  have hjs : ∀ s, j'' (algebraMap χ.S S'' s) = j₁ s := fun s => by rw [← hj]; rfl
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.derivation_ext_of_coordinates χ.C j₁ (fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (algebraMap χ.S S'' s) i) (fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ s i)
    (fun x y => by simp only [map_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add _ _ _ _)
    (fun x y => by simp only [map_mul]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ''.1, hjs, hjs]; ring)
    (fun x y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add _ _ _ _)
    (fun x y => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ₁.1]; ring) (fun k => ?_) s
  have hν : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ S'').logCoordOrOne k = algebraMap χ.S S'' (χ.C.logCoordOrOne k) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    simp only [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ S'').xs = χ.C.xs from rfl]
    by_cases hk : k ∈ χ.C.xs
    · rw [if_pos hk, if_pos hk]; rfl
    · rw [if_neg hk, if_neg hk, map_one]
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (algebraMap χ.S S'' (χ.C.coord k)) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (χ.C.coord k) i
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_coord χ S'' k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_coordinate hJ'', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_coordinate hJ₁, hν, hjs]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.rowReduction_of_ambientRefinement (p : ℕ) [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientRefinementLocal.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.RowReductionAcrossCharts.{u} p := by
  intro V s π ι B hV I O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hS Jg₁ hJ₁
  obtain ⟨S'', _, _, _, _, Φ, j'', hj, hsd, φq, φ₁, hφq2, hφ₁, hsq⟩ := hR V s π B hV O Vp χ₁ χ₂ j₁ j₂ hs₁ hs₂ hc₁ hc₂ hS
  classical
  obtain ⟨τ₁, hL₁⟩ := hc₁.1
  have hL'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.isPointLift_extendChart χ₁ S'' Vp j₁ j'' hj τ₁ hL₁
  set ξ := j₁ (χ₁.C.equation p) with hξdef
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ := hc₁.2
  have hξ0 : ξ ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished Vp hξ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.isDomain_wittVector Vp
  have hjs : ∀ s, j'' (algebraMap χ₁.S S'' s) = j₁ s := fun s => by rw [← hj]; rfl
  have hFF'' : j'' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p) = ξ := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_fibreFunction, hjs]
  obtain ⟨J'', hJ''⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) χ₁.n S'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'') j'').1
  obtain ⟨Jg₂, hJ₂⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) χ₂.n χ₂.S χ₂.C j₂).1
  have hv : IsUnit (j'' Φ.v) := Φ.v_unit.map j''
  have hιF : j'' (Φ.Φ (χ₂.C.equation p)) = j'' Φ.v * ξ := by rw [Φ.map_relation, map_mul, hFF'']
  have hspan : Ideal.span {j₂ (χ₂.C.equation p)} = Ideal.span {ξ} := by
    rw [hsd.1]
    change Ideal.span {j'' (Φ.Φ (χ₂.C.equation p))} = _
    rw [hιF, Ideal.span_singleton_mul_left_unit hv]
  have hcong : ∀ s, j₂ s - j'' (Φ.Φ s) ∈ Ideal.span {ξ} := fun s => by
    have := hsd.2 s; rw [hspan] at this; exact this
  have hδex : ∀ s, ∃ d, j'' (Φ.Φ s) - j₂ s = ξ * d := fun s => by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hcong s)
    exact ⟨-d, by linear_combination hd⟩
  choose δ hδ using hδex
  have hδ' : ∀ s, (j''.comp Φ.Φ) s - j₂ s = ξ * δ s := hδ
  have hεex : ∀ l, ∃ e, δ (χ₂.C.coord l) = j₂ (χ₂.C.logCoordOrOne l) * e := fun l => by
    by_cases hl : l ∈ χ₂.C.xs
    · obtain ⟨τ₂, hL₂⟩ := hc₂.1
      have hc' : (j''.comp Φ.Φ) (χ₂.C.coord l) - j₂ (χ₂.C.coord l) ∈ Ideal.span {ξ} := by
        rw [hδ']; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_sub_eq_mul_of_teichmuller_form Vp hξ χ₂.C j₂ (j''.comp Φ.Φ) τ₂ hL₂ l hl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_teichmuller_mul_unit_of_coordinate Vp Φ j'' τ₁ hL'' l hl) hc'
      refine ⟨e, ?_⟩
      apply mul_left_cancel₀ hξ0
      rw [← hδ', he]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [if_pos hl]
    · exact ⟨δ (χ₂.C.coord l), by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [if_neg hl, map_one, one_mul]⟩
  choose ε hε using hεex
  have hW : Ring.inverse (j'' Φ.v) * j'' Φ.v = 1 := Ring.inverse_mul_cancel _ hv
  obtain ⟨u₂, hu₂⟩ := Ideal.mem_span_singleton'.mp
    (show j₂ (χ₂.C.equation p) ∈ Ideal.span {ξ} from hspan ▸ Ideal.subset_span rfl)
  have hWv : j'' Φ.v = u₂ + δ (χ₂.C.equation p) := by
    apply mul_left_cancel₀ hξ0
    have := hδ (χ₂.C.equation p)
    rw [hιF] at this
    linear_combination this - hu₂
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp
    (show ξ ∈ Ideal.span {j₂ (χ₂.C.equation p)} from hspan ▸ Ideal.subset_span rfl)
  have hwu : w * u₂ = 1 := by
    apply mul_left_cancel₀ hξ0
    linear_combination w * hu₂ + hw
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.chainMatrix Φ j'' J'' with hM
  set vi := Ring.inverse (j'' Φ.v) with hvi
  set q := Ideal.Quotient.mk (Ideal.span {ξ}) with hqdef
  have hqξ : q ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hqeq : ∀ x y, x - y ∈ Ideal.span {ξ} → q x = q y := fun x y h => Ideal.Quotient.eq.mpr h
  have hchain : ∀ x i, q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ x) i) = q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l * M l i) := fun x i =>
    hqeq _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_chain_rule_mod Φ j₂ j'' Jg₂ hJ₂ J'' hJ'' _ hcong x i)
  have hdel : ∀ x, q (δ x) = q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l * ε l) := fun x =>
    hqeq _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.difference_sub_linearTerm_mem_span χ₂.C j₂ (j''.comp Φ.Φ) hξ0 δ hδ' Jg₂ hJ₂ ε hε x)
  have hdF : ∀ i, q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p) i) = q vi * q (∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i) := fun i => by
    have hZ : q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ (χ₂.C.equation p)) i) = q (j'' Φ.v) * q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p) i) := by
      rw [Φ.map_relation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ''.1, hFF'', map_add, map_mul, map_mul, hqξ, mul_zero, add_zero]
    rw [← hchain, hZ, ← mul_assoc, ← map_mul, hW, map_one, one_mul]
  have hrow : ∀ x i, q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l * (M l i - vi * ε l * ∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i)) =
      q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l * M l i) - q vi * q (δ x) * q (∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i) := fun x i => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.sum_mul_sub_eq (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l) ε (fun l => M l i), hdel]
    simp only [map_sub, map_mul]
  have hWq : q vi * q (j'' Φ.v) = 1 := by rw [← map_mul, hW, map_one]
  have hWvq : q (j'' Φ.v) = q u₂ + q (δ (χ₂.C.equation p)) := by rw [hWv, map_add]
  have hwuq : q w * q u₂ = 1 := by rw [← map_mul, hwu, map_one]
  have hkey : ∀ Y : _ ⧸ Ideal.span {ξ}, q vi * Y - q w * (Y - q vi * q (δ (χ₂.C.equation p)) * Y) = 0 := fun Y => by
    linear_combination (q w * Y) * hWq + (-(q w) * q vi * Y) * hWvq + (-(q vi) * Y) * hwuq
  have hΦq : ∀ s, q (j'' (Φ.Φ s)) = q (j₂ s) := fun s => (hqeq _ _ (hcong s)).symm
  refine ⟨Jg₂, hJ₂, Matrix.of fun l i => M l i - vi * ε l * ∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i, w, hw.symm,
    fun i => ?_, fun g hg => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    show q _ = 0
    simp only [Matrix.of_apply]
    rw [map_sub, map_mul, hrow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.linearPart_algebraMap χ₁ S'' j₁ j'' hj Jg₁ hJ₁ J'' hJ'' (χ₁.C.equation p) i, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.extendChart_fibreFunction, hdF]
    exact hkey _
  obtain ⟨J₁, hJ₁e, hJ₁m⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_globalIdeal_comap_comp φ₁ χ₁.c I
  obtain ⟨J₂, hJ₂e, hJ₂m⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_globalIdeal_comap_comp φq χ₂.c I
  have hmap : (↑(J₁.map φ₁) : Set (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p})) = ↑(J₂.map φq) := by
    rw [← hJ₁m, ← hJ₂m, hsq]
  have hg'' : Ideal.Quotient.mk _ (algebraMap χ₁.S S'' g) ∈ J₂.map φq := by
    have h1 : φ₁ (Ideal.Quotient.mk _ g) ∈ J₁.map φ₁ :=
      Ideal.mem_map_of_mem _ (by rw [← SetLike.mem_coe, ← hJ₁e]; exact hg)
    have h2 : φ₁ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (algebraMap χ₁.S S'' g) := RingHom.congr_fun hφ₁ g
    rw [← SetLike.mem_coe, ← hmap, SetLike.mem_coe, ← h2]
    exact h1
  obtain ⟨K, f, z, hz, hfz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_sum_of_mem_map φq J₂ _ hg''
  choose hh hhz using fun k => Ideal.Quotient.mk_surjective (z k)
  choose bb hbb using fun k => Ideal.Quotient.mk_surjective (f k)
  have hφq : ∀ x, φq (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Φ.Φ x) := fun x => RingHom.congr_fun hφq2 x
  have hrel : algebraMap χ₁.S S'' g - ∑ k, bb k * Φ.Φ (hh k) ∈
      Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p} := by
    rw [← Ideal.Quotient.eq, hfz, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hhz k, ← hbb k, hφq, map_mul]
  obtain ⟨cc, hcc⟩ := Ideal.mem_span_singleton'.mp hrel
  have hmem : ∀ k, Ideal.Quotient.mk _ (hh k) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ₂.c) := fun k => by
    rw [hJ₂e, SetLike.mem_coe, hhz k]; exact hz k
  have hG : algebraMap χ₁.S S'' g = ∑ k, bb k * Φ.Φ (hh k) + cc * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p) := by
    linear_combination (-1 : S'') * hcc
  have hΦh : ∀ k, j'' (Φ.Φ (hh k)) = j₂ (hh k) + ξ * δ (hh k) := fun k => by linear_combination hδ (hh k)
  refine ⟨K, hh, fun k => j'' (bb k), fun k i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (bb k) i,
    w * (∑ k, j'' (bb k) * δ (hh k) + j'' cc), hmem, ?_, fun i => ?_⟩
  · have e := congrArg j'' hG
    rw [hjs] at e
    simp only [map_add, map_sum, map_mul, hFF'', hΦh] at e
    have hs : ∑ k, j'' (bb k) * (j₂ (hh k) + ξ * δ (hh k)) =
        ∑ k, j'' (bb k) * j₂ (hh k) + ξ * ∑ k, j'' (bb k) * δ (hh k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, hs]
    linear_combination (-(∑ k, j'' (bb k) * δ (hh k) + j'' cc)) * hw
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    show q _ = 0
    simp only [Matrix.of_apply]
    have hL : q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (algebraMap χ₁.S S'' g) i) =
        ∑ k, (q (j'' (bb k)) * q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh k) l * M l i) + q (j₂ (hh k)) * q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (bb k) i)) +
          q (j'' cc) * (q vi * q (∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i)) := by
      rw [hG, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_sum, map_add]
      congr 1
      · rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ''.1, map_add, map_mul, map_mul, hchain, hΦq]; ring
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ''.1, hFF'', map_add, map_mul, map_mul, hqξ, mul_zero, add_zero, hdF]
    have hS : q (∑ k, (j'' (bb k) * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh k) l *
        (M l i - vi * ε l * ∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i) + j₂ (hh k) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (bb k) i)) =
        ∑ k, (q (j'' (bb k)) * (q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (hh k) l * M l i) - q vi * q (δ (hh k)) *
          q (∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i)) + q (j₂ (hh k)) * q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (bb k) i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_mul, map_mul, hrow]
    have hX : q (∑ k, j'' (bb k) * δ (hh k)) = ∑ k, q (j'' (bb k)) * q (δ (hh k)) := by
      rw [map_sum]; simp only [map_mul]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.linearPart_algebraMap χ₁ S'' j₁ j'' hj Jg₁ hJ₁ J'' hJ'' g i, map_sub, map_sub, hL, hS, map_mul, hrow, map_mul, map_add,
      hX, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.sum_mul_sub_add_eq]
    linear_combination (∑ k, q (j'' (bb k)) * q (δ (hh k)) + q (j'' cc)) *
      hkey (q (∑ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) m * M m i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.jetChartIndependence_of_ambientRefinement (p : ℕ) [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientRefinementLocal.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsChartIndependent.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.jetChartIndependence_of_rowReduction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.rowReduction_of_ambientRefinement p hR)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependenceFromRefinement.AmbientRefinement

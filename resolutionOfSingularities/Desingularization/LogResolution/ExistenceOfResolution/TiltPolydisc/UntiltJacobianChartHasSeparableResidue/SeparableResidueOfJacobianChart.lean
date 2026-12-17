import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityModPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.EtaleDifferentials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.NoetherianLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.SeparableResidueOfJacobianChart
section
open IsLocalRing KaehlerDifferential
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.residue_separable_of_jacobian_chart (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K)
    (R : Subalgebra Λ K) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : K) (Del : S') (μ : Fin D.n → ℕ) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltJacobianChart V D T R C' L Lb A' σ' z δ f₀ Del μ)
    (hfin : D.algΛ.FiniteType) (hdom : IsDomain (D.S ⧸ Ideal.span {(p : D.S)})) :
    ∃ hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime,
      letI := hz
      (∀ s : D.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ s) = 0 ↔ s ∈ Ideal.span {(p : D.S)}) ∧
      ∀ b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))),
        ∃ f : Polynomial D.S, f.leadingCoeff ∉ Ideal.span {(p : D.S)} ∧
          (f.map ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z).comp L.Φ)).eval b = 0 ∧
          (f.map ((algebraMap _ (FractionRing
            (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))))).comp
            ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z).comp L.Φ))).Separable := by
  obtain ⟨⟨hP, -⟩, -, ⟨Mx, hMx, hdetM⟩, ⟨a, b, ha, hb, hab⟩, hμ, -, -⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, ⟨algΛ', hft', hcomp⟩, -, hpz, -, -, -, -, -, -, -, -, -, -, hz, hreg, hrsp⟩ := hP
  refine ⟨hz, ?_⟩
  obtain ⟨hΛd, hΛn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.localization_of_int_domain_noetherian Λ K M0
  set Q := S' ⧸ Ideal.span {(p : S')}
  set P := z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))
  set B := Localization.AtPrime P
  have hBd : IsDomain B := _root_.IsRegularLocalRing.isDomain B
  letI : Algebra Λ D.S := D.algΛ.toAlgebra
  letI : Algebra Λ S' := algΛ'.toAlgebra
  have hΦc : ∀ c : Λ, L.Φ (algebraMap Λ D.S c) = algebraMap Λ S' c := fun c => by
    change L.Φ (D.algΛ c) = algΛ' c
    rw [← hcomp]; rfl
  let Φ : D.S →ₐ[Λ] S' := { L.Φ with commutes' := hΦc }
  have hβc : ∀ c : Λ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (algebraMap Λ S' c) = algebraMap Λ B c := fun c => by
    rw [IsScalarTower.algebraMap_apply Λ Q B]; rfl
  let β : S' →ₐ[Λ] B := { _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z with commutes' := hβc }
  have hβ : ∀ y : S', β y = algebraMap Q B (Ideal.Quotient.mk _ y) := fun _ => rfl
  have hpzle : Ideal.span {(p : S')} ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hpz)
  have hnotP : ∀ y : S', y ∉ z → Ideal.Quotient.mk (Ideal.span {(p : S')}) y ∈ P.primeCompl := fun y hy h =>
    hy ((Ideal.mem_quotient_iff_mem hpzle).1 h)
  have hβU : ∀ y : S', y ∉ z → IsUnit (β y) := fun y hy => by
    rw [hβ]; exact IsLocalization.map_units B (⟨_, hnotP y hy⟩ : P.primeCompl)
  have hβp : β (p : S') = 0 := by
    rw [hβ, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (p : S')), map_zero]
  set xp : S' := ∏ l ∈ C'.xs, C'.coord l
  have hxp : β xp ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
    obtain ⟨hmem, hli⟩ := hrsp
    have hl' : l ∈ Set.range (C'.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
    obtain ⟨i, rfl⟩ := hl'
    intro h0
    apply hli.ne_zero i
    have : (⟨_, hmem i⟩ : maximalIdeal B) = 0 := Subtype.ext h0
    rw [this, map_zero]
  set Bx := Localization.Away (β xp)
  let g : S' →ₐ[Λ] Bx := (IsScalarTower.toAlgHom Λ B Bx).comp β
  have hg : ∀ y : S', g y = algebraMap B Bx (β y) := fun _ => rfl
  have hxpU : IsUnit (g xp) := IsLocalization.Away.algebraMap_isUnit (β xp)
  have htU : ∀ l ∈ C'.xs, IsUnit (g (C'.coord l)) := fun l hl =>
    isUnit_of_dvd_unit (map_dvd g (Finset.dvd_prod_of_mem _ hl)) hxpU
  have hzU : ∀ y : S', y ∉ z → IsUnit (g y) := fun y hy => by rw [hg]; exact (hβU y hy).map _
  have hp0 : ∀ y ∈ Ideal.span {(p : S')}, g y = 0 := by
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, hg (p : S'), hβp, map_zero, mul_zero]
  have hμU : IsUnit (g (∏ l, C'.coord l ^ μ l)) := by
    rw [map_prod g]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.isUnit_finset_prod _ _ fun l _ => ?_
    by_cases hl : l ∈ C'.xs
    · rw [map_pow]; exact (htU l hl).pow _
    · rw [hμ l hl, pow_zero, map_one]; exact isUnit_one
  have hDelU : IsUnit (g Del) := by
    have e := hp0 _ hab
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at e
    have : IsUnit (g Del * g a) := by rw [e]; exact hμU.mul (hzU b hb)
    exact isUnit_of_mul_isUnit_left this
  have hνU : IsUnit (g (∏ k, C'.logCoordOrOne k)) := by
    rw [map_prod g]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.isUnit_finset_prod _ _ fun k _ => ?_
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hk
    · exact htU k hk
    · rw [map_one]; exact isUnit_one
  have hΦνU : IsUnit (g (∏ i, L.Φ (D.C.logCoordOrOne i))) := by
    rw [map_prod g]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.isUnit_finset_prod _ _ fun i _ => ?_
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hi
    · rw [L.hx i hi, map_mul g, map_prod g]
      refine IsUnit.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.isUnit_finset_prod _ _ fun l _ => ?_) ((L.u_unit i).map g)
      by_cases hl : l ∈ C'.xs
      · rw [map_pow]; exact (htU l hl).pow _
      · rw [L.a_zero i l hl, pow_zero, map_one]; exact isUnit_one
    · rw [map_one, map_one]; exact isUnit_one
  have hdetU : IsUnit (g Mx.det) := by
    have : IsUnit (g Mx.det * g (∏ k, C'.logCoordOrOne k)) := by
      rw [← map_mul, hdetM, map_mul]; exact hDelU.mul hΦνU
    exact isUnit_of_mul_isUnit_left this
  have hE' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordinates_formallyEtale_finiteType.{u} Λ M0 D.n S' C' hft'
  have hEs := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordinates_formallyEtale_finiteType.{u} Λ M0 D.n D.S D.C hfin
  have hgen : ∀ y : Bx, ∃ s m : S', IsUnit (g m) ∧ g m * y = g s := by
    intro y
    obtain ⟨⟨b', ⟨_, k, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (β xp)) y
    obtain ⟨⟨q, ⟨q2, hq2⟩⟩, hb'⟩ := IsLocalization.surj P.primeCompl b'
    obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨m0, rfl⟩ := Ideal.Quotient.mk_surjective q2
    have hm0 : m0 ∉ z := fun h => hq2 (Ideal.mem_map_of_mem _ h)
    refine ⟨s0, m0 * xp ^ k, ?_, ?_⟩
    · rw [map_mul, map_pow]; exact (hzU m0 hm0).mul (hxpU.pow k)
    · simp only at hy hb'
      calc g (m0 * xp ^ k) * y = algebraMap B Bx (β m0) * (y * algebraMap B Bx (β xp ^ k)) := by
            simp only [map_mul, map_pow, hg]; ring
        _ = algebraMap B Bx (b' * β m0) := by rw [hy, map_mul]; ring
        _ = g s0 := by rw [hβ m0, hb']; rfl
  have hspan_t' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.span_eq_top_of_etale C'.coord g hE'.1 hgen
  have hdetU' : IsUnit (Mx.map g).det := by
    rw [show Mx.map g = (g.toRingHom).mapMatrix Mx from rfl, ← RingHom.map_det]; exact hdetU
  have hspan : Submodule.span Bx (Set.range fun i =>
      KaehlerDifferential.D Λ Bx (algebraMap B Bx (β (L.Φ (D.C.coord i))))) = ⊤ := by
    rw [eq_top_iff, ← hspan_t', Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hw : ∀ i, KaehlerDifferential.D Λ Bx (algebraMap B Bx (β (L.Φ (D.C.coord i)))) =
        ∑ k, (Mx.map g) i k • KaehlerDifferential.D Λ Bx (g (C'.coord k)) := by
      intro i
      have := congrArg (KaehlerDifferential.map ℤ Λ S' Bx) (hMx i)
      rw [KaehlerDifferential.map_D, map_sum] at this
      refine this.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Bx (Mx i k)]
      rfl
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.mem_span_of_invertible_matrix _ _ (Mx.map g) hw hdetU' k
  have hM : ∃ M : Submonoid S', (∀ m ∈ M, IsUnit (β m)) ∧ (∀ b : B, ∃ y : S', ∃ m ∈ M, β m * b = β y) ∧
      ∀ y, β y = 0 ↔ ∃ m ∈ M, m * y ∈ Ideal.span {Φ (p : D.S)} := by
    refine ⟨P.primeCompl.comap (Ideal.Quotient.mk _), fun m hm => ?_, fun b0 => ?_, fun y => ?_⟩
    · exact IsLocalization.map_units B (⟨_, hm⟩ : P.primeCompl)
    · obtain ⟨⟨q, ⟨q2, hq2⟩⟩, hb'⟩ := IsLocalization.surj P.primeCompl b0
      obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨m0, rfl⟩ := Ideal.Quotient.mk_surjective q2
      exact ⟨s0, m0, hq2, by rw [mul_comm]; exact hb'⟩
    · rw [map_natCast, hβ, IsLocalization.map_eq_zero_iff P.primeCompl B]
      constructor
      · rintro ⟨⟨q2, hq2⟩, hq⟩
        obtain ⟨m0, rfl⟩ := Ideal.Quotient.mk_surjective q2
        refine ⟨m0, hq2, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hq
      · rintro ⟨m0, hm0, hq⟩
        exact ⟨⟨_, hm0⟩, by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 hq⟩
  have hβE : β (Φ (p : D.S)) = 0 := by rw [map_natCast]; exact hβp
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartKernelAndSeparabilityModPrime p Λ D.n D.S S' B (fun i => L.Φ (D.C.coord i)) C'.coord Φ D.C.coord (p : D.S) β xp hEs.1 hEs.2 hE'.1 hE'.2
    (fun i => rfl) rfl hdom hβE hM hxp hspan

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.SeparableResidueOfJacobianChart

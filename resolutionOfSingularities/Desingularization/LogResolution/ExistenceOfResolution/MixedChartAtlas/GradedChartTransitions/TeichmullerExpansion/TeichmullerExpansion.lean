import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformationsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Identities
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
section

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.exists_teichmuller_add (u : WittVector p O) :
    ∃ (u₀ : O) (z : WittVector p O), u = WittVector.teichmuller p u₀ + z * (p : WittVector p O) := by
  obtain ⟨z, hz⟩ := (WittVector.frobenius_bijective p O).2 (WittVector.mk p fun n => u.coeff (n + 1))
  refine ⟨u.coeff 0, z, ?_⟩
  conv_lhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion.eq_teichmuller_add_verschiebung u]
  rw [← hz, WittVector.verschiebung_frobenius]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.isDistinguished_unit_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {u ξ : WittVector p O} (hu : IsUnit u) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (u * ξ) := by
  obtain ⟨a, w, ha, hw, rfl⟩ := hξ
  obtain ⟨u₀, z, hu'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.exists_teichmuller_add u
  have huw := hu.mul hw
  have hunit : IsUnit (z * WittVector.teichmuller p a + u * w) := by
    have e : z * WittVector.teichmuller p a + u * w =
        (u * w) * (1 + WittVector.teichmuller p a * (z * (huw.unit⁻¹ : (WittVector p O)ˣ))) := by
      have h1 : (u * w) * ((huw.unit⁻¹ : (WittVector p O)ˣ) : WittVector p O) = 1 := huw.mul_val_inv
      linear_combination (-(WittVector.teichmuller p a * z)) * h1
    rw [e]
    exact huw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V a ha _)
  refine ⟨u₀ * a, z * WittVector.teichmuller p a + u * w, ?_, hunit, ?_⟩
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) ha
  · rw [map_mul, hu']
    ring

end

section

universe u w w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.lifts_points {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LiftsPoints V G := by
  intro _ hN j τ₀ β hj _ _
  obtain ⟨J', hJ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S C j).1
  obtain ⟨JB, hJB⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) nB SB CB (j.comp B.L.Φ)).1
  obtain ⟨⟨τB, hB, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality V nB SB n S CB C B.L j τ₀ J' JB hj hJ' hJB
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N (j.comp B.L.Φ) τB hB
  set c := (∏ i, τB i ^ CB.α i) ^ N with hc
  have hne : c ≠ 0 := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_ne_zero V CB _ τB hB N (by rw [← hc, h, map_zero])
  have hlt : V.v c < 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB _ τB hB N hN
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p c}
  have hI : IsAdicComplete I (WittVector p O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V _ hne hlt
  have hT : j (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) ∈ I := Ideal.mem_span_singleton.mpr ⟨(W : WittVector p O), hW⟩
  let e₁ : MvPolynomial (Fin nB) S →+* S₁ := MvPolynomial.eval₂Hom G.ι₁ G.bv
  let φ : MvPolynomial (Fin nB) S →+* WittVector p O :=
    MvPolynomial.eval₂Hom j (fun b => WittVector.teichmuller p (β b))
  let _ : Algebra (MvPolynomial (Fin nB) S) S₁ := e₁.toAlgebra
  let _ : Algebra (MvPolynomial (Fin nB) S) (WittVector p O) := φ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin nB) S) S₁ := G.etale
  have : IsAdicComplete I (WittVector p O) := hI
  let II : Ideal (MvPolynomial (Fin nB) S) :=
    Ideal.span (Set.range fun i => MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * (MvPolynomial.X i : MvPolynomial (Fin nB) S))
  have hII : II ≤ RingHom.ker ((Ideal.Quotient.mk I).comp φ) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
    simp only [φ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    exact I.mul_mem_right _ hT
  let q : (MvPolynomial (Fin nB) S ⧸ II) →+* WittVector p O ⧸ I :=
    Ideal.Quotient.lift II ((Ideal.Quotient.mk I).comp φ) (fun a ha => hII ha)
  let η₀ : S₁ →+* WittVector p O ⧸ I := q.comp G.r
  have hη₀ : ∀ y, η₀ (e₁ y) = Ideal.Quotient.mk I (φ y) := fun y => by
    have h := RingHom.congr_fun G.hr y
    simp only [RingHom.comp_apply] at h
    change q (G.r (e₁ y)) = _
    rw [show G.r (e₁ y) = Ideal.Quotient.mk II y from h]
    exact Ideal.Quotient.lift_mk _ _ _
  let f : S₁ →ₐ[MvPolynomial (Fin nB) S] WittVector p O ⧸ I :=
    { η₀ with commutes' := fun y => hη₀ y }
  obtain ⟨g, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  let J : S₁ →+* WittVector p O := g.toRingHom
  have hJe : ∀ y, J (e₁ y) = φ y := fun y => g.commutes y
  have hJs : ∀ s, J (G.ι₁ s) = j s := fun s => by
    have h := hJe (MvPolynomial.C s)
    simpa [e₁, φ] using h
  have hJb : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b) := fun b => by
    have h := hJe (MvPolynomial.X b)
    simpa [e₁, φ] using h
  have hJι : J.comp G.ι₁ = j := RingHom.ext hJs
  have hmemI : ∀ sB, J (G.ψ sB) - j (B.L.Φ sB) ∈ I := fun sB => by
    have hle : Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i) ≤ I.comap J := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, hJs, hJb]
      exact I.mul_mem_right _ hT
    have h := hle (G.hψΦ sB)
    rw [Ideal.mem_comap, map_sub, hJs] at h
    exact h
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j.comp B.L.Φ) (J.comp G.ψ) := by
    intro sB
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hmemI sB)
    change V.v (WittVector.constantCoeff (J (G.ψ sB) - j (B.L.Φ sB))) < 1
    rw [← hd, map_mul]
    have e : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
      WittVector.teichmuller_coeff_zero (p := p) _
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hlt
  have hmt : ∀ i, (J.comp G.ψ) (CB.coord i) = (j.comp B.L.Φ) (CB.coord i) + (j.comp B.L.Φ) (CB.logCoordOrOne i) *
      (j.comp B.L.Φ) (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i) := fun i => by
    simp only [RingHom.comp_apply]
    rw [G.hψ i, map_add, map_mul, map_mul, hJs, hJs, hJs, hJb]
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB (J.comp G.ψ) τB := by
    refine ⟨fun i hi => ?_, hB.2.1, hB.2.2⟩
    obtain ⟨w, hw, he⟩ := hB.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p c * ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [hmt i, hW]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    rw [if_pos hi, he]
    ring
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB (J.comp G.ψ) τB hlift
  obtain ⟨v₀, hv₀, hFF⟩ := G.baseEquation_eq_unit_mul
  have hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (J v₀ * J G.FFn) := by
    rw [← map_mul, ← hFF]
    exact hD
  have hFFn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (J G.FFn) := by
    have hu := hv₀.map J
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.isDistinguished_unit_mul V (hu.unit⁻¹).isUnit hD'
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h
  exact ⟨J, hJι, hJb, hFFn, hsc, hmt⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion

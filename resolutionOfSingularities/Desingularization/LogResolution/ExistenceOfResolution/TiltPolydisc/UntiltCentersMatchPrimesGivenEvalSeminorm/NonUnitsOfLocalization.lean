import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.CoordinateNonvanishing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.NonUnitsOfLocalization
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.untiltNorm_lt_one_iff (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ : S →+* O}
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s) < 1 ↔ V.v (τ s) < 1 := by
  obtain ⟨hT, hmul, hadd, hmem, -, -, -, -, -, hunit, -⟩ := hN _ hd
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j s - WittVector.teichmuller p (τ s)) < 1 :=
    ((hmem _ _).2 (hc.2.2 s)).trans_lt hc.1.2
  have hneg : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) x := fun x => by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  constructor
  · intro h
    rw [← hT]
    have := hadd (-(j s - WittVector.teichmuller p (τ s))) (j s)
    rw [show -(j s - WittVector.teichmuller p (τ s)) + j s = WittVector.teichmuller p (τ s) by ring]
      at this
    exact this.trans_lt (max_lt (by rwa [hneg]) h)
  · intro h
    have := hadd (j s - WittVector.teichmuller p (τ s)) (WittVector.teichmuller p (τ s))
    rw [sub_add_cancel] at this
    exact this.trans_lt (max_lt h1 (by rwa [hT]))
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff {A₀ : Subalgebra k K} {q : Ideal A₀} (hq : q.IsPrime) (a : A₀) :
    (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ q) ↔ a ∈ q := by
  constructor
  · rintro ⟨-, hnu⟩
    by_contra ha
    exact hnu ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt A₀ q a.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.coe_ne_zero_of_not_mem ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.inv_mem_localizationAt ha⟩
  · intro ha
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt A₀ q a.2, ?_⟩
    rintro ⟨-, h0, hinv⟩
    obtain ⟨x, b, hb, hx⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.mem_localizationAt_iff hq).1 hinv
    apply hb
    have hb0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.coe_ne_zero_of_not_mem hb
    have e : (b : K) = (a : K) * x := by
      rw [eq_div_iff hb0] at hx
      rw [← hx, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    have hbe : b = a * x := Subtype.ext (by rw [e]; rfl)
    rw [hbe]; exact q.mul_mem_right x ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.spec_eq_of_nonUnitsIn_iff {A₀ R R' : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀)
    (h : ∀ a : A₀, (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R') : R = R' := by
  obtain ⟨q, hq, rfl⟩ := hR
  obtain ⟨q', hq', rfl⟩ := hR'
  have : q = q' := by ext a; rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff hq, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff hq', h]
  rw [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.le_of_mem_spec {A₀ R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) : A₀ ≤ R := by
  obtain ⟨q, -, rfl⟩ := hR; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt A₀ q
end

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] {S' : Type u} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.apply_eq_of_ker_eq_span_p {B : Type u} [CommRing B] (σ' : S' →+* B) (hk : RingHom.ker σ' = Ideal.span {(p : S')})
    (τ₂ : S' →+* O) {x y : S'} (h : σ' x = σ' y) : τ₂ x = τ₂ y := by
  have : x - y ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [hk, Ideal.mem_span_singleton'] at this
  obtain ⟨c, hc⟩ := this
  have h2 := congrArg τ₂ hc
  rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, map_sub] at h2
  exact sub_eq_zero.1 h2.symm

include V in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.apply_ne_zero_of_eq_pow_mul_unit (A' : Subalgebra kb Kb) (σ' : S' →+* A') (hs : Function.Surjective σ')
    (hk : RingHom.ker σ' = Ideal.span {(p : S')}) (τ₂ : S' →+* O) (f₀ : Kb) (e : S')
    (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' e : A') : Kb)}) (hτe : τ₂ e ≠ 0) (u : Kb) (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u) (m : ℕ)
    (s₁ : S') (h1 : ((σ' s₁ : A') : Kb) = f₀ ^ m * u) : τ₂ s₁ ≠ 0 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have hker : RingHom.ker σ' ≤ RingHom.ker τ₂ := fun x hx => by
    rw [RingHom.mem_ker]
    rw [RingHom.mem_ker] at hx
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.apply_eq_of_ker_eq_span_p σ' hk τ₂ (x := x) (y := 0) (by rw [hx, map_zero])
    rwa [map_zero] at this
  set T := (σ'.liftOfSurjective hs) ⟨τ₂, hker⟩
  have hT : ∀ x, T (σ' x) = τ₂ x := fun x => σ'.liftOfSurjective_comp_apply hs ⟨τ₂, hker⟩ x
  have hf : f₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' e : A') : Kb)} := by rw [← he]; exact Submodule.subset_span rfl
  have he' : ((σ' e : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by rw [he]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 he'
  rw [Subalgebra.smul_def, smul_eq_mul] at hc hc'
  have hne : ((σ' e : A') : Kb) ≠ 0 := by
    intro h0
    apply hτe
    rw [← hT, show σ' e = 0 from Subtype.ext h0, map_zero]
  have hcc : c' * c = 1 := Subtype.ext (by
    have : ((c' : Kb) * c) * (σ' e : Kb) = 1 * (σ' e : Kb) := by rw [mul_assoc, hc, hc', one_mul]
    have := mul_right_cancel₀ hne this
    simpa using this)
  have hTc : IsUnit (T c) := IsUnit.of_mul_eq_one (T c') (by rw [← map_mul, mul_comm, hcc, map_one])
  have hu' : (⟨u, hu.1⟩ : A') * ⟨u⁻¹, hu.2.2⟩ = 1 := Subtype.ext (by
    show u * u⁻¹ = 1
    exact mul_inv_cancel₀ hu.2.1)
  have hTu : IsUnit (T ⟨u, hu.1⟩) :=
    IsUnit.of_mul_eq_one (T ⟨u⁻¹, hu.2.2⟩) (by rw [← map_mul, hu', map_one])
  have hs1 : σ' s₁ = (c * σ' e) ^ m * ⟨u, hu.1⟩ := Subtype.ext (by
    rw [h1]
    show f₀ ^ m * u = ((c : Kb) * (σ' e : Kb)) ^ m * u
    rw [hc])
  rw [← hT, hs1, map_mul, map_pow, map_mul, hT]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hTc.ne_zero hτe)) hTu.ne_zero

variable [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.tiltPoint_eval_eq_of_mul_eq (A' : Subalgebra kb Kb) (σ' : S' →+* A') (hk : RingHom.ker σ' = Ideal.span {(p : S')})
    (τ₂ : S' →+* O) (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (s' : S') (a a₁ : Kb) (ha : a ∈ τQ.R) (ha₁ : a₁ ∈ τQ.R) (sa s₁ : S')
    (hsa : ((σ' sa : A') : Kb) = a) (hs₁ : ((σ' s₁ : A') : Kb) = a₁)
    (hηa : τQ.η ⟨a, ha⟩ = algebraMap O _ (τ₂ sa)) (hηa₁ : τQ.η ⟨a₁, ha₁⟩ = algebraMap O _ (τ₂ s₁))
    (hne : τ₂ s₁ ≠ 0) (hform : a₁ * ((σ' s' : A') : Kb) = a) :
    ∃ h : ((σ' s' : A') : Kb) ∈ τQ.R, τQ.η ⟨_, h⟩ = algebraMap O _ (τ₂ s') := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have hinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O _
  have hη0 : τQ.η ⟨a₁, ha₁⟩ ≠ 0 := by rw [hηa₁]; exact (map_ne_zero_iff _ hinj).2 hne
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn τQ.R a₁ := by
    by_contra h
    exact hη0 ((τQ.ker _).2 h)
  have ha₁0 : a₁ ≠ 0 := hU.2.1
  have hmem : ((σ' s' : A') : Kb) ∈ τQ.R := by
    have : ((σ' s' : A') : Kb) = a * a₁⁻¹ := by rw [← hform]; field_simp
    rw [this]; exact mul_mem ha hU.2.2
  refine ⟨hmem, ?_⟩
  have hprod : (⟨a₁, ha₁⟩ : τQ.R) * ⟨_, hmem⟩ = ⟨a, ha⟩ := Subtype.ext (by
    show a₁ * ((σ' s' : A') : Kb) = a
    exact hform)
  have hker' : τ₂ s₁ * τ₂ s' = τ₂ sa := by
    rw [← map_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.apply_eq_of_ker_eq_span_p σ' hk τ₂ (Subtype.ext (by rw [map_mul, MulMemClass.coe_mul, hs₁, hsa, hform]))
  have := congrArg τQ.η hprod
  rw [map_mul, hηa₁, hηa, ← hker', map_mul] at this
  exact mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 hne) this
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.NonUnitsOfLocalization

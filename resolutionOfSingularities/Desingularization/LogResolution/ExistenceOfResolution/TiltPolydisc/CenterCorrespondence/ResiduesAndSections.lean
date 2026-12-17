import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.UntiltNormArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResiduesAndSections
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_lift_sub_lt_one_iff {S' : Type u} [CommRing S'] {jP jQ : S' →+* WittVector p O} {σP σQ : S' →+* O}
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (hnP : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jP s - WittVector.teichmuller p (σP s)) < 1)
    (hnQ : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jQ s - WittVector.teichmuller p (σQ s)) < 1) (s : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jQ s - jP s) < 1 ↔ V.v (σQ s - σP s) < 1 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_teichmuller_sub_lt_one_iff V hξ]
  constructor
  · intro h
    have e : WittVector.teichmuller p (σQ s) - WittVector.teichmuller p (σP s) =
        (jQ s - jP s) - (jQ s - WittVector.teichmuller p (σQ s)) +
          (jP s - WittVector.teichmuller p (σP s)) := by ring
    rw [e]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one V hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_lt_one V hξ h (hnQ s)) (hnP s)
  · intro h
    have e : jQ s - jP s = (jQ s - WittVector.teichmuller p (σQ s)) -
        (jP s - WittVector.teichmuller p (σP s)) +
          (WittVector.teichmuller p (σQ s) - WittVector.teichmuller p (σP s)) := by ring
    rw [e]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_add_lt_one V hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_lt_one V hξ (hnQ s) (hnP s)) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltFieldNorm_algebraMap_mk (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V X.ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ) (Ideal.Quotient.mk (Ideal.span {X.ξ}) x)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ x := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V X.ξ X.dist
  rw [hC.2.2.2.2.2.1, hC.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.sections_close_of_residues_close {R : Subalgebra Λ K} {S' : Type u} [CommRing S'] {A' : Subalgebra Λ K} (σ' : S' →+* A')
    (hAR : A' ≤ R) (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hPR : R ≤ P.R) (hQR : R ≤ Q.R) {jP jQ : S' →+* WittVector p O}
    {σP σQ : S' →+* O}
    (hidP : ∀ s (h : ((σ' s : A') : K) ∈ P.R),
      P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (jP s)))
    (hidQ : ∀ s (h : ((σ' s : A') : K) ∈ Q.R),
      Q.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) (jQ s)))
    (hnP : ∀ ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jP s - WittVector.teichmuller p (σP s)) < 1)
    (hnQ : ∀ ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jQ s - WittVector.teichmuller p (σQ s)) < 1)
    (hres : ∀ f (hP : f ∈ P.R) (hQ : f ∈ Q.R), f ∈ R → ∀ a : WittVector p O,
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) a) = P.η ⟨f, hP⟩ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) a)) < 1)
    (s : S') : V.v (σQ s - σP s) < 1 := by
  have hf : ((σ' s : A') : K) ∈ R := hAR (σ' s).2
  have h := hres _ (hPR hf) (hQR hf) hf (jP s) (hidP s _).symm
  rw [hidQ s, ← map_sub, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltFieldNorm_algebraMap_mk] at h
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_lift_sub_lt_one_iff V Q.dist (hnP _ Q.dist) (hnQ _ Q.dist) s).1 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.residues_close_of_sections_close {R : Subalgebra Λ K} {S' : Type u} [CommRing S'] {A' : Subalgebra Λ K} (σ' : S' →+* A')
    (hAR : A' ≤ R) (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hPR : R ≤ P.R) (hQR : R ≤ Q.R) {jP jQ : S' →+* WittVector p O}
    {σP σQ : S' →+* O}
    (hidP : ∀ s (h : ((σ' s : A') : K) ∈ P.R),
      P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (jP s)))
    (hidQ : ∀ s (h : ((σ' s : A') : K) ∈ Q.R),
      Q.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) (jQ s)))
    (hnP : ∀ ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jP s - WittVector.teichmuller p (σP s)) < 1)
    (hnQ : ∀ ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jQ s - WittVector.teichmuller p (σQ s)) < 1)
    (hrep : ∀ f ∈ R, ∃ s m : S', V.v (σQ m) = 1 ∧ f * ((σ' m : A') : K) = ((σ' s : A') : K))
    (hM : ∀ s, V.v (σQ s - σP s) < 1) :
    ∀ f (hP : f ∈ P.R) (hQ : f ∈ Q.R), f ∈ R → ∀ a : WittVector p O,
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) a) = P.η ⟨f, hP⟩ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) a)) < 1 := by
  intro f hP hQ hfR a ha
  obtain ⟨s, m, hm1, hfm⟩ := hrep f hfR
  have hmR : ((σ' m : A') : K) ∈ R := hAR (σ' m).2
  have hsR : ((σ' s : A') : K) ∈ R := hAR (σ' s).2
  have hCP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  have hCQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V Q.ξ Q.dist
  haveI := hCP.2.1
  have hPe : P.η ⟨f, hP⟩ * P.η ⟨_, hPR hmR⟩ = P.η ⟨_, hPR hsR⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hfm
  rw [← ha, hidP, hidP, ← map_mul, ← map_mul] at hPe
  have hPe' := IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) hPe
  rw [Ideal.Quotient.eq] at hPe'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hPe'
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (a * jP m - jP s) < 1 := by
    rw [← hc]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_mul_lt_one V Q.dist c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_distinguished_lt_one V Q.dist P.dist)
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (Q.η ⟨_, hQR hmR⟩) = 1 := by
    rw [hidQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltFieldNorm_algebraMap_mk]
    have hT := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) Q.ξ Q.dist).1 (σQ m)
    rw [hm1] at hT
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) Q.dist _ _ (by rw [hT]; exact hnQ _ Q.dist m), hT]
  have hQe : Q.η ⟨f, hQ⟩ * Q.η ⟨_, hQR hmR⟩ = Q.η ⟨_, hQR hsR⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hfm
  have key : (Q.η ⟨f, hQ⟩ - algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) a)) *
      Q.η ⟨_, hQR hmR⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) (jQ s - a * jQ m)) := by
    rw [sub_mul, hQe, hidQ, hidQ]
    simp only [map_sub, map_mul]
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ)
      (Ideal.Quotient.mk (Ideal.span {Q.ξ}) a)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (jQ s - a * jQ m) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltFieldNorm_algebraMap_mk V Q, ← key, hCQ.2.2.1, hu, mul_one]
  rw [h2]
  have e : jQ s - a * jQ m = (jQ s - jP s) - (a * jP m - jP s) - a * (jQ m - jP m) := by ring
  rw [e]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_lt_one V Q.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_lt_one V Q.dist ?_ h1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_mul_lt_one V Q.dist a ?_)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_lift_sub_lt_one_iff V Q.dist (hnP _ Q.dist) (hnQ _ Q.dist) s).2 (hM s)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_lift_sub_lt_one_iff V Q.dist (hnP _ Q.dist) (hnQ _ Q.dist) m).2 (hM m)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResiduesAndSections

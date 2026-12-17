import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildDivisorData
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildInclusion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.OddIdealDivision
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreStepLinks
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.inv_coordinateScale_mem {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)}
    (hCS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    {τ : Fin r → FractionRing A}
    (hu : ∀ D, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ S ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ S)
    (E : Fin r) : (τ E)⁻¹ ∈ C := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCS ?_
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.coordinate_mul_coordinate_mul_single]
  exact S.mul_mem (hu E).2.2.2 (S.mul_mem (hu E).2.2.2 (hu E).2.2.1)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.divisorIdeal_le_iff_inv_mem {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)}
    (hCS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    {cS : FractionRing A} {nS : Fin r → ℤ} {τ : Fin r → FractionRing A}
    (hc : cS ≠ 0) (hπ : AddMonoidAlgebra.single nS cS ∈ S)
    (hu : ∀ D, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ S ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ S)
    (E : Fin r) {p : C} (hp : AddMonoidAlgebra.single 0 (p : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ cS nS)
    (Q : Ideal C) [hQ : Q.IsPrime] (hpQ : p ∉ Q) :
    (∀ x : C, (∃ h : AddMonoidAlgebra.single 0 (x : FractionRing A) ∈ S, (⟨_, h⟩ : S) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal E S cS nS) → x ∈ Q) ↔
      (⟨(τ E)⁻¹, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.inv_coordinateScale_mem hCS hu E⟩ : C) ∈ Q := by
  have hT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS ∈ S := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem (fun D => (hu D).1) S (fun D => ⟨(hu D).2.1, (hu D).2.2.1⟩) nS
  have hπT : (AddMonoidAlgebra.single nS cS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS =
      AddMonoidAlgebra.single 0 (p : FractionRing A) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist, hp]; rfl
  constructor
  · intro hJ
    refine hJ _ ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCS (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.inv_coordinateScale_mem hCS hu E), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_divisorIdeal_iff E (hu E).2.2.2]
    refine ⟨1, one_pos, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E * AddMonoidAlgebra.single (-(2 • Pi.single E 1)) (τ E)⁻¹,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (S.mul_mem (hu E).2.2.2 (hu E).2.2.1), ?_⟩
    show (AddMonoidAlgebra.single 0 (τ E)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 1 = _
    rw [pow_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.coordinate_mul_coordinate_mul_single]
  · intro hyQ x hx
    obtain ⟨hxS, hxm⟩ := hx
    obtain ⟨N, hN, c, hcS, M, he⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow hc hπ E (hu E).2.2.2 _).1 hxm
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow] at he
    have he' : (AddMonoidAlgebra.single 0 (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ N *
        (AddMonoidAlgebra.single nS cS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E * c := he
    have hc' : c = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate E * (AddMonoidAlgebra.single 0 (x : FractionRing A) ^ N *
        AddMonoidAlgebra.single nS cS ^ M) := by
      rw [he', ← mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_coordinate, one_mul]
    have e1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial E (τ E) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2 = AddMonoidAlgebra.single 0 (τ E) := by
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate
      rw [sq, single_mul_single, single_mul_single, mul_one, mul_one]
      congr 1
      rw [two_nsmul]; abel
    have hw : AddMonoidAlgebra.single 0 (τ E * (x : FractionRing A) ^ (2 * N) * (p : FractionRing A) ^ M) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial E (τ E) * c ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS ^ M := by
      rw [hc']
      calc AddMonoidAlgebra.single 0 (τ E * (x : FractionRing A) ^ (2 * N) * (p : FractionRing A) ^ M)
          = AddMonoidAlgebra.single 0 (τ E) * (AddMonoidAlgebra.single 0 (x : FractionRing A) ^ N) ^ 2 *
              (AddMonoidAlgebra.single 0 (p : FractionRing A)) ^ M := by
            simp only [single_pow, single_mul_single, smul_zero, add_zero]
            congr 1; ring
        _ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial E (τ E) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2) *
              (AddMonoidAlgebra.single 0 (x : FractionRing A) ^ N) ^ 2 *
              ((AddMonoidAlgebra.single nS cS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS) ^ M := by rw [e1, hπT]
        _ = _ := by ring
    have hmem : τ E * (x : FractionRing A) ^ (2 * N) * (p : FractionRing A) ^ M ∈ C :=
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCS (hw ▸ S.mul_mem (S.mul_mem (hu E).2.1 (S.pow_mem hcS 2)) (S.pow_mem hT M))
    have hxy : x ^ (2 * N) * p ^ M = (⟨(τ E)⁻¹, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.inv_coordinateScale_mem hCS hu E⟩ : C) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      field_simp [(hu E).1]
    have h2 : x ^ (2 * N) * p ^ M ∈ Q := hxy ▸ Q.mul_mem_right _ hyQ
    rcases hQ.mem_or_mem h2 with h3 | h3
    · exact hQ.mem_of_pow_mem _ h3
    · exact absurd (hQ.mem_of_pow_mem _ h3) hpQ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_of_le {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom)
    {C C' : Subalgebra A (FractionRing A)} {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {cπ : FractionRing A} {nπ : Fin r → ℤ} {τ : Fin r → FractionRing A}
    {s s' : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {e' : Fin s' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    {ρ ρ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {b b' : ℕ}
    (hD : Dom C) (hD' : Dom C') (hle : C ≤ C')
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks Sj IW pw CI cidx C R cπ nπ τ)
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C' : Set _))
    (hI' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R' e' ρ' cπ nπ τ b') : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks Sj IW pw CI cidx C' R' cπ nπ τ := by
  obtain ⟨⟨hp, hpQ⟩, h2, h3, h4⟩ := hL
  refine ⟨⟨hle hp, fun Q hQ => ?_⟩, fun D Q hQ hSj => ?_, fun m hm Q hQ hpw hCI => ?_, fun Q hQ hpw => ?_⟩
  · have : (Q.comap (Subalgebra.inclusion hle : C →+* C')).IsPrime := Ideal.comap_isPrime _ _
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle Sj Q).trans ((hpQ (Q.comap (Subalgebra.inclusion hle : C →+* C'))).trans Iff.rfl)
  · have : (Q.comap (Subalgebra.inclusion hle : C →+* C')).IsPrime := Ideal.comap_isPrime _ _
    have hq : ¬ Sj.map (algebraMap A C) ≤ Q.comap (Subalgebra.inclusion hle : C →+* C') :=
      fun h => hSj ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle Sj Q).2 h)
    have hpq : (⟨_, hp⟩ : C) ∉ Q.comap (Subalgebra.inclusion hle : C →+* C') :=
      fun h => hq ((hpQ _).2 h)
    have hpQ' : (⟨_, hle hp⟩ : C') ∉ Q := hpq
    refine ((hmono C C' hD hD' hle (cidx D) Q).trans Ideal.map_le_iff_le_comap).trans ?_
    refine (h2 D (Q.comap (Subalgebra.inclusion hle : C →+* C')) hq).trans ?_
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.divisorIdeal_le_iff_inv_mem hC hI.2.2.2.2.1 hI.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.1 D (p := ⟨_, hp⟩) rfl _ hpq).trans ?_
    refine Iff.trans ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.divisorIdeal_le_iff_inv_mem hC' hI'.2.2.2.2.1 hI'.2.2.2.2.2.1 hI'.2.2.2.2.2.2.2.2.1 D
      (p := ⟨_, hle hp⟩) rfl Q hpQ').symm
    exact Iff.rfl
  · rw [hmono _ _ hD hD' hle m Q, Ideal.map_le_iff_le_comap] at hCI
    exact h3 m hm (Q.comap (Subalgebra.inclusion hle : C →+* C')) (by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.comap_comap_inclusion hle]; exact hpw) hCI
  · have H := h4 (Q.comap (Subalgebra.inclusion hle : C →+* C')) (by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.comap_comap_inclusion hle]; exact hpw)
    refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_principal_of_inclusion hle Q IW H.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_principal_of_inclusion hle Q Sj H.2.1, fun hIW => ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle] at hIW
    rcases H.2.2 hIW with h | ⟨D', hCD⟩
    · exact Or.inl ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle _ _).2 h)
    · refine Or.inr ⟨D', ?_⟩
      rw [hmono _ _ hD hD' hle _ Q, Ideal.map_le_iff_le_comap]
      exact hCD

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.centreLinks_step : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinksStep.{u} := by
  intro k _ A _ _ _ r _hkA Sj IW pw _ CI Dom cidx b N hmono _hb hN L _hL l _hl hDom' hC' hI'
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_of_le hmono hN.1 hDom' (fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_normalizedBlowup_of_mem hx) hN.2.1 hN.2.2.1 hN.2.2.2 hC' hI'

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreStepLinks

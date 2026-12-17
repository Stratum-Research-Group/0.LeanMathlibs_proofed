import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.IdealDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapSpanLift
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_le {C S : Subalgebra A (FractionRing A)} (h : C ≤ S) {G : Set (FractionRing A)} {x : FractionRing A}
    (hx : x ∈ Submodule.span C G) : x ∈ Submodule.span S G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul s a _ ha =>
    have := Submodule.smul_mem (Submodule.span S G) (⟨s, h s.2⟩ : S) ha
    rw [Subalgebra.smul_def] at this ⊢
    exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.span_squaredNorms_eq_of_monomialInverted_eq {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C' S : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {zG' : Fin s' → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ} {τ τ' : Fin r → FractionRing A} {Dset : Finset (Fin r)}
    {dG dG' : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R' zG' cπ' nπ' τ' Dset dG')
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C' : Set (FractionRing A)))
    (hC'S : C' ≤ S) {c c' : FractionRing A} {m m' : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R)
    (hc' : c' ≠ 0) (hm' : single m' c' ∈ R') (hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (S : Set (FractionRing A)))
    {D : Fin r} {F F' : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList R τ D F) (hF' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList R' τ' D F') :
    Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F} ≤ Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ' F'} := by
  refine Submodule.span_le.2 fun g hg => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  have hp1 := hF.2.1 p hp
  have hf := hp1.2.choose_spec
  have L := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddIdeal_traceIdeal_descend k (FractionRing A) r R D c m hI.1 hI.2.1 hc hm
  have L' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddIdeal_traceIdeal_descend k (FractionRing A) r R' D c' m' hI'.1 hI'.2.1 hc' hm'
  have h1 := L.2.2 ⟨_, hp1.2.choose⟩ hf
  have h2 : (single p.2 p.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m' := hTT ▸ h1.choose
  have h2t := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_traceIdeal_congr hTT D h1.choose h2 h1.choose_spec
  have h3 := L'.2.1 ⟨_, h2⟩ h2t
  refine h3.elim fun N hN => hN.elim fun y hy => ?_
  have hyv : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single (p.2 + N • m') (p.1 * c' ^ N) := by
    rw [← hy.2]; simp only [single_pow, single_mul_single]
  have hyR : (single (p.2 + N • m') (p.1 * c' ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ R' := hyv ▸ y.2
  have hyt : (⟨_, hyR⟩ : R') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R' := by
    have e : (⟨_, hyR⟩ : R') = y := Subtype.ext hyv.symm
    rw [e]; exact hy.1
  have hsq := hF'.2.2.2 _ _ hyR hyt
  have hsq2 : (single 0 ((p.1 * c' ^ N) ^ 2 * ∏ D : Fin r, τ' D ^ (-((p.2 + N • m') D))) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R') ((fun g => single 0 g) '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ' F'}) := by
    refine Submodule.span_mono ?_ hsq
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, List.mem_map_of_mem hq, rfl⟩
  have hS := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_le hC'S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_span_of_single_zero_mem_span hC' _ hsq2)
  have hμ : ∀ D ∉ Dset, p.2 D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI hp1.1 hp1.2.choose
  have hm'0 : ∀ D ∉ Dset, m' D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI' hc' hm'
  have hw0 : ∀ D ∉ Dset, (p.2 + N • m') D = 0 := fun D hD => by simp [hμ D hD, hm'0 D hD]
  have hnw0 : ∀ D ∉ Dset, (-(p.2 + N • m')) D = 0 := fun D hD => by simp [hμ D hD, hm'0 D hD]
  have hZ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ^ (2 * N) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-(p.2 + N • m')) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ p.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      single 0 (c'⁻¹ ^ (2 * N) * (∏ D : Fin r, τ' D ^ (-((-(p.2 + N • m')) D))) *
        ∏ D : Fin r, τ D ^ (-(p.2 D))) := by
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, single_pow, single_mul_single]
    congr 1
    ext D
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hZT : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ^ (2 * N) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-(p.2 + N • m')) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ p.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m' := by
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) ?_) ?_
    · exact Algebra.subset_adjoin (Or.inr rfl)
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI' hnw0)
    · exact hTT ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI hμ)
  rw [hZ] at hZT
  have hz := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hT0 hZT
  have key : p.1 ^ 2 * ∏ D : Fin r, τ D ^ (-(p.2 D)) =
      ((p.1 * c' ^ N) ^ 2 * ∏ D : Fin r, τ' D ^ (-((p.2 + N • m') D))) *
        (c'⁻¹ ^ (2 * N) * (∏ D : Fin r, τ' D ^ (-((-(p.2 + N • m')) D))) * ∏ D : Fin r, τ D ^ (-(p.2 D))) := by
    have e1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_mul (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ne_zero_or_eq_zero hI' hw0)
    have e2 : c' ^ N * c'⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc', one_pow]
    linear_combination (-(p.1 ^ 2 * (∏ D : Fin r, τ D ^ (-(p.2 D))) * (c' ^ N * c'⁻¹ ^ N + 1))) * e2 +
      (-(p.1 ^ 2 * (∏ D : Fin r, τ D ^ (-(p.2 D))) * (c' ^ N * c'⁻¹ ^ N) ^ 2)) * e1
  show p.1 ^ 2 * ∏ D : Fin r, τ D ^ (-(p.2 D)) ∈ _
  rw [key, mul_comm]
  have := Submodule.smul_mem (Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ' F'}) (⟨_, hz⟩ : S) hS
  rw [Subalgebra.smul_def, smul_eq_mul] at this
  exact this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapSpanLift

import Foliation.AllRanks.Local.Slicing.HomogenizedIndependence
import Foliation.AllRanks.Local.Slicing.LiftIsomorphismIrreducible
import Foliation.AllRanks.Local.Slicing.LiftedChartTransport
import Foliation.AllRanks.Local.Slicing.SliceListLift
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section

section Inst

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem quotient_comp_completionInclusion_injective (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) :
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {(X none : SliceCompletionWithVariable Q.sliceChart)})).comp Q.completionInclusion) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro h hh
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hh
  obtain ⟨a, ha⟩ := hh
  ext n
  rw [← coeff_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2 h n, ← ha, mul_comm, X_def, coeff_monomial_mul, if_neg]
  · rw [map_zero]
  · intro hle
    have := hle none
    rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range] at this
    · omega
    · rintro ⟨v, hv⟩; cases hv

theorem completionInclusion_algebraMap (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) (c : k) :
    Q.completionInclusion (algebraMap k (ChartCompletion Q.sliceChart) c) = algebraMap k (SliceCompletionWithVariable Q.sliceChart) c := by
  rw [MvPowerSeries.algebraMap_apply, hincl.2.1, ← MvPowerSeries.algebraMap_apply]

theorem truncatedFlow_lifts_mem_and_algebraicIndependent {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (p : Fin Q.sliceChart.c) (hap : Q.sliceChart.center p ≠ 0)
    (fl gl : Fin (Q.sliceChart.numCenterParams p) → E) (hl : ∀ l, Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) (fl l) (gl l)) (N : ℕ) :
    ∃ (hF : ∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) ∈ P.chart.R) (hG : ∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (gl l) ∈ P.chart.R),
      (∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (gl l) ≠ 0) ∧
      (∀ l, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap ⟨_, hG l⟩)) ≠ 0) ∧
      AlgebraicIndependent k (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l)) := by
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  have hphiO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart := h5.2.2.1.2.2.2.1
  have htail := ((h5.2.2.2 Q.completionMap hcmp).2 Q.completedDerivation hVh Q.completedSliceElement huth).2.2.2
  choose fb gb hfbA hgbA hgb0 hgbU he hfO hgO hjf hjg using hl
  have hfR : ∀ l, fl l ∈ P.chart.R := fun l => (mem_chartRing_inf_field_iff.mp (hfO l)).1
  have hgR : ∀ l, gl l ∈ P.chart.R := fun l => (mem_chartRing_inf_field_iff.mp (hgO l)).1
  have hF : ∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) ∈ P.chart.R := fun l => (mem_chartRing_inf_field_iff.mp (hphiO1 N _ (hfO l))).1
  have hG : ∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (gl l) ∈ P.chart.R := fun l => (mem_chartRing_inf_field_iff.mp (hphiO1 N _ (hgO l))).1
  set I : Ideal (SliceCompletionWithVariable Q.sliceChart) := Ideal.span {X none} with hI
  let cmpA : P.chart.R →ₐ[k] ChartCompletion P.chart := { Q.completionMap with commutes' := completionMap_algebraMap hcmp }
  let βA : ChartCompletion P.chart →ₐ[k] SliceCompletionWithVariable Q.sliceChart := { Q.βb with commutes' := extendedCompletionMap_algebraMap Q hβΦ hcmp hcmpH hincl }
  let cmpHA : Q.sliceChart.R →ₐ[k] ChartCompletion Q.sliceChart := { Q.sliceCompletionMap with commutes' := completionMap_algebraMap hcmpH }
  let inclA : ChartCompletion Q.sliceChart →ₐ[k] SliceCompletionWithVariable Q.sliceChart := { Q.completionInclusion with commutes' := completionInclusion_algebraMap Q hincl }
  let mkA := Ideal.Quotient.mkₐ k I
  let Ψ : P.chart.R →ₐ[k] SliceCompletionWithVariable Q.sliceChart ⧸ I := mkA.comp (βA.comp cmpA)
  let τ : P.sliceRing Q.sliceMap →ₐ[k] SliceCompletionWithVariable Q.sliceChart ⧸ I := mkA.comp (inclA.comp (cmpHA.comp Q.ψ))
  have hτ : Function.Injective τ := by
    intro a b h
    change Ideal.Quotient.mk I (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ a))) = Ideal.Quotient.mk I (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ b))) at h
    exact hψinj (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH (quotient_comp_completionInclusion_injective Q hincl h))
  have hkey : ∀ (z : P.chart.R) (hz : truncatedFlow P.normalizedDerivation P.sliceElement N z ∈ P.chart.R),
      Ψ ⟨_, hz⟩ = τ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩ := by
    intro z hz
    have h1 := htail N z (Q.completionMap ⟨_, hz⟩) ⟨hz, rfl⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨a, ha⟩ := h1
    have h2 : Q.completionMap ⟨_, hz⟩ = Q.completionFlowMap (Q.completionMap z) + a * Q.completedSliceElement ^ (N + 1) := sub_eq_iff_eq_add'.mp ha.symm
    have hmem : Q.βb a * (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) * X none) ^ (N + 1) ∈ I :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) _
        (Nat.succ_pos N))
    show Ideal.Quotient.mk I (Q.βb (Q.completionMap ⟨_, hz⟩)) = Ideal.Quotient.mk I (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, _⟩)))
    rw [h2, map_add, hβΦ z, map_mul, map_pow, hβu, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]
  let F : Fin (Q.sliceChart.numCenterParams p) → P.chart.R := fun l => ⟨_, hF l⟩
  let G : Fin (Q.sliceChart.numCenterParams p) → P.chart.R := fun l => ⟨_, hG l⟩
  let fbR : Fin (Q.sliceChart.numCenterParams p) → P.sliceRing Q.sliceMap := fun l => ⟨Q.sliceMap ⟨fl l, hfR l⟩, Q.sliceMap.mem_range_self _⟩
  let gbR : Fin (Q.sliceChart.numCenterParams p) → P.sliceRing Q.sliceMap := fun l => ⟨Q.sliceMap ⟨gl l, hgR l⟩, Q.sliceMap.mem_range_self _⟩
  have hfbe : ∀ l, ((fbR l : P.sliceRing Q.sliceMap) : Q.sliceAmbient) = fb l := fun l => ((hjf l).symm.trans (sliceMapExtendByZero_apply_of_mem Q (hfR l))).symm
  have hgbe : ∀ l, ((gbR l : P.sliceRing Q.sliceMap) : Q.sliceAmbient) = gb l := fun l => ((hjg l).symm.trans (sliceMapExtendByZero_apply_of_mem Q (hgR l))).symm
  have hgb' : ∀ l, ((gbR l : P.sliceRing Q.sliceMap) : Q.sliceAmbient) ≠ 0 := fun l => by rw [hgbe]; exact hgb0 l
  have hFk : ∀ l, Ψ (F l) = τ (fbR l) := fun l => hkey ⟨fl l, hfR l⟩ (hF l)
  have hGk : ∀ l, Ψ (G l) = τ (gbR l) := fun l => hkey ⟨gl l, hgR l⟩ (hG l)
  have hB := hRat.2.2.1 p
  have hind0 : AlgebraicIndependent k (Q.sliceChart.centerParam p) := (hB.2.2.resolve_left hap).2.2.1
  have hind : AlgebraicIndependent k (fun l => ((fbR l : P.sliceRing Q.sliceMap) : Q.sliceAmbient) / (gbR l)) := by
    have : (fun l => ((fbR l : P.sliceRing Q.sliceMap) : Q.sliceAmbient) / (gbR l)) = Q.sliceChart.centerParam p := by
      funext l; rw [hfbe, hgbe, he l]
    rw [this]; exact hind0
  have hΨG : ∀ l, Ψ (G l) ≠ 0 := fun l h => hgb' l (congrArg Subtype.val
    (hτ ((hGk l).symm.trans (h.trans (map_zero τ).symm))))
  refine ⟨hF, hG, fun l h => hΨG l ?_, fun l h => hΨG l ?_, ?_⟩
  · have : G l = 0 := Subtype.ext h
    rw [this, map_zero]
  · have h' : Q.βb (Q.completionMap ⟨_, hG l⟩) = 0 := by
      rw [← map_zero (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)] at h
      exact IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField h
    show Ideal.Quotient.mk I (Q.βb (Q.completionMap ⟨_, hG l⟩)) = 0
    rw [h', map_zero]
  · exact algebraicIndependent_div_of_algHom_eq P.chart.R (P.sliceRing Q.sliceMap) F G fbR gbR hgb' Ψ τ hτ hFk hGk hind

theorem truncatedFlow_lifts_algebraicIndependent_and_irreducible {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (p : Fin Q.sliceChart.c) (hap : Q.sliceChart.center p ≠ 0)
    (fl gl : Fin (Q.sliceChart.numCenterParams p) → E) (hl : ∀ l, Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) (fl l) (gl l)) (N : ℕ) :
    AlgebraicIndependent k (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l)) ∧
    ∃ φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) ≃ₐ[k]
        Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l))),
      (∀ l, φ ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
        ⟨truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l), Algebra.subset_adjoin (Set.mem_range_self l)⟩) ∧
      Irreducible ((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom) ∧
      ∃ θF : Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l))) →ₐ[k] Q.ExtendedFractionField,
        (∀ c : Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l))),
          Q.IsFractionImage (c : E) (θF c)) ∧
        ∃ (hF : ∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) ∈ P.chart.R) (hG : ∀ l, truncatedFlow P.normalizedDerivation P.sliceElement N (gl l) ∈ P.chart.R),
          ∀ l, θF ⟨truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
            algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap ⟨_, hF l⟩)) /
              algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap ⟨_, hG l⟩)) := by
  obtain ⟨hF, hG, hG0, hGF, hind⟩ := truncatedFlow_lifts_mem_and_algebraicIndependent Q hQ p hap fl gl hl N
  have hQ' := hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ'
  have hB := (hRat.2.2.1 p).2.2.resolve_left hap
  obtain ⟨φ, hφ, hirr⟩ := exists_adjoinEquiv_irreducible_map hB.2.2.1 hind (Q.sliceChart.centerPoly p) hB.2.2.2.1
  refine ⟨hind, φ, hφ, hirr, ?_⟩
  let cmpA : P.chart.R →ₐ[k] ChartCompletion P.chart := { Q.completionMap with commutes' := completionMap_algebraMap hcmp }
  let βA : ChartCompletion P.chart →ₐ[k] SliceCompletionWithVariable Q.sliceChart := { Q.βb with commutes' := extendedCompletionMap_algebraMap Q hβΦ hcmp hcmpH hincl }
  let Φ : P.chart.R →ₐ[k] Q.ExtendedFractionField := (IsScalarTower.toAlgHom k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp (βA.comp cmpA)
  let F : Fin (Q.sliceChart.numCenterParams p) → P.chart.R := fun l => ⟨_, hF l⟩
  let G : Fin (Q.sliceChart.numCenterParams p) → P.chart.R := fun l => ⟨_, hG l⟩
  obtain ⟨θ, hθ, hθl⟩ := exists_algHom_adjoin_div_of_algebraicIndependent P.chart.R Φ F G hG0 hGF hind
  refine ⟨θ, fun c => ?_, hF, hG, hθl⟩
  obtain ⟨a, b, hb, hab, hΦab⟩ := hθ c
  exact ⟨a, b, hb, hab, hΦab⟩

end Inst

end

end Foliation.AllRanks.Local.Slicing

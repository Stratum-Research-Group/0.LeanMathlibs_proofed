import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.OpennessOfLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BlowupCenterIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {n : ℕ} (tb : Fin n → Λ)

theorem exists_pullback_eq_spanIn_singleton_of_dominates (hId : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {R1 R' : Subalgebra Λ K}
    (hR1 : R1 ∈ F.X) (hloc : IsLocalSubalgebra R') (hd : Dominates R' R1) : ∃ g, pullback F.X F.π R' = spanIn R' {g} := by
  obtain ⟨g, hg⟩ := hπ R1 hR1
  refine ⟨g, ?_⟩
  rw [hId.pull_at F.var hR1 hloc hd, hg, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hd.1]

theorem exists_chart_normalizedBlowup_monomial_principal_centered (hB : ChartAxioms Λ) (hVr : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ)
    (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ tb) {j : ℕ}
    (F : EquivariantBoundaryVariety Λ K j) (hBoundaryContainsParameters : BoundaryContainsParameters F tb) {W : PointSpace Λ K} {R : Subalgebra Λ K} {T : Finset K} {w : LocalSeminorm Λ K}
    (hWm : F.IsBlowupModel W) (hRW : R ∈ W) (hRg : IsLogRegular (pullback F.X F.π) R)
    (hPS : IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) (hw : w ∈ F.tube F.X) (hcR : w.IsCentredAt R)
    (hTM : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R) (hTne : T.Nonempty) :
    ∃ (A R'' : Subalgebra Λ K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W ∧ (∀ R' ∈ spec A, IsLogRegular (pullback F.X F.π) R') ∧
      (∀ R' ∈ spec A, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R') ∧ IsCoherentIdeal (spec A) (fun R' => spanIn R' ↑T) ∧
      (∀ R' ∈ spec A, IsMonomialIdealAt (pullback F.X F.π) (fun R' => spanIn R' ↑T) R') ∧
      R'' ∈ normalizedBlowup (spec A) (fun R' => spanIn R' ↑T) ∧ R ≤ R'' ∧ w.IsCentredAt R'' ∧
      ∃ t₀ ∈ T, (↑T : Set K) ⊆ spanIn R'' {t₀} := by
  classical
  obtain ⟨hWv, -, hWX, hπq, htubeW, -⟩ := hM.var hWm
  obtain ⟨logRegularChart, hA0, hRA0, hA0W', hA0good⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.exists_isNormalAffineChart_isLogRegular tb hB hM hGN hBoundaryContainsParameters hWm hRW hRg hPS
  have hA0g : spec logRegularChart ⊆ {R ∈ W | IsLogRegular (pullback F.X F.π) R} := fun R' h => ⟨hA0W' h, hA0good R' h⟩
  have hA0W : spec logRegularChart ⊆ W := fun R' h => (hA0g h).1
  obtain ⟨Sπ, hSπf, hSπA, ⟨s0, hs0, -⟩, hSπ⟩ := hπq.1 logRegularChart hA0 hA0W
  have hA0R : logRegularChart ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hRA0
  have hwit : ∀ s ∈ Sπ, ∀ t ∈ T, ∃ n : ℕ, ∃ c ∈ R, s ^ n = c * t := by
    intro s hs t ht
    have hsR : s ∈ pullback F.X F.π R := by rw [hSπ R hRA0]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R Sπ hs
    obtain ⟨-, n, hn⟩ := (hTM ht).2.2 hsR
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show s ^ n ∈ Submodule.span R {t} from hn)
    exact ⟨n, c, c.2, by rw [← hc, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! nw cw hcw using hwit
  set C : Set K := ↑T ∪ (fun q : K × K => cw q.1 q.2) '' (Sπ ×ˢ ↑T) with hCdef
  have hCf : C.Finite := (T.finite_toSet).union ((hSπf.prod T.finite_toSet).image _)
  have hCR : C ⊆ R := by
    rintro x (hx | ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩)
    · exact (hTM hx).1
    · exact (hcw s hs t ht).1
  obtain ⟨f, hfA0, hfU, hCaway⟩ := hB.spread hRA0 hCf hCR
  obtain ⟨hA, hspecA⟩ := hB.away_chart hA0 hfA0 hfU.2.1
  have hRA : R ∈ spec (away logRegularChart f) := by rw [hspecA]; exact ⟨hRA0, hfU⟩
  have hAA0 : spec (away logRegularChart f) ⊆ spec logRegularChart := by rw [hspecA]; exact fun R' h => h.1
  have hA0A : logRegularChart ≤ away logRegularChart f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hTmono : ∀ R' ∈ spec (away logRegularChart f), (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R' := by
    intro R' hR' t ht
    have hAR' : away logRegularChart f ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR'
    refine ⟨hAR' (hCaway (Or.inl ht)), (hTM ht).2.1, ?_⟩
    rw [hSπ R' (hAA0 hR')]
    refine subset_trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono ?_) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape.spanIn_radicalIn_subset R' t)
    intro s hs
    refine ⟨hAR' (hA0A (hSπA hs)), nw s t, ?_⟩
    rw [(hcw s hs t ht).2]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mul_mem_spanIn (hAR' (hCaway (Or.inr ⟨(s, t), ⟨hs, ht⟩, rfl⟩)))
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R' _ (Set.mem_singleton t))
  have hVv : IsNormalVariety (spec (away logRegularChart f)) := hVr.spec_var hA
  have hGS : IsGoodOverBase F.X F.π (spec (away logRegularChart f)) :=
    ⟨F.var, F.idl, hVv, fun R' h => hWX.1 R' (hA0W (hAA0 h)), fun R' h => (hA0g (hAA0 h)).2⟩
  have hTA : (↑T : Set K) ⊆ away logRegularChart f := fun t ht => hCaway (Or.inl ht)
  obtain ⟨t1, ht1⟩ := hTne
  have hJ : IsCoherentIdeal (spec (away logRegularChart f)) (fun R' => spanIn R' ↑T) :=
    hId.loc fun R' hR' => ⟨away logRegularChart f, ↑T, hA, hR', ⟨hTA, fun _ _ => rfl⟩, t1, ht1, (hTM ht1).2.1⟩
  have hJm : ∀ R' ∈ spec (away logRegularChart f), IsMonomialIdealAt (pullback F.X F.π) (fun R' => spanIn R' ↑T) R' := by
    intro R' hR'
    show spanIn R' ↑T = spanIn R' (spanIn R' ↑T ∩ boundaryMonoid (pullback F.X F.π) R')
    apply Set.Subset.antisymm
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_mono fun t ht => ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R' _ ht, hTmono R' hR' ht⟩
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset fun x hx => hx.1
  obtain ⟨t₀, ht₀, ht₀max⟩ := T.exists_max_image (fun t => w.v t) ⟨t1, ht1⟩
  have hwpos : 0 < idealNorm W (pullback F.X F.π) w :=
    hM.pos hWm (isOpenSubspace_self_of_isNormalVariety hVr hWv) hπq.1 hπq.2.2 (by rw [htubeW]; exact hw)
  have hSπR : Sπ ⊆ R := fun x hx => hA0R (hSπA hx)
  obtain ⟨⟨x, hxS, hxv⟩, -⟩ := hP.norm hWv hRW hcR hSπf ⟨s0, hs0⟩ hSπR (hSπ R hRA0)
  have hxpos : 0 < w.v x := by rw [← hxv]; exact hwpos
  have hpow : ∀ (y : K) (n : ℕ), y ∈ w.R → w.v (y ^ n) = w.v y ^ n := by
    intro y n hy
    induction n with
    | zero => simp [w.one]
    | succ n ih => rw [pow_succ, w.mul _ (pow_mem hy n) _ hy, ih, pow_succ]
  have ht₀pos : 0 < w.v t₀ := by
    obtain ⟨hcR', hxe⟩ := hcw x hxS t₀ ht₀
    have hxw : x ∈ w.R := hcR.1 (hSπR hxS)
    have h1 : w.v (x ^ nw x t₀) = w.v (cw x t₀) * w.v t₀ := by
      rw [hxe]; exact w.mul _ (hcR.1 hcR') _ (hcR.1 (hTM ht₀).1)
    rw [hpow x _ hxw] at h1
    by_contra hle
    rw [not_lt] at hle
    have h0 : w.v t₀ = 0 := le_antisymm hle (w.nonneg _)
    rw [h0, mul_zero] at h1
    exact (pow_pos hxpos _).ne' h1
  have ht₀w : t₀ ∈ w.R := hcR.1 (hTM ht₀).1
  have ht₀U : IsUnitIn w.R t₀ := by
    by_contra hn; exact ht₀pos.ne' ((w.supp t₀ ht₀w).2 hn)
  obtain ⟨Ax, hAx, hwAx, -⟩ := hVr.pt F.var hw.1
  have hnw : IsNormal w.R := (hB.pt ⟨Ax, hAx, hwAx⟩).2.1
  have hRball : R ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.closedUnitBall w := fun y hy => ⟨hcR.1 hy, (hcR.2 y hy).1⟩
  have hblc : normalizedBlowupChart R ↑T t₀ ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.closedUnitBall w :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.normalizedBlowupChart_le_closedUnitBall hB w hnw hRball (fun t ht => (hTM ht).1) (fun t ht => ht₀max t ht) ht₀U ht₀pos
  obtain ⟨R'', hR''b, hc''⟩ := hP.cen_ex (fun y hy => (hblc hy).1) (fun y hy => (hblc hy).2)
  have hR''V := (hN.at_pt hVv hJ hRA rfl).2 ⟨t₀, ht₀, (hTM ht₀).2.1, hR''b⟩
  refine ⟨away logRegularChart f, R'', hA, hRA, fun R' h => hA0W (hAA0 h), fun R' h => (hA0g (hAA0 h)).2, hTmono, hJ, hJm,
    hR''V.1, hR''V.2, hc'', t₀, ht₀, ?_⟩
  intro t ht
  have hq : t / t₀ ∈ R'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB hR''b (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.div_mem_normalizedBlowupChart R t₀ ht)
  have hteq : t = (t / t₀) * t₀ := by rw [div_mul_cancel₀ t (hTM ht₀).2.1]
  rw [hteq]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mul_mem_spanIn hq (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R'' _ (Set.mem_singleton t₀))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialPrincipalization

import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.UntiltNormArithmetic
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ValuationOfCorrespondingPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.PartnerLift
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_partner_lift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb)
    {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    {jj : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj} {Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj} {red : Λ →+* kb} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb}
    {T : Finset K} {Tb : Finset Kb} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb} {R : Subalgebra Λ K} {Rb : Subalgebra kb Kb}
    {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'} {L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'}
    {Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')} {A' : Subalgebra Λ K} {σ' : S' →+* A'} {z : Ideal S'}
    {δ : Fin D.n → ℕ} {f₀ : K} {Del : S'} {μ : Fin D.n → ℕ}
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsJacobianChartSetting V F Fb red D T Tb P τP R Rb C' L Lb A' σ' z δ f₀ Del μ)
    [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    {ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)} (hιK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsCompatibleFractionFieldEmbedding D C' L z ιK)
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {τX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb} (hCU : D.Corresponds V X τX)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) X R) :
    ∃ (j' : S' →+* WittVector p O) (σX : S' →+* O),
      (∀ s (h : ((σ' s : A') : K) ∈ X.R),
        X.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ) (Ideal.Quotient.mk _ (j' s))) ∧
      (∀ ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j' s - WittVector.teichmuller p (σX s)) < 1) ∧
      (∀ m, m ∉ z → V.v (σX m) = 1) ∧ (∀ s ∈ z, V.v (σX s) < 1) ∧
      ∀ (x : Kb) (hx : x ∈ τX.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τX.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σX m) = algebraMap O (FractionRing O) (σX s) := by
  obtain ⟨j', τ₀', sX, σX, τ, -, hDj, hLO, hCorr, -, -, hSC, -, hlink⟩ :=
    hPL K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH ιK hιK X τX R hCU hU le_rfl
  obtain ⟨-, -, hset, -, ⟨⟨hpack, -⟩, -⟩, -, -⟩ := hH
  obtain ⟨-, -, -, -, hsurj, hker, hσΦ, -, -, hpz, hFz, -, hNonU, -, hδ, -, hsp, hform, -, ⟨hAR, -, -⟩, -⟩ := hpack
  obtain ⟨-, w, hOver, hcent⟩ := hU
  have hA'P : ∀ a : A', (a : K) ∈ X.R := fun a => hOver.1 ▸ hcent.1 (hAR a.2)
  have hform' : ∀ s' : S', ∃ (m : ℕ) (u a a₁ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.R ∧ a₁ ∈ D.R ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : K) = a := fun s' => by
    obtain ⟨m, u, a, a₁, hu, ha, ha₁, -, -, h1, h2⟩ := hform s'
    exact ⟨m, u, a, a₁, hu, ha, ha₁, h1, h2⟩
  have hxn : ∀ l ∈ C'.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (C'.coord l)) = V.v (sX (C'.coord l)) :=
    fun l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltNorm_coord_eq_of_corresponds V hDj hCorr hl
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.lift_coord_not_mem_span V D X C' L j' hLO hDj (fun l hl => by
    rw [hxn l hl]; exact fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_isTiltPoint V hCorr.1 hl (V.eq_zero _ h0))
  have hv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltField_valuation_eq V D X C' L A' σ' j' hLO hA'P hker hsurj hσΦ f₀ δ hδ hsp hform' hx
  have hid := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltField_identification V D X C' L A' σ' j' hLO hA'P hker hsurj hσΦ f₀ δ hδ hsp hform' hx
  have hnear : ∀ ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j' s - WittVector.teichmuller p (σX s)) < 1 :=
    fun ξ hξ s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_teichmuller_lt_one_of_sameCenter V hCorr hDj hSC hξ s
  refine ⟨j', σX, fun s h => hid s, hnear, ?_, ?_, hlink⟩
  · intro m hm
    have hU1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ' m : A') : K) := by
      by_contra hnu
      obtain ⟨s, hs, hse⟩ := (hNonU (σ' m)).1 ⟨hAR (σ' m).2, hnu⟩
      have hk : m - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hse, sub_self]
      rw [hker] at hk
      have hle : Ideal.span {C'.equation p} ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hFz)
      exact hm (by simpa using z.add_mem (hle hk) hs)
    have hw1 : w.v ((σ' m : A') : K) = 1 :=
      le_antisymm (hcent.2 _ hU1.1).1 (not_lt.1 fun h => ((hcent.2 _ hU1.1).2.1 h) hU1)
    rw [hOver.2, hv m] at hw1
    have hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' m) = 1 := by exact_mod_cast hw1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_sameCenter V hSC m (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_corresponds V hDj hCorr m hj1)
  · intro s hs
    have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hDj
    have hnu : ((σ' s : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := (hNonU (σ' s)).2 ⟨s, hs, rfl⟩
    have hw1 : w.v ((σ' s : A') : K) < 1 := (hcent.2 _ hnu.1).2.2 hnu.2
    rw [hOver.2, hv s] at hw1
    have hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' s) < 1 := by exact_mod_cast hw1
    have e : WittVector.teichmuller p (σX s) =
        j' s - (j' s - WittVector.teichmuller p (σX s)) := by ring
    rw [← hN.1, e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.untiltNorm_sub_lt_one V hDj hj1 (hnear _ hDj s)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.PartnerLift

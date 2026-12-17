import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLiftSupplement
open scoped BigOperators
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.exists_isChartLift (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (hwR : w.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase P.R)
    (hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f)) (hw : w ∈ F₀.tube F₀.X) (hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π w < 1)
    (R₀ : Subalgebra k K) (hR₀ : R₀ ∈ F₀.X) (hc : w.IsCentredAt R₀) (hc₀ : R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ := by
  set ι := IsScalarTower.toAlgHom k K K'
  have hAR : ∀ a ∈ c.A, a ∈ R₀ := by
    obtain ⟨q, -, e⟩ := hc₀
    intro a ha; rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1 := by
    intro a ha
    have h1 : a ∈ w.R := hc.1 (hAR a ha)
    rw [hwR] at h1
    refine ⟨h1, ?_⟩
    have := (hc.2 a (hAR a ha)).1
    rw [hwv] at this
    exact this
  obtain ⟨hN1, hdom, -, -, hN0, hN6, hN7⟩ := hCy P.ξ P.dist
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)) := IsFractionRing.injective _ _
  let ψ : c.A →+* P.R :=
    RingHom.codRestrict ((ι : K →+* K').comp c.A.val.toRingHom) P.R (fun a => (hA a a.2).1)
  let g : c.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ := (P.η : P.R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ).comp (ψ.comp c.σ)
  have hv : ∀ s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (g s) : ℝ) = P.seminorm (ι ((c.σ s : c.A) : K)) := by
    intro s
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    rw [dif_pos (hA _ (c.σ s).2).1]
    rfl
  have hrange : ∀ s, g s ∈ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)).range := by
    intro s
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (g s) : ℝ) ≤ 1 := by rw [hv]; exact (hA _ (c.σ s).2).2
    obtain ⟨x, hx⟩ := (hN7 (g s)).1 (by exact_mod_cast h1)
    exact ⟨x, hx⟩
  let e := RingEquiv.ofBijective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let η : c.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ := e.symm.toRingHom.comp (g.codRestrict _ hrange)
  have hη : ∀ s, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (η s) = g s := by
    intro s
    have h2 := congrArg Subtype.val (e.apply_symm_apply ⟨g s, hrange s⟩)
    change ((e (η s) : (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)).range) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) = g s
    exact h2
  have hσ : c.σ (c.C.equation p) = 0 := by
    rw [← RingHom.mem_ker, c.ker]; exact Ideal.subset_span rfl
  have hFF : η (c.C.equation p) = 0 := hinj (by rw [hη, map_zero]; simp [g, hσ])
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i
  have hpi := c.pi R₀ hc₀
  have hmR : ((c.σ mm : c.A) : K) ∈ R₀ := hAR _ (c.σ mm).2
  have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.pos_of_boundaryIdeal_eq_span hI F₀ hw hR₀ hc hmR hpi
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm F₀ hR₀ hc (f := ((c.σ mm : c.A) : K)) (by rw [hpi]; exact Submodule.subset_span rfl)
  have hgm : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (g mm) : ℝ) = w.v ((c.σ mm : c.A) : K) := by rw [hv, hwv]; rfl
  have hgm0 : g mm ≠ 0 := by
    intro h0
    rw [h0, (hN0 0).2 rfl] at hgm
    push_cast at hgm
    linarith
  have hti : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    apply hgm0
    have hg0 : g (c.C.coord i) = 0 := by rw [← hη, h0, map_zero]
    simp only [mm, map_prod, map_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hg0]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hlt' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V P.ξ (η mm) < 1 := by
    rw [← hN6, hη]
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (g mm) : ℝ) < 1 := by rw [hgm]; linarith
    exact_mod_cast this
  obtain ⟨j, τ, hlift, hmk, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  refine ⟨j, τ, hA, hlift, fun s => ⟨(hA _ (c.σ s).2).1, ?_⟩⟩
  rw [hmk s, hη]
  rfl

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLiftSupplement

import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.ChartDistanceCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.Lifts
section

open NNReal

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.untiltRingNorm_mk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  obtain ⟨-, -, -, -, -, -, hcong, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm
  apply hcong
  exact Ideal.Quotient.eq.1 (Function.surjInv_eq Ideal.Quotient.mk_surjective _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_lift_of_le_localizationAt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {U₀ U'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀)
    (c'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U'') (q : Ideal c₀.A) (hq : q.IsPrime) (hle : c''.A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q)
    (hn : c''.n = c₀.n) (hxs : ∀ i, i ∈ c''.C.xs ↔ finCongr hn i ∈ c₀.C.xs)
    (hα : ∀ i, c''.C.α i = c₀.C.α (finCongr hn i))
    (hco : ∀ i, ((c''.σ (c''.C.coord i) : c''.A) : K) = ((c₀.σ (c₀.C.coord (finCongr hn i)) : c₀.A) : K))
    (j₀ : c₀.S →+* WittVector p O) (τ₀ : Fin c₀.n → O) (hj₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c₀.C j₀ τ₀)
    (hu : ∀ s, c₀.σ s ∉ q → IsUnit (j₀ s)) :
    ∃ (j'' : c''.S →+* WittVector p O) (τ'' : Fin c''.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c''.C j'' τ'' ∧
      Ideal.span {j'' (c''.C.equation p)} = Ideal.span {j₀ (c₀.C.equation p)} ∧
      ∃ φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q →+* WittVector p O ⧸ Ideal.span {j₀ (c₀.C.equation p)},
        (∀ (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) (s : c₀.S), (x : K) = ((c₀.σ s : c₀.A) : K) →
          φ x = Ideal.Quotient.mk _ (j₀ s)) ∧
        ∀ s : c''.S, Ideal.Quotient.mk _ (j'' s) = φ ⟨_, hle (c''.σ s).2⟩ := by
  set ξ := j₀ (c₀.C.equation p) with hξd
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V c₀.n c₀.S c₀.C j₀ τ₀ hj₀
  obtain ⟨htm, hmul, -, -, hzero, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hg : ((Ideal.Quotient.mk (Ideal.span {ξ})).comp j₀) (c₀.C.equation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_localizationAt_ringHom_of_equation_eq_zero c₀ q hq ((Ideal.Quotient.mk (Ideal.span {ξ})).comp j₀) hg
    (fun s hs => (hu s hs).map (Ideal.Quotient.mk (Ideal.span {ξ})))
  set e := finCongr hn with he
  let η : c''.S →+* WittVector p O ⧸ Ideal.span {ξ} :=
    φ.comp ((Subalgebra.inclusion hle).toRingHom.comp c''.σ)
  have hη : ∀ s, η s = φ ⟨_, hle (c''.σ s).2⟩ := fun s => rfl
  have hηs : ∀ (s : c''.S) (s₀ : c₀.S), ((c''.σ s : c''.A) : K) = ((c₀.σ s₀ : c₀.A) : K) →
      η s = Ideal.Quotient.mk _ (j₀ s₀) := fun s s₀ h => by rw [hη]; exact hφ _ s₀ h
  have hFF : η (c''.C.equation p) = 0 := by
    have : c''.σ (c''.C.equation p) = 0 := by
      rw [← RingHom.mem_ker, c''.ker]; exact Ideal.mem_span_singleton_self _
    rw [hη]; simp only [this, ZeroMemClass.coe_zero]
    exact map_zero φ
  have hne : ∀ i ∈ c''.C.xs, η (c''.C.coord i) ≠ 0 := by
    intro i hi
    rw [hηs _ _ (hco i)]
    have hi₀ := (hxs i).1 hi
    obtain ⟨w, hw, hjt⟩ := hj₀.1 _ hi₀
    intro h0
    have h1 := (hzero _).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    rw [hjt, hmul, htm, hunit _ hw, mul_one] at h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.ne_zero_of_mem_logCoords V hj₀ hi₀ (V.eq_zero _ h1)
  have hprod : ((c''.σ (∏ i, c''.C.coord i ^ c''.C.α i) : c''.A) : K) =
      ((c₀.σ (∏ l, c₀.C.coord l ^ c₀.C.α l) : c₀.A) : K) := by
    simp only [map_prod, map_pow]
    rw [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow, hco, hα]
    exact Fintype.prod_equiv e (fun i => ((c₀.σ (c₀.C.coord (e i)) : c₀.A) : K) ^ c₀.C.α (e i))
      (fun l => ((c₀.σ (c₀.C.coord l) : c₀.A) : K) ^ c₀.C.α l) (fun _ => rfl)
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ i, c''.C.coord i ^ c''.C.α i)) < 1 := by
    rw [hηs _ _ hprod, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.untiltRingNorm_mk V hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.untiltNorm_map_prod_coord_pow V hξ c₀.C j₀ τ₀ hj₀]
    exact hj₀.2.2
  obtain ⟨j'', τ'', hL, hmk, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V c''.n c''.S hAC c''.C ξ η hξ hFF hne hnorm
  exact ⟨j'', τ'', hL, hspan, φ, hφ, fun s => (hmk s).trans (hη s)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.Lifts

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitsInClosedUnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

variable (k : Type u) [CommRing k]

def MonomialEqUnitMulCoordProd : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U) (R : Subalgebra k K), R ∈ spec c.A →
  ∀ m ∈ boundaryMonoid π R, ∃ u, IsUnitIn R u ∧ ∃ L : List (Fin c.n), (∀ i ∈ L, c.C.α i ≠ 0) ∧
    m = u * (L.map fun i => ((c.xA i : c.A) : K)).prod

namespace ClosedUnitBall

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm

section
variable {k}
variable {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem seminorm_monomial_eq_of_chartDistance_lt_one (hB : ChartAxioms k) (hC : MonomialEqUnitMulCoordProd k) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U}
    {P Q : UntiltPoint Vp k K t} {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hChartLiftP : IsChartLift c (AlgHom.id k K) P j τ) (hLQ : IsChartLift c (AlgHom.id k K) Q j' τ')
    (hd : chartDistance Vp c.C j j' < 1) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ spec c.A) (hcP : IsCenter P R₀)
    (hcQ : IsCenter Q R₀) {m : K} (hm : m ∈ boundaryMonoid π R₀) : Q.seminorm m = P.seminorm m := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨u, hu, L, hL, rfl⟩ := hC K p π U c R₀ hR₀ m hm
  have hAle : c.A ≤ R₀ := (hB.spec_iff.1 hR₀).2.1
  set x : Fin c.n → K := fun i => ((c.xA i : c.A) : K) with hx
  have hxA : ∀ i, x i ∈ c.A := fun i => (c.xA i).2
  have hxv : ∀ i ∈ L, Q.seminorm (x i) = P.seminorm (x i) := by
    intro i hi
    have hi' : i ∈ c.C.xs := by
      by_contra h; exact hL i hi (c.C.α_zero i h)
    rw [hx, seminorm_coordinate_eq_v_of_isChartLift hLQ hi', seminorm_coordinate_eq_v_of_isChartLift hChartLiftP hi', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.valuation_logCoord_eq_of_chartDistance_lt_one Vp c.C hChartLiftP.2.1 hLQ.2.1 hd hi']
  have hmemL : ∀ L' : List (Fin c.n), (L'.map x).prod ∈ R₀ := fun L' =>
    list_prod_mem (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact hAle (hxA i))
  have hprod : ∀ L' : List (Fin c.n), (∀ i ∈ L', Q.seminorm (x i) = P.seminorm (x i)) →
      Q.seminorm (L'.map x).prod = P.seminorm (L'.map x).prod := by
    intro L'
    induction L' with
    | nil => intro _; simp [seminorm_one hCy]
    | cons i L' ih =>
      intro h
      rw [List.map_cons, List.prod_cons, seminorm_mul hCy Q (hcQ.1 (hAle (hxA i))) (hcQ.1 (hmemL L')),
        seminorm_mul hCy P (hcP.1 (hAle (hxA i))) (hcP.1 (hmemL L')), h i List.mem_cons_self,
        ih (fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))]
  have hu1 : ∀ {Z : UntiltPoint Vp k K t}, IsCenter Z R₀ → Z.seminorm u = 1 := fun {Z} hZ =>
    le_antisymm (hZ.2 u hu.1).1 (not_lt.1 fun h => ((hZ.2 u hu.1).2.1 h) hu)
  rw [seminorm_mul hCy Q (hcQ.1 hu.1) (hcQ.1 (hmemL L)), seminorm_mul hCy P (hcP.1 hu.1) (hcP.1 (hmemL L)),
    hu1 hcQ, hu1 hcP, hprod L hxv]

theorem untiltIdealNorm_eq_of_inBall (hB : ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (hC : MonomialEqUnitMulCoordProd k) {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    (V : PointSpace k K) (hW : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (P : UntiltPoint Vp k K t) (r : NNReal) (J : IdealSheaf k K) (hr : r < 1)
    (hJ : ∀ R ∈ V, ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, J R = spanIn R {m}) (Q : UntiltPoint Vp k K t)
    (hQ : InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q r false) : untiltIdealNorm V J Q = untiltIdealNorm V J P := by
  obtain ⟨c, jP, jQ, τP, τQ, hlP, hlQ, hsc, hd⟩ := hQ
  simp only [Bool.false_eq_true, if_false] at hd
  have hd1 : chartDistance Vp c.C jP jQ < 1 := lt_of_le_of_lt hd hr
  obtain ⟨W, hWm, hVW⟩ := hW
  have hWv : IsNormalVariety W := (hM.var hWm).1
  have hAW : spec c.A ⊆ W := c.sub.trans hVW.1
  have hAP : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := by simpa using hlP.1
  have hAQ : ∀ a ∈ c.A, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := by simpa using hlQ.1
  obtain ⟨R₀, hR₀, hdP, hcP⟩ := exists_mem_spec_isCenter_iff_eq (P := P) (hA := hAP) hB hV hWv hAW
  obtain ⟨R₁, hR₁, hdQ, hcQ⟩ := exists_mem_spec_isCenter_iff_eq (P := Q) (hA := hAQ) hB hV hWv hAW
  have hdQ0 : Dominates (closedUnitBall Q c.A hAQ) R₀ := closedUnitBall_dominates_of_isNear hB hlP hlQ hsc hAQ hR₀ (isCenter_of_closedUnitBall_dominates hdP)
  have e : R₀ = R₁ := (hB.centre isLocalSubalgebra_closedUnitBall le_closedUnitBall).unique ⟨hR₀, hdQ0⟩ ⟨hR₁, hdQ⟩
  subst e
  have hR₀V : R₀ ∈ V := c.sub hR₀
  obtain ⟨m, hm, hJm⟩ := hJ R₀ hR₀V
  rw [untiltIdealNorm_eq_seminorm_of_eq_spanIn (fun R hR => hcQ R (hVW.1 hR)) hR₀V hJm hm.1,
    untiltIdealNorm_eq_seminorm_of_eq_spanIn (fun R hR => hcP R (hVW.1 hR)) hR₀V hJm hm.1]
  exact seminorm_monomial_eq_of_chartDistance_lt_one hB hC hlP hlQ hd1 hR₀ (isCenter_of_closedUnitBall_dominates hdP) (isCenter_of_closedUnitBall_dominates hdQ) hm

end

end ClosedUnitBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

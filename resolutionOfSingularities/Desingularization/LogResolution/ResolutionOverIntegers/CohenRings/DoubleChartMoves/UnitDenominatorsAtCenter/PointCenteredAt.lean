import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UltrametricSeminormMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PerfectClosureSeminormExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UltrametricSeminormAtPrime end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UltrametricSeminormAtPrime


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.le_localizationAt {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] (A : Subalgebra kb KY) (q : Ideal A) :
    A ≤ localizationAt A q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.coe_ne_zero_of_not_mem {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {A : Subalgebra kb KY} {q : Ideal A} {b : A}
    (hb : b ∉ q) : (b : KY) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.mem_localizationAt_iff {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {A : Subalgebra kb KY} {q : Ideal A}
    (hp : q.IsPrime) {x : KY} : x ∈ localizationAt A q ↔ ∃ a b : A, b ∉ q ∧ x = a / b := by
  have h1 : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap kb A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A q a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.isUnitIn_localizationAt_of_not_mem {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {A : Subalgebra kb KY} {q : Ideal A} {b : A}
    (hb : b ∉ q) : IsUnitIn (localizationAt A q) (b : KY) :=
  ⟨le_localizationAt _ q b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.isLocalizationAtPrime_localizationAt {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {A : Subalgebra kb KY} {q : Ideal A}
    (hp : q.IsPrime) (h : A ≤ localizationAt A q) :
    @IsLocalization.AtPrime A _ (localizationAt A q) _ (Subalgebra.inclusion h).toRingHom.toAlgebra q hp := by
  let _ : Algebra A (localizationAt A q) := (Subalgebra.inclusion h).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt_of_not_mem y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : KY) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.seminorm_eq_one_of_isUnit {D : Type u} [CommRing D] {w : D → ℝ≥0} (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ d, w d ≤ 1) {x : D}
    (hu : IsUnit x) : w x = 1 := by
  obtain ⟨x, rfl⟩ := hu
  have h : w x * w ↑x⁻¹ = 1 := by rw [← hw.2.2.1, Units.mul_inv, hw.2.1]
  exact le_antisymm (hw1 _) (h ▸ mul_le_of_le_one_right' (hw1 _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.exists_ringHom_valuation_comp_eq_of_le_one (Vp : PerfectCompleteValuation p O) {kb : Type u} [Field kb] [CharP kb p] (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb) {A : Type u}
    [CommRing A] [Algebra kb A] [hA : Algebra.FiniteType kb A] (w : A → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ d, w d ≤ 1) :
    ∃ η : A →+* O, ∀ d, Vp.v (η d) = w d := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hA
  obtain ⟨ev, hev⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PerfectClosureSeminorm.exists_ringHom_eq_of_boundedSeminormsArePullbacks Vp hF1 n (fun f => w (φ f))
    ⟨by simp [hw.1], by simp [hw.2.1], fun x y => by simp [hw.2.2.1], fun x y => by simp [hw.2.2.2]⟩ (fun f => hw1 _)
  have hker : RingHom.ker φ.toRingHom ≤ RingHom.ker ev := fun f hf => by
    rw [RingHom.mem_ker] at hf ⊢
    apply Vp.eq_zero
    rw [← hev, show φ f = 0 from hf, hw.1]
  refine ⟨φ.toRingHom.liftOfRightInverse (Function.surjInv hφ) (Function.rightInverse_surjInv hφ) ⟨ev, hker⟩, fun d => ?_⟩
  obtain ⟨f, rfl⟩ := hφ d
  rw [hev]
  exact congrArg Vp.v (RingHom.liftOfRightInverse_comp_apply φ.toRingHom _ _ ⟨ev, hker⟩ f)

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UltrametricSeminormAtPrime in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt.existsPointCentredAt (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ExistsPointCentredAt Vp := by
  intro _hac kb KY _ _ _ _ hF1 A hA R hR f hf0 hfu
  classical
  obtain ⟨q, hq, rfl⟩ := hR
  have hle : A ≤ localizationAt A q := le_localizationAt A q
  let _ : Algebra A (localizationAt A q) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hL : IsLocalization.AtPrime (localizationAt A q) q := isLocalizationAtPrime_localizationAt hq hle
  have : IsLocalRing (localizationAt A q) := IsLocalization.AtPrime.isLocalRing (localizationAt A q) q
  have : Algebra.FiniteType kb A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing kb A
  have : IsNoetherianRing (localizationAt A q) := IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  let Q := IsLocalRing.maximalIdeal (localizationAt A q)
  have hfQ : f ∈ Q := (IsLocalRing.mem_maximalIdeal f).2 hfu
  have hQ0 : Q ≠ ⊥ := fun h => hf0 (by rw [h] at hfQ; exact (Ideal.mem_bot).1 hfQ)
  obtain ⟨w, hw, hw1, hw0, hwQ⟩ := exists_isMulUltrametricSeminorm_lt_one_iff_mem Q hQ0
  obtain ⟨ψ, hψ⟩ := exists_ringHom_valuation_comp_eq_of_le_one Vp hF1 (fun a : A => w (algebraMap A (localizationAt A q) a))
    ⟨by simp [hw.1], by simp [hw.2.1], fun x y => by simp [hw.2.2.1], fun x y => by simp [hw.2.2.2]⟩ (fun a => hw1 _)
  have h1 : ∀ y : q.primeCompl, w (algebraMap A (localizationAt A q) y) = 1 := fun y =>
    seminorm_eq_one_of_isUnit hw hw1 (IsLocalization.map_units _ y)
  have hunit : ∀ y : q.primeCompl, IsUnit (ψ y) := fun y =>
    isUnit_of_dvd_one (Vp.dvd_of_le 1 (ψ y) (by rw [hψ, h1, map_one]))
  let η : localizationAt A q →+* O := IsLocalization.lift (M := q.primeCompl) hunit
  have hη : ∀ d, Vp.v (η d) = w d := fun d => by
    obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.surj q.primeCompl d
    have e1 := congrArg (fun x => Vp.v (η x)) hbm
    have e2 := congrArg w hbm
    simp only [map_mul, η, IsLocalization.lift_eq, hψ, h1, mul_one] at e1
    rw [hw.2.2.1, h1, mul_one] at e2
    exact e1.trans e2.symm
  have hlt : ∀ m : localizationAt A q, ¬ IsUnit m → Vp.v (η m) < 1 := fun m hm => by
    rw [hη, hwQ]; exact (IsLocalRing.mem_maximalIdeal m).2 hm
  refine ⟨η, fun h => hf0 ((hw0 f).1 (by rw [← hη, h, map_zero])), hlt f hfu, hlt⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointCenteredAt

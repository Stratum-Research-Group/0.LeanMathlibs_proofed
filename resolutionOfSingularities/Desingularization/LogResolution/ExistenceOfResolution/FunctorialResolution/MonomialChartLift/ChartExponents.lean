import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.GrothendieckClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ChartExponents
open scoped BigOperators

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Type u} [CommRing R] {r : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_zero (e : Fin r → Kˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e 0 = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnitIn_one (R' : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (1 : K) :=
  ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup (R' : Subalgebra k K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : AddSubgroup (Fin r → ℤ) where
  carrier := {x | ∃ c ∈ Q, ∃ d ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d) ∧ x = c - d}
  zero_mem' := ⟨0, Q.zero_mem, 0, Q.zero_mem, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnitIn_one R',
    by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isUnitIn_one R', by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, d, hd, huc, hud, rfl⟩ ⟨c', hc', d', hd', huc', hud', rfl⟩
    exact ⟨c + c', Q.add_mem hc hc', d + d', Q.add_mem hd hd', by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul huc huc',
      by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul hud hud', by abel⟩
  neg_mem' := by
    rintro _ ⟨c, hc, d, hd, huc, hud, rfl⟩
    exact ⟨d, hd, c, hc, hud, huc, by abel⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet (f : R) (s : Finset R) (hs : ∀ a ∈ s, Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) :=
  {q | ∃ (a : R) (ha : a ∈ s), (⟨Associates.mk a, hs a ha⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) ∣ q}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents (R' : Subalgebra k K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (κ : R → Fin r → ℤ) (s : Finset R)
    (k0 : R) : AddSubmonoid (Fin r → ℤ) :=
  Q ⊔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q).toAddSubmonoid ⊔ AddSubmonoid.closure ((fun a => κ a - κ k0) '' (s : Set R))

variable {R' : Subalgebra k K} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {κ : R → Fin r → ℤ} {s : Finset R}
  {k0 : R}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem {q : Fin r → ℤ} (hq : q ∈ Q) : q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 :=
  (le_sup_left.trans le_sup_left : Q ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0) hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem_unitExponentGroup {q : Fin r → ℤ} (hq : q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q) : q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 :=
  (le_sup_right.trans le_sup_left : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q).toAddSubmonoid ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0) hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.sub_mem_chartExponents {a : R} (ha : a ∈ s) : κ a - κ k0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 :=
  (le_sup_right : AddSubmonoid.closure _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0) (AddSubmonoid.subset_closure ⟨a, ha, rfl⟩)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Type u} [CommRing R] [IsDomain R]
  {R' : Subalgebra k K} {ε : R ≃+* R'} {r : ℕ} {e : Fin r → Kˣ} {f : R} {Q : AddSubmonoid (Fin r → ℤ)}
  {s : Finset R} {k0 : R} {hk : k0 ∈ s} {hs : ∀ a ∈ s, Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f} {κ : R → Fin r → ℤ} {w : R → K}
  (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q) (hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.DivisorsOfPowersAreMonomials R' ε e f Q) (hC3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.AssociatedMonomialsDifferByUnits R' e Q)
  (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hf : f ≠ 0)
  (hκ : ∀ a ∈ s, κ a ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (w a) ∧ ((ε a : R') : K) = w a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (κ a))

include hC1 hκ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_exponent {a : R} (ha : a ∈ s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f (κ a) = Algebra.GrothendieckGroup.of (⟨Associates.mk a, hs a ha⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_eq_of _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_eq_mk (hC1 _ (hκ a ha).1).1 (hκ a ha).2.1 (hκ a ha).2.2)

include hC1 hgen hκ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_mem_chartMonoid {x : Fin r → ℤ} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) ⟨Associates.mk k0, hs k0 hk⟩ := by
  have hadd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add hC1
  let CM := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f)
  let P : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {x | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) ⟨Associates.mk k0, hs k0 hk⟩}
      zero_mem' := by
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q 0 ∈ CM
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_zero hadd]; exact one_mem _
      add_mem' := by
        intro a b ha hb
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q (a + b) ∈ CM
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen]; exact mul_mem ha hb }
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 ≤ P := by
    refine sup_le (sup_le ?_ ?_) ?_
    · intro q hq
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q q ∈ CM
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_of_mem hadd hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_mem hC1 hq)]
      exact Submonoid.subset_closure (Or.inl ⟨_, rfl⟩)
    · rintro _ ⟨c, hc, d, hd, huc, hud, rfl⟩
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q (c - d) ∈ CM
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd hc hd rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_isUnitIn huc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_of_isUnitIn hud, div_one]
      exact one_mem _
    · rw [AddSubmonoid.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q (κ a - κ k0) ∈ CM
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd (hκ a ha).1 (hκ k0 hk).1 rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_exponent (hs := hs) hC1 hκ ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_exponent (hs := hs) hC1 hκ hk]
      exact Submonoid.subset_closure (Or.inr ⟨_, ⟨a, ha, dvd_refl _⟩, rfl⟩)
  exact hle hx

include hC1 hC2 hgen hκ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_chartExponent_differenceExtension_eq {g : Algebra.GrothendieckGroup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f)}
    (hg : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f)) :
    ∃ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q y = g := by
  have hadd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add hC1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid at hg
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with ⟨m, rfl⟩ | ⟨k', ⟨a, ha, c, rfl⟩, rfl⟩
    · obtain ⟨q, hq, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_monomialAssociate_eq hC1 hC2 m m.2
      exact ⟨q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem hq, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_of_mem hadd hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_eq_of m hψ]⟩
    · obtain ⟨q, hq, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_monomialAssociate_eq hC1 hC2 c c.2
      refine ⟨(κ a - κ k0) + q, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).add_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.sub_mem_chartExponents ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem hq), ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd (hκ a ha).1 (hκ k0 hk).1 rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_of_mem hadd hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_eq_of c hψ,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_exponent (hs := hs) hC1 hκ ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_exponent (hs := hs) hC1 hκ hk, map_mul, mul_div_right_comm]
  | one => exact ⟨0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).zero_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_zero hadd⟩
  | mul g h _ _ hg hh =>
    obtain ⟨y1, hy1, rfl⟩ := hg
    obtain ⟨y2, hy2, rfl⟩ := hh
    exact ⟨y1 + y2, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).add_mem hy1 hy2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen _ _⟩

omit [IsDomain R] in
include hC1 hC3 hgen in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_unitExponentGroup_of_differenceExtension_eq_one [IsDomain R] (hf : f ≠ 0) {x : Fin r → ℤ} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q x = 1) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q := by
  have hadd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add hC1
  obtain ⟨q1, h1, q2, h2, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_sub_eq_of_closure_eq_top hgen x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_eq_div hadd h1 h2 rfl, div_eq_one] at hx
  obtain ⟨c, hc, d, hd, huc, hud, hcd⟩ :=
    hC3 q1 h1 q2 h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_unit_of_monomialAssociate_eq (hC1 q1 h1).1 (hC1 q2 h2).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomialAssociate_eq_of_grothendieckClass_eq hf hC1 h1 h2 hx))
  exact ⟨d, hd, c, hc, hud, huc, by rw [sub_eq_sub_iff_add_eq_add, hcd, add_comm]⟩

include hC1 hC2 hC3 hgen hf hκ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_differenceExtension_mem {x : Fin r → ℤ}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f)) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 := by
  have hadd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add hC1
  obtain ⟨y, hy, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_chartExponent_differenceExtension_eq (hk := hk) hC1 hC2 hgen hκ hx
  have hk' : x - y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_unitExponentGroup_of_differenceExtension_eq_one hC1 hC3 hgen hf (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sub hadd hgen, hφ, div_self'])
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).add_mem hy (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem_unitExponentGroup hk')
  have hxy : y + (x - y) = x := by abel
  rwa [hxy] at h

include hC1 hC2 hC3 hgen hf hκ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents_saturated (hSat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f))) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 := by
  intro a n hn h
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_differenceExtension_mem (hk := hk) (hs := hs) hC1 hC2 hC3 hgen hf hκ
  apply hSat _ n hn
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_nsmul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add hC1) hgen]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_mem_chartMonoid (hk := hk) hC1 hgen hκ h

include hC1 hC2 hC3 hgen hf hκ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.free_chartExponents (hFS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsFreeModUnits (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0) := by
  have hadd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass_add hC1
  have hmem : ∀ {x}, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) :=
    fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_mem_chartMonoid (hk := hk) hC1 hgen hκ h
  have hback : ∀ {x}, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.divisorSet f s hs) (⟨Associates.mk k0, hs k0 hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid f) →
      x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_differenceExtension_mem (hk := hk) hC1 hC2 hC3 hgen hf hκ h
  obtain ⟨m, E, hE, hgenE, huniq⟩ := hFS
  choose b hb hφb using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.exists_chartExponent_differenceExtension_eq (hk := hk) hC1 hC2 hgen hκ (hE i)
  refine ⟨m, b, hb, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, w0, hw, hwi, hqw⟩ := hgenE _ (hmem hq)
    have hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q (q - ∑ i, c i • b i) = w0 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sub hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sum_nsmul hadd hgen, hqw]
      simp only [hφb]
      exact mul_div_cancel_right w0 _
    refine ⟨c, q - ∑ i, c i • b i, hback (by rw [hφ]; exact hw),
      hback (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_neg hadd hgen, hφ]; exact hwi), by abel⟩
  · intro n n' g g' hg hng hg' hng' heq
    apply huniq
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q (g' - g), ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg]; exact hmem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).add_mem hg' hng)
    · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_neg hadd hgen, neg_sub, sub_eq_add_neg]; exact hmem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).add_mem hg hng')
    · have h := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q) heq
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_add hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sum_nsmul hadd hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sum_nsmul hadd hgen] at h
      simp only [hφb] at h
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension_sub hadd hgen]
      calc ∏ i, E i ^ n i = ((∏ i, E i ^ n i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q g) / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q g :=
            (mul_div_cancel_right _ _).symm
        _ = ((∏ i, E i ^ n' i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q g') / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.differenceExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.grothendieckClass R' ε e f) Q g := by rw [h]
        _ = _ := (mul_div_assoc _ _ _).trans (mul_comm _ _)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ChartExponents

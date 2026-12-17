import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ChartExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.GrothendieckClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ExponentMonoidFiniteness
open scoped BigOperators

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Type u} [CommRing R]
  {R' : Subalgebra k K} {ε : R ≃+* R'} {r : ℕ} {e : Fin r → Kˣ} {f : R} {Q : AddSubmonoid (Fin r → ℤ)}
  {s : Finset R} {k0 : R} {κ : R → Fin r → ℤ} {w : R → K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_sub (e : Fin r → Kˣ) (a b : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a - b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e b), ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, sub_add_cancel]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents_fg (hQ : Q.FG) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).FG := by
  have hH : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q).FG := by
    have := (Submodule.fg_iff_addSubgroup_fg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q).toIntSubmodule).1 (IsNoetherian.noetherian _)
    simp at this; exact this
  refine (hQ.sup ((AddSubgroup.fg_iff_addSubmonoid_fg _).1 hH)).sup ?_
  exact (AddSubmonoid.fg_iff _).2 ⟨_, rfl, s.finite_toSet.image _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.isInterior_chartExponents {α : Fin r → ℤ} (hα : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q α) (hκQ : ∀ a ∈ s, κ a ∈ Q) (hk : k0 ∈ s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0) α := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem hα.1, ?_⟩
  let P : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {x | ∃ n : ℕ, n • α - x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0}
      zero_mem' := ⟨0, by simpa using (Qp R' e Q κ s k0).zero_mem⟩
      add_mem' := by
        rintro a b ⟨n1, h1⟩ ⟨n2, h2⟩
        refine ⟨n1 + n2, ?_⟩
        have he : (n1 + n2) • α - (a + b) = (n1 • α - a) + (n2 • α - b) := by rw [add_smul]; abel
        rw [he]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0).add_mem h1 h2 }
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 ≤ P := by
    refine sup_le (sup_le ?_ ?_) ?_
    · intro q hq
      obtain ⟨n, hn⟩ := hα.2 q hq
      exact ⟨n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem hn⟩
    · intro x hx
      refine ⟨0, ?_⟩
      rw [zero_smul, zero_sub]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem_unitExponentGroup ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.unitExponentGroup R' e Q).neg_mem hx)
    · rw [AddSubmonoid.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨n, hn⟩ := hα.2 _ (hκQ a ha)
      refine ⟨n, ?_⟩
      have he : n • α - (κ a - κ k0) = (n • α - κ a) + κ k0 := by abel
      rw [he]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.mem_chartExponents_of_mem (Q.add_mem hn (hκQ k0 hk))
  exact fun a ha => hle ha

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] {R : Type u} [CommRing R]
  {R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {ε : R ≃+* R'} {r : ℕ} {e : Fin r → Kˣ} {f : R} {Q : AddSubmonoid (Fin r → ℤ)}
  {s : Finset R} {k0 : R} {κ : R → Fin r → ℤ} {w : R → K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.adjoin_monomials_chartExponents_eq (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialsDividePowers R' ε e f Q) (hk : k0 ∈ s)
    (hκ : ∀ a ∈ s, κ a ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (w a) ∧ ((ε a : R') : K) = w a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (κ a)) :
    Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0)) =
      Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k0) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · set C := Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k0)
      have hR : ∀ y ∈ R', y ∈ C := fun y hy => Algebra.subset_adjoin (Or.inl hy)
      let P : AddSubmonoid (Fin r → ℤ) :=
        { carrier := {x | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e x ∈ C}
          zero_mem' := by
            show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e 0 ∈ C
            rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_zero]; exact C.one_mem
          add_mem' := by
            intro a b ha hb
            show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b) ∈ C
            rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; exact C.mul_mem ha hb }
      have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0 ≤ P := by
        refine sup_le (sup_le ?_ ?_) ?_
        · intro q hq; exact hR _ (hC1 q hq).1
        · rintro _ ⟨c, hc, d, hd, huc, hud, rfl⟩
          show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (c - d) ∈ C
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_sub]; exact C.mul_mem (hR _ huc.1) (hR _ hud.2.2)
        · rw [AddSubmonoid.closure_le]
          rintro _ ⟨a, ha, rfl⟩
          show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (κ a - κ k0) ∈ C
          obtain ⟨-, hwa, hεa⟩ := hκ a ha
          obtain ⟨-, hwk, hεk⟩ := hκ k0 hk
          have he : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (κ a - κ k0) =
              ((ε a : R') : K) / ((ε k0 : R') : K) * w k0 * (w a)⁻¹ := by
            rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_sub, hεa, hεk]
            have h1 := hwa.2.1
            have h2 := hwk.2.1
            have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e (κ a)
            have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e (κ k0)
            field_simp
          rw [he]
          exact C.mul_mem (C.mul_mem (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)) (hR _ hwk.1))
            (hR _ hwa.2.2)
      exact hle hq
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · set D := Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.chartExponents R' e Q κ s k0))
      obtain ⟨-, hwa, hεa⟩ := hκ a ha
      obtain ⟨-, hwk, hεk⟩ := hκ k0 hk
      have he : ((ε a : R') : K) / ((ε k0 : R') : K) = w a * (w k0)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (κ a - κ k0) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_sub, hεa, hεk]; ring
      rw [he]
      exact D.mul_mem (D.mul_mem (Algebra.subset_adjoin (Or.inl hwa.1)) (Algebra.subset_adjoin (Or.inl hwk.2.2)))
        (Algebra.subset_adjoin (Or.inr ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.sub_mem_chartExponents ha, rfl⟩))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.ExponentMonoidFiniteness

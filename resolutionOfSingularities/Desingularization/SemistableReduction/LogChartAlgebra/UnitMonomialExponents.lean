import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialAssociates
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialAlgebra
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitExponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {S : Set K} (hS : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R S)
include hS

theorem add_mem_nonunits {x z : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) (hz : z ∈ Desingularization.LogRegularModels.nonUnits R) : x + z ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [hS] at hx hz ⊢
  exact Submodule.add_mem _ hx hz

theorem mul_mem_nonunits {x z : K} (hx : x ∈ R) (hz : z ∈ Desingularization.LogRegularModels.nonUnits R) : x * z ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [hS] at hz ⊢
  exact Submodule.smul_mem _ (⟨x, hx⟩ : R) hz

theorem zero_mem_nonunits : (0 : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [hS]
  exact Submodule.zero_mem _

theorem sum_mem_nonunits {ι : Type*} (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, x i ∈ Desingularization.LogRegularModels.nonUnits R) :
    ∑ i ∈ s, x i ∈ Desingularization.LogRegularModels.nonUnits R :=
  Finset.sum_induction _ (· ∈ Desingularization.LogRegularModels.nonUnits R) (fun _ _ => add_mem_nonunits hS) (zero_mem_nonunits hS) hx

end

theorem exists_unit_mul_eq_of_isEtaleInclusion {P A R : Subalgebra k K} (hPA : P ≤ A) (hAR : A ≤ R) (hEt : IsEtaleInclusion P A hPA)
    {S : Set K} (hS : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R S) {f g α β : K} (hf : f ∈ P) (hg : g ∈ P) (hα : α ∈ A)
    (hβ : β ∈ A) (hβU : Desingularization.LogRegularModels.IsUnitIn R β) (h : β * f = α * g) :
    ∃ t ∈ P, Desingularization.LogRegularModels.IsUnitIn R t ∧ ∃ h' ∈ P, t * f = h' * g := by
  let _ : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale P A := hEt
  have : Module.Flat P A := inferInstance
  have hsmul : ∀ (p : P) (a : A), ((p • a : A) : K) = (p : K) * (a : K) := fun p a => rfl
  have hrel : ∑ i : Fin 2, (![⟨f, hf⟩, -⟨g, hg⟩] : Fin 2 → P) i •
      (![⟨β, hβ⟩, ⟨α, hα⟩] : Fin 2 → A) i = 0 := by
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    rw [Subalgebra.coe_add, hsmul, hsmul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subalgebra.coe_neg, ZeroMemClass.coe_zero]
    linear_combination h
  obtain ⟨n, a, y, hx, hz⟩ := @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero P A _ _
    Algebra.toModule _ (Fin 2) _ _ _ hrel
  by_contra hcon
  push Not at hcon
  have hnon : ∀ j, ((a 0 j : P) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro j
    refine ⟨hAR (hPA (a 0 j).2), fun hu => hcon _ (a 0 j).2 hu (a 1 j) (a 1 j).2 ?_⟩
    have := congrArg Subtype.val (hz j)
    rw [Fin.sum_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_neg, ZeroMemClass.coe_zero] at this
    linear_combination this
  have hβeq : β = ∑ j, ((a 0 j : P) : K) * ((y j : A) : K) := by
    have := congrArg Subtype.val (hx 0)
    simp only [Matrix.cons_val_zero] at this
    rw [this, AddSubmonoidClass.coe_finsetSum]
    rfl
  have : β ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [hβeq]
    exact sum_mem_nonunits hS _ _ fun j _ => by rw [mul_comm]; exact mul_mem_nonunits hS (hAR (y j).2) (hnon j)
  exact this.2 hβU

open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps in
theorem exists_eq_add_of_unit_mul_laurentMonomial_eq {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    (hI : MonomialsLinearIndependent (k := k) e Q y W) {R : Subalgebra k K} (hPR : monomialSubalgebra (k := k) e Q y W ≤ R)
    {S : Set K} (hS : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R S) (hQ : ∀ q ∈ Q, q ≠ 0 → laurentMonomial e q ∈ Desingularization.LogRegularModels.nonUnits R)
    {a1 a2 : Fin r → ℤ} (h1 : a1 ∈ Q) (h2 : a2 ∈ Q) {t h : K} (ht : t ∈ monomialSubalgebra (k := k) e Q y W)
    (htU : Desingularization.LogRegularModels.IsUnitIn R t) (hh : h ∈ monomialSubalgebra (k := k) e Q y W) (heq : t * laurentMonomial e a1 = h * laurentMonomial e a2) :
    ∃ q ∈ Q, a1 = a2 + q := by
  classical
  obtain ⟨F, rfl⟩ : ∃ F, evalMonomialAlgebra (k := k) e Q y W F = t := by
    rw [← AlgHom.mem_range, evalMonomialAlgebra_range]; exact ht
  obtain ⟨H, rfl⟩ : ∃ H, evalMonomialAlgebra (k := k) e Q y W H = h := by
    rw [← AlgHom.mem_range, evalMonomialAlgebra_range]; exact hh
  have hΦm : ∀ a : Q, evalMonomialAlgebra (k := k) e Q y W (AddMonoidAlgebra.single (a, 0) 1) = laurentMonomial e a := by
    intro a; rw [evalMonomialAlgebra_single]; simp
  obtain ⟨m0, hm0⟩ : ∃ m0, F.coeff (0, m0) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsum : evalMonomialAlgebra (k := k) e Q y W F =
        ∑ i ∈ F.coeff.support, evalMonomialAlgebra (k := k) e Q y W (AddMonoidAlgebra.single i (F.coeff i)) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
      rw [Finsupp.sum, map_sum]
    have hmem : evalMonomialAlgebra (k := k) e Q y W F ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [hsum]
      refine sum_mem_nonunits hS _ _ fun i hi => ?_
      rw [evalMonomialAlgebra_single, Algebra.smul_def]
      have hi1 : (i.1 : Fin r → ℤ) ≠ 0 := by
        intro h0
        apply Finsupp.mem_support_iff.1 hi
        have : i = (0, i.2) := Prod.ext (Subtype.ext h0) rfl
        rw [this]; exact hno _
      have hp : (i.2.prod fun j n => Sum.elim y W j ^ n) ∈ R := by
        have := hPR (laurentMonomial_mul_prod_mem_monomialSubalgebra (k := k) (e := e) (y := y) (W := W) ((0 : Q), i.2))
        simpa [TaylorMaps.laurentMonomial_zero] using this
      have := mul_mem_nonunits hS (R.mul_mem (R.algebraMap_mem (F.coeff i)) hp) (hQ _ i.1.2 hi1)
      rw [show algebraMap k K (F.coeff i) * (laurentMonomial e (i.1 : Fin r → ℤ) * i.2.prod fun j n => Sum.elim y W j ^ n) =
        algebraMap k K (F.coeff i) * (i.2.prod fun j n => Sum.elim y W j ^ n) * laurentMonomial e (i.1 : Fin r → ℤ) by ring]
      exact this
    exact hmem.2 htU
  have hFH : F * AddMonoidAlgebra.single ((⟨a1, h1⟩ : Q), 0) 1 =
      H * AddMonoidAlgebra.single ((⟨a2, h2⟩ : Q), 0) 1 := by
    apply evalMonomialAlgebra_injective hI
    rw [map_mul, map_mul, hΦm, hΦm]; exact heq
  have hc := congrArg (fun X => X.coeff ((⟨a1, h1⟩ : Q), m0)) hFH
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul ((0 : Q), m0) ?_] at hc
  · by_contra hno
    rw [AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne] at hc
    · simp at hc; exact hm0 hc
    · intro dd hdd
      apply hno
      refine ⟨(dd.1 : Fin r → ℤ), dd.1.2, ?_⟩
      have := congrArg (fun z : MonomialExponents Q c d => (z.1 : Fin r → ℤ)) hdd
      simp only [Prod.fst_add, AddSubmonoid.coe_add] at this
      rw [← this]; abel
  · intro m' _
    constructor
    · intro hm'
      have e1 := congrArg (fun z : MonomialExponents Q c d => (z.1 : Fin r → ℤ)) hm'
      have e2 := congrArg (fun z : MonomialExponents Q c d => z.2) hm'
      simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add, add_zero] at e1 e2
      exact Prod.ext (Subtype.ext (by simpa using e1)) e2
    · rintro rfl; ext <;> simp

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitExponents

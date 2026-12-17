import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TermDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralCoeffSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentInjectivity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {R : Subalgebra vk.integer K} {S : Set K} (hS : nonunitsIn R = span R S)
include hS

theorem add_mem_nonunitsIn {x z : K} (hx : x ∈ nonunitsIn R) (hz : z ∈ nonunitsIn R) : x + z ∈ nonunitsIn R := by
  rw [hS] at hx hz ⊢
  exact Submodule.add_mem _ hx hz

theorem mul_mem_nonunitsIn {x z : K} (hx : x ∈ R) (hz : z ∈ nonunitsIn R) : x * z ∈ nonunitsIn R := by
  rw [hS] at hz ⊢
  exact Submodule.smul_mem _ (⟨x, hx⟩ : R) hz

theorem zero_mem_nonunitsIn : (0 : K) ∈ nonunitsIn R := by
  rw [hS]
  exact Submodule.zero_mem _

theorem sum_mem_nonunitsIn {ι : Type*} (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, x i ∈ nonunitsIn R) :
    ∑ i ∈ s, x i ∈ nonunitsIn R :=
  Finset.sum_induction _ (· ∈ nonunitsIn R) (fun _ _ => add_mem_nonunitsIn hS) (zero_mem_nonunitsIn hS) hx

end

theorem exists_isUnitIn_mul_eq_of_isEtaleInclusion {P A R : Subalgebra vk.integer K} (hPA : P ≤ A) (hAR : A ≤ R) (hEt : IsEtaleInclusion P A hPA)
    {S : Set K} (hS : nonunitsIn R = span R S) {f g α β : K} (hf : f ∈ P) (hg : g ∈ P) (hα : α ∈ A)
    (hβ : β ∈ A) (hβU : IsUnitIn R β) (h : β * f = α * g) :
    ∃ t ∈ P, IsUnitIn R t ∧ ∃ h' ∈ P, t * f = h' * g := by
  letI : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale P A := hEt
  letI : SMul P A := Algebra.toSMul
  have : Module.Flat P A := inferInstance
  have hsmul : ∀ (p : P) (a : A), ((p • a : A) : K) = (p : K) * (a : K) := fun p a => rfl
  have hrel : ∑ i : Fin 2, (![⟨f, hf⟩, -⟨g, hg⟩] : Fin 2 → P) i • (![⟨β, hβ⟩, ⟨α, hα⟩] : Fin 2 → A) i = 0 := by
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    rw [Subalgebra.coe_add, hsmul, hsmul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subalgebra.coe_neg, ZeroMemClass.coe_zero]
    linear_combination h
  obtain ⟨n, a, y, hx, hz⟩ := @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero P A _ _ Algebra.toModule _ (Fin 2) _ _ _ hrel
  by_contra hcon
  push Not at hcon
  have hnon : ∀ j, ((a 0 j : P) : K) ∈ nonunitsIn R := by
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
  have : β ∈ nonunitsIn R := by
    rw [hβeq]
    exact sum_mem_nonunitsIn hS _ _ fun j _ => by rw [mul_comm]; exact mul_mem_nonunitsIn hS (hAR (y j).2) (hnon j)
  exact this.2 hβU

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps in
theorem mem_of_isUnitIn_mul_monomialTerm_eq {r c d : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}
    (hQ : IsPolytopeMonoid vk Q) (hI : LogMonomialsLinearIndependent (k := k) e Q y W) {R : Subalgebra vk.integer K} (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R)
    {S : Set K} (hS : nonunitsIn R = span R S) (hN : ∀ q ∈ Q, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ Q → monomialTerm e q ∈ nonunitsIn R)
    {q : k × (Fin r → ℤ)} {t h : K} (ht : t ∈ monoidTermAlgebra (vk := vk) e Q y W)
    (htU : IsUnitIn R t) (hh : h ∈ monoidTermAlgebra (vk := vk) e Q y W) (heq : t * monomialTerm e q = h) : q ∈ Q := by
  classical
  have key : ∀ (b : k) (a0 : Fin r → ℤ), b ≠ 0 → (b⁻¹, -a0) ∈ Q → (b * q.1, a0 + q.2) ∈ Q → q ∈ Q := by
    have hQ' := hQ
    obtain ⟨m, tt, -, hQt⟩ := hQ'
    intro b a0 hb h1 h2
    rw [hQt] at h1 h2 ⊢
    have h3 : ((b⁻¹ * (b * q.1), -a0 + (a0 + q.2)) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk tt := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid h1 h2
    rw [inv_mul_cancel_left₀ hb, neg_add_cancel_left] at h3
    exact h3
  obtain ⟨F, hF, rfl⟩ : ∃ F ∈ (integralCoeffSubalgebra (c := c) (d := d) hQ : Set (AddMonoidAlgebra k (MonomialExponents Q c d))), evalMonomialAlgebra e Q y W F = t := by
    have h1 : t ∈ (monoidTermAlgebra (vk := vk) e Q y W : Set K) := ht
    rw [monoidTermAlgebra_eq_image_evalMonomialAlgebra hQ] at h1
    exact h1
  obtain ⟨H, hH, rfl⟩ : ∃ H ∈ (integralCoeffSubalgebra (c := c) (d := d) hQ : Set (AddMonoidAlgebra k (MonomialExponents Q c d))), evalMonomialAlgebra e Q y W H = h := by
    have h1 : h ∈ (monoidTermAlgebra (vk := vk) e Q y W : Set K) := hh
    rw [monoidTermAlgebra_eq_image_evalMonomialAlgebra hQ] at h1
    exact h1
  have hF' : ∀ x : MonomialExponents Q c d, (F.coeff x, x.1) ∈ Q := hF
  have hH' : ∀ x : MonomialExponents Q c d, (H.coeff x, x.1) ∈ Q := hH
  obtain ⟨x0, hx0, hinv⟩ : ∃ x0 : MonomialExponents Q c d, F.coeff x0 ≠ 0 ∧ ((F.coeff x0)⁻¹, -x0.1) ∈ Q := by
    by_contra hno
    have hno' : ∀ x0 : MonomialExponents Q c d, F.coeff x0 ≠ 0 → ((F.coeff x0)⁻¹, -x0.1) ∉ Q := fun x0 h0 h1 => hno ⟨x0, h0, h1⟩
    have hsum : evalMonomialAlgebra e Q y W F =
        ∑ i ∈ F.coeff.support, evalMonomialAlgebra e Q y W (AddMonoidAlgebra.single i (F.coeff i)) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
      rw [Finsupp.sum, map_sum]
    have hmem : evalMonomialAlgebra e Q y W F ∈ nonunitsIn R := by
      rw [hsum]
      refine sum_mem_nonunitsIn hS _ _ fun i hi => ?_
      rw [evalMonomialAlgebra_single]
      have hi0 : F.coeff i ≠ 0 := Finsupp.mem_support_iff.1 hi
      have hp : (i.2.prod fun j n => Sum.elim y W j ^ n) ∈ R := by
        refine hPR (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _)
        rcases j with j | j
        · exact Or.inl (Or.inr ⟨j, rfl⟩)
        · exact Or.inr ⟨j, rfl⟩
      have h2 := mul_mem_nonunitsIn hS hp (hN (F.coeff i, i.1) (hF' i) hi0 (hno' i hi0))
      have h3 : F.coeff i • (laurentMonomial e i.1 * i.2.prod fun j n => Sum.elim y W j ^ n) =
          (i.2.prod fun j n => Sum.elim y W j ^ n) * monomialTerm e (F.coeff i, i.1) := by
        rw [Algebra.smul_def]
        show _ = _ * (algebraMap k K (F.coeff i) * laurentMonomial e i.1)
        ring
      rw [h3]
      exact h2
    exact hmem.2 htU
  have hFH : F * AddMonoidAlgebra.single ((q.2, 0) : MonomialExponents Q c d) q.1 = H := by
    apply evalMonomialAlgebra_injective hI
    rw [← heq, map_mul, evalMonomialAlgebra_single]
    congr 1
    simp [monomialTerm, laurentMonomial, Algebra.smul_def]
  have hc : H.coeff (x0 + ((q.2, 0) : MonomialExponents Q c d)) = F.coeff x0 * q.1 := by
    rw [← hFH]
    refine AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul x0 (fun m' _ => ⟨fun hm => ?_, fun hm => by rw [hm]⟩)
    have e1 : m'.1 + q.2 = x0.1 + q.2 := congrArg Prod.fst hm
    have e2 : m'.2 + 0 = x0.2 + 0 := congrArg Prod.snd hm
    rw [add_zero, add_zero] at e2
    exact Prod.ext (add_right_cancel e1) e2
  have h1 : (F.coeff x0 * q.1, x0.1 + q.2) ∈ Q := by
    have h2 := hH' (x0 + ((q.2, 0) : MonomialExponents Q c d))
    rw [hc] at h2
    exact h2
  exact key _ _ hx0 hinv h1

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentInjectivity

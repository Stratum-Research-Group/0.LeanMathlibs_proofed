import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

abbrev MonomialExponents {k : Type u} {r : ℕ} (_Q : Set (k × (Fin r → ℤ))) (c d : ℕ) : Type := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

section
variable {r c d : ℕ} {B : Type*} [CommRing B]

noncomputable def monomialHom (m : Multiplicative (Fin r → ℤ) →* B) (z : Fin c ⊕ Fin d → B) :
    Multiplicative ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) →* B where
  toFun t := m (Multiplicative.ofAdd t.toAdd.1) * t.toAdd.2.prod fun i n => z i ^ n
  map_one' := by simp
  map_mul' := by
    intro s t
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    ring

lemma monomialHom_apply (m : Multiplicative (Fin r → ℤ) →* B) (z : Fin c ⊕ Fin d → B) (t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) :
    monomialHom m z (Multiplicative.ofAdd t) = m (Multiplicative.ofAdd t.1) * t.2.prod fun i n => z i ^ n := rfl

end

section
variable {k K : Type u} [Field K] {r : ℕ}

lemma laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

lemma laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

noncomputable def unitExponentHom (e : Fin r → Kˣ) (_Q : Set (k × (Fin r → ℤ))) : Multiplicative (Fin r → ℤ) →* K where
  toFun q := laurentMonomial e q.toAdd
  map_one' := by simp [laurentMonomial_zero]
  map_mul' := by intro a b; simp [laurentMonomial_add]

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ} (t : Fin m → Fin r → kˣ)

lemma zero_mem_polytopeMonoid (a : Fin r → ℤ) : ((0 : k), a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.zero_mem_polytopeMonoid a

lemma add_mem_polytopeMonoid {b b' : k} {a : Fin r → ℤ} (h : (b, a) ∈ polytopeMonoid vk t) (h' : (b', a) ∈ polytopeMonoid vk t) :
    (b + b', a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.add_mem_polytopeMonoid h h'

lemma mul_mem_polytopeMonoid {b b' : k} {a a' : Fin r → ℤ} (h : (b, a) ∈ polytopeMonoid vk t) (h' : (b', a') ∈ polytopeMonoid vk t) :
    (b * b', a + a') ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid (q := (b, a)) (q' := (b', a')) h h'

lemma const_mem_polytopeMonoid {c : k} (hc : vk c ≤ 1) : (c, (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc

lemma smul_mem_polytopeMonoid {c b : k} {a : Fin r → ℤ} (hc : vk c ≤ 1) (h : (b, a) ∈ polytopeMonoid vk t) : (c * b, a) ∈ polytopeMonoid vk t :=
  Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.integral_mul_mem_polytopeMonoid h hc

lemma sum_mem_polytopeMonoid {ι : Type*} (S : Finset ι) (F : ι → k) {a : Fin r → ℤ} (h : ∀ i ∈ S, (F i, a) ∈ polytopeMonoid vk t) :
    (∑ i ∈ S, F i, a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.sum_mem_polytopeMonoid S F h

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

def integralCoeffSubalgebra {Q : Set (k × (Fin r → ℤ))} (hQ : IsPolytopeMonoid vk Q) : Subalgebra vk.integer (AddMonoidAlgebra k (MonomialExponents Q c d)) where
  carrier := {f | ∀ x, (f.coeff x, x.1) ∈ Q}
  mul_mem' := by
    obtain ⟨m, t, -, rfl⟩ := hQ
    intro f g hf hg x
    classical
    rw [Set.mem_ofPred_eq] at hf hg
    show (_, _) ∈ _
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem_polytopeMonoid t _ _ fun a _ => sum_mem_polytopeMonoid t _ _ fun b _ => ?_
    dsimp only
    split_ifs with hab
    · rw [← hab]; exact mul_mem_polytopeMonoid t (hf a) (hg b)
    · exact zero_mem_polytopeMonoid t _
  add_mem' := by
    obtain ⟨m, t, -, rfl⟩ := hQ
    intro f g hf hg x
    rw [Set.mem_ofPred_eq] at hf hg
    show ((f + g).coeff x, x.1) ∈ _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem_polytopeMonoid t (hf x) (hg x)
  algebraMap_mem' := by
    obtain ⟨m, t, -, rfl⟩ := hQ
    intro b x
    classical
    show ((algebraMap vk.integer (AddMonoidAlgebra k (MonomialExponents (polytopeMonoid vk t) c d)) b).coeff x, x.1) ∈ _
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h0
    · rw [← h0]; exact (show ((b : k) * 1, (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t by simpa using const_mem_polytopeMonoid t b.2)
    · simpa using zero_mem_polytopeMonoid t x.1

lemma single_mem_integralCoeffSubalgebra {Q : Set (k × (Fin r → ℤ))} (hQ : IsPolytopeMonoid vk Q) (x : MonomialExponents Q c d) {b : k} (hb : (b, x.1) ∈ Q) :
    AddMonoidAlgebra.single x b ∈ integralCoeffSubalgebra hQ := by
  obtain ⟨m, t, -, rfl⟩ := hQ
  classical
  intro x'
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [← h]; exact hb
  · exact zero_mem_polytopeMonoid t _

variable (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)

noncomputable def evalMonomialAlgebra : AddMonoidAlgebra k (MonomialExponents Q c d) →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (MonomialExponents Q c d) (monomialHom (unitExponentHom e Q) (Sum.elim y W))

variable {e Q y W}

lemma evalMonomialAlgebra_single (t : MonomialExponents Q c d) (b : k) :
    evalMonomialAlgebra e Q y W (AddMonoidAlgebra.single t b) =
      b • (laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) := by
  rw [evalMonomialAlgebra, AddMonoidAlgebra.lift_single]; rfl

lemma evalMonomialAlgebra_injective (h : LogMonomialsLinearIndependent (k := k) e Q y W) : Function.Injective (evalMonomialAlgebra e Q y W) := by
  intro f g hfg
  apply AddMonoidAlgebra.coeff_injective
  apply h
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  rw [evalMonomialAlgebra, AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.lift_apply] at hfg
  exact hfg

lemma smul_monomial_mem_monoidTermAlgebra (t : MonomialExponents Q c d) {b : k} (hb : (b, t.1) ∈ Q) :
    (b • (laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n)) ∈ monoidTermAlgebra (vk := vk) e Q y W := by
  rw [← smul_mul_assoc]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin ?_) ?_
  · refine Or.inl (Or.inl ⟨(b, t.1), hb, ?_⟩)
    rw [Algebra.smul_def]; rfl
  · refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _
    rcases i with i | i
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

lemma monoidTermAlgebra_eq_image_evalMonomialAlgebra (hQ : IsPolytopeMonoid vk Q) :
    (monoidTermAlgebra (vk := vk) e Q y W : Set K) = evalMonomialAlgebra e Q y W '' (integralCoeffSubalgebra (c := c) (d := d) hQ : Set (AddMonoidAlgebra k (MonomialExponents Q c d))) := by
  apply le_antisymm
  · have hle : monoidTermAlgebra (vk := vk) e Q y W ≤ (integralCoeffSubalgebra (c := c) (d := d) hQ).map ((evalMonomialAlgebra e Q y W).restrictScalars vk.integer) := by
      refine Algebra.adjoin_le ?_
      obtain ⟨m, t, -, rfl⟩ := hQ
      rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · refine ⟨AddMonoidAlgebra.single (q.2, 0) q.1, single_mem_integralCoeffSubalgebra _ _ hq, ?_⟩
        change evalMonomialAlgebra e _ y W _ = _
        rw [evalMonomialAlgebra_single]; simp [monomialTerm, laurentMonomial, Algebra.smul_def]
      · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_integralCoeffSubalgebra _ _ (const_mem_polytopeMonoid t (by simp)), ?_⟩
        change evalMonomialAlgebra e _ y W _ = _
        rw [evalMonomialAlgebra_single]; simp [laurentMonomial_zero]
      · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_integralCoeffSubalgebra _ _ (const_mem_polytopeMonoid t (by simp)), ?_⟩
        change evalMonomialAlgebra e _ y W _ = _
        rw [evalMonomialAlgebra_single]; simp [laurentMonomial_zero]
    intro x hx
    obtain ⟨f, hf, hfx⟩ := Subalgebra.mem_map.1 (hle hx)
    exact ⟨f, hf, hfx⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [evalMonomialAlgebra, AddMonoidAlgebra.lift_apply]
    exact Subalgebra.sum_mem _ fun t _ => smul_monomial_mem_monoidTermAlgebra t (hf t)

noncomputable def integralCoeffSubalgebraEquiv (hQ : IsPolytopeMonoid vk Q) (h : LogMonomialsLinearIndependent (k := k) e Q y W) :
    integralCoeffSubalgebra (c := c) (d := d) hQ ≃ₐ[vk.integer] monoidTermAlgebra (vk := vk) e Q y W :=
  (AlgEquiv.ofInjective (((evalMonomialAlgebra e Q y W).restrictScalars vk.integer).comp (integralCoeffSubalgebra hQ).val)
    (fun f g hfg => Subtype.ext (evalMonomialAlgebra_injective h hfg))).trans
    (Subalgebra.equivOfEq _ _ (SetLike.coe_injective (by
      ext x
      rw [monoidTermAlgebra_eq_image_evalMonomialAlgebra hQ]
      constructor
      · rintro ⟨f, rfl⟩; exact ⟨f, f.2, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩)))

lemma integralCoeffSubalgebraEquiv_apply (hQ : IsPolytopeMonoid vk Q) (h : LogMonomialsLinearIndependent (k := k) e Q y W) (f : integralCoeffSubalgebra (c := c) (d := d) hQ) :
    (integralCoeffSubalgebraEquiv hQ h f : K) = evalMonomialAlgebra e Q y W f := rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps

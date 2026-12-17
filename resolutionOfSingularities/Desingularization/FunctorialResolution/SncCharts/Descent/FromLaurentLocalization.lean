import Desingularization.FunctorialResolution.SncCharts.Descent.Retractions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.Descent.FromLaurentLocalization
open IsLocalRing

universe u

section

section

variable {R : Type u} [CommRing R] {σ : Type} (c : σ → R)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.sub_C_aeval_mem_span (f : MvPolynomial σ R) :
    f - MvPolynomial.C (MvPolynomial.aeval c f) ∈
      Ideal.span (Set.range fun j => (MvPolynomial.X j - MvPolynomial.C (c j) : MvPolynomial σ R)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - MvPolynomial.C (MvPolynomial.aeval c (p + q)) =
        (p - MvPolynomial.C (MvPolynomial.aeval c p)) + (q - MvPolynomial.C (MvPolynomial.aeval c q)) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have e : p * MvPolynomial.X n - MvPolynomial.C (MvPolynomial.aeval c (p * MvPolynomial.X n)) =
        (p - MvPolynomial.C (MvPolynomial.aeval c p)) * MvPolynomial.X n +
          MvPolynomial.C (MvPolynomial.aeval c p) * (MvPolynomial.X n - MvPolynomial.C (c n)) := by
      simp only [map_mul, MvPolynomial.aeval_X]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨n, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isPrime_map_C (p : Ideal R) (hp : p.IsPrime) :
    (p.map (MvPolynomial.C : R →+* MvPolynomial σ R)).IsPrime := by
  rw [← Ideal.mk_ker (I := p), ← MvPolynomial.ker_map]
  exact RingHom.ker_isPrime _

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_polynomial : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.PolynomialDescent.{u} := by
  intro R _ _ _ σ _ c t h
  classical
  refine _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_retraction_localization (R := R) (A := MvPolynomial σ R) MvPolynomial.C (MvPolynomial.aeval c).toRingHom
    (fun r => by simp) (fun j => MvPolynomial.X j - MvPolynomial.C (c j)) (fun j => by simp)
    (fun f hf => by
      have := _root_.Desingularization.FunctorialResolution.SncCharts.Descent.sub_C_aeval_mem_span c f
      rwa [show MvPolynomial.aeval c f = 0 from hf, map_zero, sub_zero] at this)
    (fun j => AddMonoidHom.mk' (fun f => MvPolynomial.aeval c (MvPolynomial.pderiv j f)) (by intro f g; simp))
    (fun j f g => by simp [Derivation.leibniz, smul_eq_mul])
    (fun i j => by simp [MvPolynomial.pderiv_X, Pi.single_apply])
    (fun p hp => _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isPrime_map_C p hp) t h

end

section

section

variable {R : Type u} [CommRing R] {n : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.lift_one_single (g : Fin n →₀ ℤ) (r : R) :
    (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) (AddMonoidAlgebra.single g r) = r := by
  rw [AddMonoidAlgebra.lift_single]; simp

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.laurent_sub_augmentation_mem (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    f - algebraMap R _ ((AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) f) ∈
      Ideal.span (Set.range fun j : Fin n =>
        (AddMonoidAlgebra.single (Finsupp.single j 1) 1 - 1 : AddMonoidAlgebra R (Fin n →₀ ℤ))) := by
  set I := Ideal.span (Set.range fun j : Fin n =>
    (AddMonoidAlgebra.single (Finsupp.single j 1) 1 - 1 : AddMonoidAlgebra R (Fin n →₀ ℤ))) with hI
  let H : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {g | (AddMonoidAlgebra.single g (1 : R) - 1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) ∈ I}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        have e : (AddMonoidAlgebra.single (a + b) (1 : R) - 1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) =
            AddMonoidAlgebra.single a 1 * (AddMonoidAlgebra.single b 1 - 1) + (AddMonoidAlgebra.single a 1 - 1) := by
          rw [mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]; ring
        rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) ha
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, ← AddMonoidAlgebra.one_def, sub_self]; exact Ideal.zero_mem _
      neg_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at *
        have e : (AddMonoidAlgebra.single (-a) (1 : R) - 1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) =
            -(AddMonoidAlgebra.single (-a) 1 * (AddMonoidAlgebra.single a 1 - 1)) := by
          rw [mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, mul_one, neg_add_cancel,
            ← AddMonoidAlgebra.one_def]; ring
        rw [e]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ ha) }
  have hH : ∀ g, g ∈ H := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => exact H.zero_mem
    | add f g hf hg => exact H.add_mem hf hg
    | single a b =>
      rw [← Finsupp.smul_single_one]
      exact H.zsmul_mem (show (AddMonoidAlgebra.single (Finsupp.single a 1) (1 : R) - 1 :
        AddMonoidAlgebra R (Fin n →₀ ℤ)) ∈ I from Ideal.subset_span ⟨a, rfl⟩) b
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    have e : p + q - algebraMap R _ ((AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) (p + q)) =
        (p - algebraMap R _ ((AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) p)) +
          (q - algebraMap R _ ((AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) q)) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | single g r =>
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.Descent.lift_one_single]
    have e : (AddMonoidAlgebra.single g r - algebraMap R _ r : AddMonoidAlgebra R (Fin n →₀ ℤ)) =
        algebraMap R _ r * (AddMonoidAlgebra.single g 1 - 1) := by
      rw [mul_sub, mul_one, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rfl
    rw [e]; exact Ideal.mul_mem_left _ _ (hH g)

end

end

section

section

variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative (j : Fin n) : AddMonoidAlgebra R (Fin n →₀ ℤ) →+ R :=
  AddMonoidHom.mk' (fun f => f.coeff.sum (fun g r => ((g j : ℤ) : R) * r)) (by
    intro f g
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (by intros; ring))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_single (j : Fin n) (g : Fin n →₀ ℤ) (r : R) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative j (AddMonoidAlgebra.single g r) = ((g j : ℤ) : R) * r := by
  simp [_root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_mul (j : Fin n) (f g : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative j (f * g) = (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) f * _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative j g +
      (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) g * _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative j f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | single a r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | single b s =>
      rw [AddMonoidAlgebra.single_mul_single, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_single, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_single, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_single, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.lift_one_single, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.lift_one_single]
      simp only [Finsupp.add_apply, Int.cast_add]; ring

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isPrime_map_laurent (p : Ideal R) (hp : p.IsPrime) :
    (p.map (algebraMap R (AddMonoidAlgebra R (Fin n →₀ ℤ)))).IsPrime := by
  have e : p.map (algebraMap R (AddMonoidAlgebra R (Fin n →₀ ℤ))) =
      RingHom.ker (AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) (Ideal.Quotient.mk p)) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        AddMonoidAlgebra.mapRingHom_single, Algebra.algebraMap_self, RingHom.id_apply,
        Ideal.Quotient.eq_zero_iff_mem.2 hx, AddMonoidAlgebra.single_zero]
    · intro f hf
      have hc : ∀ g, f.coeff g ∈ p := fun g => by
        have := congrArg (fun x => AddMonoidAlgebra.coeff x g) (RingHom.mem_ker.1 hf)
        simp only [AddMonoidAlgebra.coeff_mapRingHom] at this
        exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)
      rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
      refine Ideal.sum_mem _ fun g _ => ?_
      have e2 : (AddMonoidAlgebra.single g (f.coeff g) : AddMonoidAlgebra R (Fin n →₀ ℤ)) =
          algebraMap R _ (f.coeff g) * AddMonoidAlgebra.single g 1 := by
        rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add,
          mul_one]; rfl
      rw [e2]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc g))
  rw [e]
  have := hp
  exact RingHom.ker_isPrime _

end

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_laurent : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.LaurentDescent.{u} := by
  intro R _ _ _ n t h
  classical
  have : AddMonoid.FG (Fin n →₀ ℤ) := by
    rw [← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]; infer_instance
  have : Algebra.FiniteType R (AddMonoidAlgebra R (Fin n →₀ ℤ)) := AddMonoidAlgebra.finiteType_of_fg _ _
  have : IsNoetherianRing (AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
    Algebra.FiniteType.isNoetherianRing R (AddMonoidAlgebra R (Fin n →₀ ℤ))
  refine _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_retraction_localization (R := R) (A := AddMonoidAlgebra R (Fin n →₀ ℤ)) (algebraMap R _)
    (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1).toRingHom
    (fun r => by
      show (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) (AddMonoidAlgebra.single 0 r) = r
      exact _root_.Desingularization.FunctorialResolution.SncCharts.Descent.lift_one_single 0 r)
    (fun j => AddMonoidAlgebra.single (Finsupp.single j 1) 1 - 1)
    (fun j => by
      show (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) (AddMonoidAlgebra.single (Finsupp.single j 1) 1 - 1) = 0
      rw [map_sub, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.lift_one_single, map_one, sub_self])
    (fun f hf => by
      have := _root_.Desingularization.FunctorialResolution.SncCharts.Descent.laurent_sub_augmentation_mem f
      rwa [show (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1) f = 0 from hf, map_zero, sub_zero] at this)
    _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative (fun j f g => _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_mul j f g)
    (fun i j => by
      rw [map_sub, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_single, AddMonoidAlgebra.one_def, _root_.Desingularization.FunctorialResolution.SncCharts.Descent.logDerivative_single, Finsupp.single_apply]
      split_ifs <;> simp)
    (fun p hp => _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isPrime_map_laurent p hp) t h

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.isSimpleNormalCrossing_of_polynomial_localization : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.PolynomialDescent.{u} := _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_polynomial

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.isSimpleNormalCrossing_of_laurent_localization : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.LaurentDescent.{u} := _root_.Desingularization.FunctorialResolution.SncCharts.Descent.isSimpleNormalCrossing_of_laurent

end

end Desingularization.FunctorialResolution.SncCharts.Descent.FromLaurentLocalization

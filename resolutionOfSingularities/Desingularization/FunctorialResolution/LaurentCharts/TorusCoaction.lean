import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.LaurentCharts.TorusCoaction
universe u

section

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCharacter (K : Type u) [Field K] (r : ℕ) :
    Multiplicative (Fin r → ℤ) →* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (Fin r → ℤ) where
  toFun n := AddMonoidAlgebra.single (Multiplicative.toAdd n)
    (AddMonoidAlgebra.single (Multiplicative.toAdd n) (1 : K))
  map_one' := rfl
  map_mul' a b := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, toAdd_mul, mul_one]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction (K : Type u) [Field K] (r : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (Fin r → ℤ) :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp AddMonoidAlgebra.singleZeroRingHom)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.torusCharacter K r) fun _ _ => Commute.all _ _

end

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction_single (n : Fin r → ℤ) (c : K) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction K r (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single n (AddMonoidAlgebra.single n c) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  show AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 c) *
    AddMonoidAlgebra.single n (AddMonoidAlgebra.single n (1 : K)) = _
  simp only [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_torusCoaction (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction K r f).coeff m = AddMonoidAlgebra.single m (f.coeff m) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, AddMonoidAlgebra.single_zero]
  | add f g hf hg => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.single_add]
  | single n c =>
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : n = m
    · subst h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · simp only [Finsupp.single_apply, if_neg h, AddMonoidAlgebra.single_zero]

end

end

end Desingularization.FunctorialResolution.LaurentCharts.TorusCoaction

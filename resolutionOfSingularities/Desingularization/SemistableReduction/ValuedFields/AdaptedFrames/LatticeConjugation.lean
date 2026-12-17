import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedSubsets
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

lemma sum_finite_support_apply {R A : Type*} [AddCommMonoid A] [Zero R] (c : M →₀ R) (F : M → R → A) :
    ∃ (r : ℕ) (e : Fin r ≃ c.support), c.sum F = ∑ s, F (e s) (c (e s)) := by
  classical
  refine ⟨c.support.card, c.support.equivFin.symm, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (c.support.equivFin.symm.sum_comp (fun x : c.support => F x (c x))).symm

noncomputable def unitMonoidHom : M →* P := ((η : K →+* P).comp (M.val : M →+* K) : M →+* P)

noncomputable def mapExtension : MonoidAlgebra S.K' M →ₐ[S.K'] P := MonoidAlgebra.lift S.K' P M (unitMonoidHom (η := η) (M := M))

lemma coefficientMap_apply (c : MonoidAlgebra S.K' M) :
    S.mapExtension c = c.coeff.sum fun a b => (b : P) * η a := by
  rw [mapExtension, MonoidAlgebra.lift_apply]; rfl

lemma coefficientMap_single (h : M) (b : S.K') : S.mapExtension (MonoidAlgebra.single h b) = (b : P) * η h := by
  rw [mapExtension, MonoidAlgebra.lift_single]; rfl

noncomputable def mapQuotient (Q : M →+* P) : MonoidAlgebra S.K' M →ₐ[S.K'] P :=
  MonoidAlgebra.lift S.K' P M (Q : M →* P)

lemma quotientMap_apply (Q : M →+* P) (c : MonoidAlgebra S.K' M) :
    S.mapQuotient Q c = c.coeff.sum fun a b => (b : P) * Q a := by
  rw [mapQuotient, MonoidAlgebra.lift_apply]; rfl

lemma quotientMap_single (Q : M →+* P) (h : M) (b : S.K') :
    S.mapQuotient Q (MonoidAlgebra.single h b) = (b : P) * Q h := by
  rw [mapQuotient, MonoidAlgebra.lift_single]; rfl

variable [CompleteSpace P]

lemma nonempty_iso {A : Subfield P} (hA : S.Smallness A) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgen : IsGenerator (residueFieldMap A) (fun l => residueElement (z l))) (Q : M →+* P) (hQ : ∀ h, Q h = evalAt z (S.ex h))
    (c : MonoidAlgebra S.K' M) : ‖S.mapQuotient Q c‖ = ‖S.mapExtension c‖ := by
  obtain ⟨r, e, h1⟩ := sum_finite_support_apply c.coeff (fun a (b : S.K') => (b : P) * Q a)
  have h2 : c.coeff.sum (fun a (b : S.K') => (b : P) * η a) = ∑ s, (c.coeff (e s) : P) * η (e s : M) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.coeff.support]
    exact (e.sum_comp (fun x : c.coeff.support => (c.coeff x : P) * η (x : M))).symm
  rw [quotientMap_apply, coefficientMap_apply, h1, h2]
  simp only [hQ]
  rw [← isLinearMap_eval (fun s => (c.coeff (e s) : P)) (fun s => S.ex (e s)) (fun s => S.restr _) hz,
    norm_eval_generator (S.isRestricted_linear _ _) (fun I => ?_) hz hgen,
    S.supNorm_linear_eq hA.K'A hA.exA hA.small _ (fun s => (c.coeff (e s)).2)]
  rw [map_sum]
  exact A.sum_mem fun s _ => by
    rw [map_smul, smul_eq_mul]; exact A.mul_mem (hA.K'A (c.coeff (e s)).2) (hA.exA _ _)

def latticeSet : Set P := {x | ∃ a b : MonoidAlgebra S.K' M, S.mapExtension b ≠ 0 ∧ x = S.mapExtension a / S.mapExtension b}

noncomputable def latticeFun : Subfield P where
  carrier := S.latticeSet
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', by
      rw [map_mul, map_mul]; field_simp⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    by_cases ha : S.mapExtension a = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [ha, zero_div, _root_.inv_zero, map_zero, zero_div]⟩
    · exact ⟨b, a, ha, by rw [inv_div]⟩

lemma well_defined (Q : M →+* P) (hiso : ∀ c, ‖S.mapQuotient Q c‖ = ‖S.mapExtension c‖) {a b a' b' : MonoidAlgebra S.K' M}
    (hb : S.mapExtension b ≠ 0) (hb' : S.mapExtension b' ≠ 0) (h : S.mapExtension a / S.mapExtension b = S.mapExtension a' / S.mapExtension b') :
    S.mapQuotient Q a / S.mapQuotient Q b = S.mapQuotient Q a' / S.mapQuotient Q b' := by
  have hqb : S.mapQuotient Q b ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb
  have hqb' : S.mapQuotient Q b' ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb'
  have h1 : S.mapExtension (a * b' - a' * b) = 0 := by
    rw [map_sub, map_mul, map_mul]
    rw [div_eq_div_iff hb hb'] at h
    rw [h, sub_self]
  have h2 : S.mapQuotient Q (a * b' - a' * b) = 0 := by rw [← norm_eq_zero, hiso, h1, norm_zero]
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h2
  rw [div_eq_div_iff hqb hqb']; exact h2

noncomputable def conjugationField (Q : M →+* P) (x : S.latticeFun) : P :=
  S.mapQuotient Q (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.mapExtension b ≠ 0 ∧ (x : P) = S.mapExtension a / S.mapExtension b).choose /
    S.mapQuotient Q (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.mapExtension b ≠ 0 ∧ (x : P) = S.mapExtension a / S.mapExtension b).choose_spec.choose

lemma permutation_eq (Q : M →+* P) (hiso : ∀ c, ‖S.mapQuotient Q c‖ = ‖S.mapExtension c‖) (x : S.latticeFun) (a b : MonoidAlgebra S.K' M)
    (hb : S.mapExtension b ≠ 0) (hx : (x : P) = S.mapExtension a / S.mapExtension b) : S.conjugationField Q x = S.mapQuotient Q a / S.mapQuotient Q b := by
  have hs := (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.mapExtension b ≠ 0 ∧ (x : P) = S.mapExtension a / S.mapExtension b).choose_spec.choose_spec
  exact S.well_defined Q hiso hs.1 hb (hs.2.symm.trans hx)

noncomputable def conjugation (Q : M →+* P) (hiso : ∀ c, ‖S.mapQuotient Q c‖ = ‖S.mapExtension c‖) : S.latticeFun →+* P where
  toFun := S.conjugationField Q
  map_one' := by
    rw [S.permutation_eq Q hiso 1 1 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]
  map_mul' x y := by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    rw [S.permutation_eq Q hiso x a b hb hx, S.permutation_eq Q hiso y a' b' hb' hy,
      S.permutation_eq Q hiso (x * y) (a * a') (b * b') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [Subfield.coe_mul, hx, hy, map_mul, map_mul]; field_simp)]
    rw [map_mul, map_mul]; field_simp
  map_zero' := by
    rw [S.permutation_eq Q hiso 0 0 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    have hqb : S.mapQuotient Q b ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb
    have hqb' : S.mapQuotient Q b' ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb'
    rw [S.permutation_eq Q hiso x a b hb hx, S.permutation_eq Q hiso y a' b' hb' hy,
      S.permutation_eq Q hiso (x + y) (a * b' + a' * b) (b * b') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [Subfield.coe_add, hx, hy, map_add, map_mul, map_mul, map_mul]; field_simp)]
    rw [map_add, map_mul, map_mul, map_mul]; field_simp

lemma permutation_apply (Q : M →+* P) (hiso : ∀ c, ‖S.mapQuotient Q c‖ = ‖S.mapExtension c‖) (x : S.latticeFun) (a b : MonoidAlgebra S.K' M)
    (hb : S.mapExtension b ≠ 0) (hx : (x : P) = S.mapExtension a / S.mapExtension b) : S.conjugation Q hiso x = S.mapQuotient Q a / S.mapQuotient Q b :=
  S.permutation_eq Q hiso x a b hb hx

lemma coefficientMap_mem (c : MonoidAlgebra S.K' M) : S.mapExtension c ∈ S.N := by
  rw [coefficientMap_apply, Finsupp.sum]
  exact S.N.sum_mem fun a _ => S.N.mul_mem (S.K'_N (c.coeff a).2) (S.ηN _)

theorem universal_at (hU : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) {A : Subfield P} (hA : S.Smallness A) {z : Fin m → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) (hgen : IsGenerator (residueFieldMap A) (fun l => residueElement (z l))) :
    ∃ g₀ : P ≃+* P, (∀ x, ‖g₀ x‖ = ‖x‖) ∧ (∀ x ∈ S.K', g₀ x = x) ∧
      ∀ h : M, g₀ (η h) = evalAt z (S.ex h) := by
  obtain ⟨gz, -, hgz, -⟩ := S.trans z hz
  set Q : M →+* P := (gz : P →+* P).comp ((η : K →+* P).comp (M.val : M →+* K)) with hQdef
  have hQ : ∀ h, Q h = evalAt z (S.ex h) := fun h => by rw [← hgz h]; rfl
  have hiso := S.nonempty_iso hA hz hgen Q hQ
  have hone : S.mapExtension 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hσ : ∀ x : S.latticeFun, ‖S.conjugation Q hiso x‖ = ‖(x : P)‖ := fun x => by
    obtain ⟨a, b, hb, hx⟩ := x.2
    rw [S.permutation_apply Q hiso x a b hb hx, hx, norm_div, norm_div, hiso, hiso]
  have hLN : (S.latticeFun : Set P) ⊆ S.N := by
    rintro _ ⟨a, b, -, rfl⟩
    exact S.N.div_mem (S.coefficientMap_mem a) (S.coefficientMap_mem b)
  have hcard : #S.latticeFun < #(residue P) :=
    (Cardinal.mk_le_mk_of_subset hLN).trans_lt S.small.2
  obtain ⟨g, hg, hgσ⟩ := hU P ⟨S.ac, S.sphP, S.onto⟩ S.latticeFun (S.conjugation Q hiso) hσ (Or.inl ⟨S.small.1, hcard⟩)
  refine ⟨g, hg, fun x hx => ?_, fun h => ?_⟩
  · have hxL : x ∈ S.latticeFun := ⟨MonoidAlgebra.single 1 ⟨x, hx⟩, 1, hone, by
      rw [map_one, div_one, coefficientMap_single]; simp⟩
    have := hgσ ⟨x, hxL⟩
    rw [S.permutation_apply Q hiso ⟨x, hxL⟩ (MonoidAlgebra.single 1 ⟨x, hx⟩) 1 hone
      (by rw [map_one, div_one, coefficientMap_single]; simp)] at this
    rw [this, map_one, div_one, quotientMap_single, map_one, mul_one]
  · have hxL : η h ∈ S.latticeFun := ⟨MonoidAlgebra.single h 1, 1, hone, by
      rw [map_one, div_one, coefficientMap_single]; simp⟩
    have := hgσ ⟨η h, hxL⟩
    rw [S.permutation_apply Q hiso ⟨η h, hxL⟩ (MonoidAlgebra.single h 1) 1 hone
      (by rw [map_one, div_one, coefficientMap_single]; simp)] at this
    rw [this, map_one, div_one, quotientMap_single, ← hQ]; simp

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

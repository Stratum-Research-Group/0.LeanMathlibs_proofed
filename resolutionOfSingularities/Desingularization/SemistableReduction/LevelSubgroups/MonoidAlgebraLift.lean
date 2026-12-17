import Desingularization.SemistableReduction.LevelSubgroups.SupNormPreservingMaps
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

lemma exists_fin_sum_eq_finsupp_sum {R A : Type*} [AddCommMonoid A] [Zero R] (c : M →₀ R) (F : M → R → A) :
    ∃ (r : ℕ) (e : Fin r ≃ c.support), c.sum F = ∑ s, F (e s) (c (e s)) := by
  classical
  refine ⟨c.support.card, c.support.equivFin.symm, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (c.support.equivFin.symm.sum_comp (fun x : c.support => F x (c x))).symm

noncomputable def imageMonoidHom : M →* P := ((η : K →+* P).comp (M.val : M →+* K) : M →+* P)

noncomputable def monoidAlgebraLift : MonoidAlgebra S.K' M →ₐ[S.K'] P := MonoidAlgebra.lift S.K' P M (imageMonoidHom (η := η) (M := M))

lemma monoidAlgebraLift_apply (c : MonoidAlgebra S.K' M) :
    S.monoidAlgebraLift c = c.coeff.sum fun a b => (b : P) * η a := by
  rw [monoidAlgebraLift, MonoidAlgebra.lift_apply]; rfl

lemma monoidAlgebraLift_single (h : M) (b : S.K') : S.monoidAlgebraLift (MonoidAlgebra.single h b) = (b : P) * η h := by
  rw [monoidAlgebraLift, MonoidAlgebra.lift_single]; rfl

noncomputable def monoidAlgebraLiftOf (Q : M →+* P) : MonoidAlgebra S.K' M →ₐ[S.K'] P :=
  MonoidAlgebra.lift S.K' P M (Q : M →* P)

lemma monoidAlgebraLiftOf_apply (Q : M →+* P) (c : MonoidAlgebra S.K' M) :
    S.monoidAlgebraLiftOf Q c = c.coeff.sum fun a b => (b : P) * Q a := by
  rw [monoidAlgebraLiftOf, MonoidAlgebra.lift_apply]; rfl

lemma monoidAlgebraLiftOf_single (Q : M →+* P) (h : M) (b : S.K') :
    S.monoidAlgebraLiftOf Q (MonoidAlgebra.single h b) = (b : P) * Q h := by
  rw [monoidAlgebraLiftOf, MonoidAlgebra.lift_single]; rfl

variable [CompleteSpace P]

lemma norm_monoidAlgebraLiftOf_eq_of_isGeneric {A : Subfield P} (hA : S.IsSmallSubfield A) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgen : IsGeneric (residueSubfield A) (fun l => residue (z l))) (Q : M →+* P) (hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h))
    (c : MonoidAlgebra S.K' M) : ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖ := by
  obtain ⟨r, e, h1⟩ := exists_fin_sum_eq_finsupp_sum c.coeff (fun a (b : S.K') => (b : P) * Q a)
  have h2 : c.coeff.sum (fun a (b : S.K') => (b : P) * η a) = ∑ s, (c.coeff (e s) : P) * η (e s : M) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.coeff.support]
    exact (e.sum_comp (fun x : c.coeff.support => (c.coeff x : P) * η (x : M))).symm
  rw [monoidAlgebraLiftOf_apply, monoidAlgebraLift_apply, h1, h2]
  simp only [hQ]
  rw [← eval_sum_smul (fun s => (c.coeff (e s) : P)) (fun s => S.ex (e s)) (fun s => S.restr _) hz,
    norm_eval_eq_supNorm_of_isGeneric (S.isRestricted_sum_smul_expansion _ _) (fun I => ?_) hz hgen,
    S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ (fun s => (c.coeff (e s)).2)]
  rw [map_sum]
  exact A.sum_mem fun s _ => by
    rw [map_smul, smul_eq_mul]; exact A.mul_mem (hA.K'A (c.coeff (e s)).2) (hA.exA _ _)

def fractionSet : Set P := {x | ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ x = S.monoidAlgebraLift a / S.monoidAlgebraLift b}

noncomputable def fractionSubfield : Subfield P where
  carrier := S.fractionSet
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
    by_cases ha : S.monoidAlgebraLift a = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [ha, zero_div, _root_.inv_zero, map_zero, zero_div]⟩
    · exact ⟨b, a, ha, by rw [inv_div]⟩

lemma monoidAlgebraLiftOf_div_eq_of_div_eq (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) {a b a' b' : MonoidAlgebra S.K' M}
    (hb : S.monoidAlgebraLift b ≠ 0) (hb' : S.monoidAlgebraLift b' ≠ 0) (h : S.monoidAlgebraLift a / S.monoidAlgebraLift b = S.monoidAlgebraLift a' / S.monoidAlgebraLift b') :
    S.monoidAlgebraLiftOf Q a / S.monoidAlgebraLiftOf Q b = S.monoidAlgebraLiftOf Q a' / S.monoidAlgebraLiftOf Q b' := by
  have hqb : S.monoidAlgebraLiftOf Q b ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb
  have hqb' : S.monoidAlgebraLiftOf Q b' ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb'
  have h1 : S.monoidAlgebraLift (a * b' - a' * b) = 0 := by
    rw [map_sub, map_mul, map_mul]
    rw [div_eq_div_iff hb hb'] at h
    rw [h, sub_self]
  have h2 : S.monoidAlgebraLiftOf Q (a * b' - a' * b) = 0 := by rw [← norm_eq_zero, hiso, h1, norm_zero]
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h2
  rw [div_eq_div_iff hqb hqb']; exact h2

noncomputable def extend (Q : M →+* P) (x : S.fractionSubfield) : P :=
  S.monoidAlgebraLiftOf Q (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b).choose /
    S.monoidAlgebraLiftOf Q (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b).choose_spec.choose

lemma extend_eq_div (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) (x : S.fractionSubfield) (a b : MonoidAlgebra S.K' M)
    (hb : S.monoidAlgebraLift b ≠ 0) (hx : (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b) : S.extend Q x = S.monoidAlgebraLiftOf Q a / S.monoidAlgebraLiftOf Q b := by
  have hs := (x.2 : ∃ a b : MonoidAlgebra S.K' M, S.monoidAlgebraLift b ≠ 0 ∧ (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b).choose_spec.choose_spec
  exact S.monoidAlgebraLiftOf_div_eq_of_div_eq Q hiso hs.1 hb (hs.2.symm.trans hx)

noncomputable def extendRingHom (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) : S.fractionSubfield →+* P where
  toFun := S.extend Q
  map_one' := by
    rw [S.extend_eq_div Q hiso 1 1 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]
  map_mul' x y := by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    rw [S.extend_eq_div Q hiso x a b hb hx, S.extend_eq_div Q hiso y a' b' hb' hy,
      S.extend_eq_div Q hiso (x * y) (a * a') (b * b') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [Subfield.coe_mul, hx, hy, map_mul, map_mul]; field_simp)]
    rw [map_mul, map_mul]; field_simp
  map_zero' := by
    rw [S.extend_eq_div Q hiso 0 0 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    have hqb : S.monoidAlgebraLiftOf Q b ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb
    have hqb' : S.monoidAlgebraLiftOf Q b' ≠ 0 := by rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hb'
    rw [S.extend_eq_div Q hiso x a b hb hx, S.extend_eq_div Q hiso y a' b' hb' hy,
      S.extend_eq_div Q hiso (x + y) (a * b' + a' * b) (b * b') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [Subfield.coe_add, hx, hy, map_add, map_mul, map_mul, map_mul]; field_simp)]
    rw [map_add, map_mul, map_mul, map_mul]; field_simp

lemma extendRingHom_apply_eq_div (Q : M →+* P) (hiso : ∀ c, ‖S.monoidAlgebraLiftOf Q c‖ = ‖S.monoidAlgebraLift c‖) (x : S.fractionSubfield) (a b : MonoidAlgebra S.K' M)
    (hb : S.monoidAlgebraLift b ≠ 0) (hx : (x : P) = S.monoidAlgebraLift a / S.monoidAlgebraLift b) : S.extendRingHom Q hiso x = S.monoidAlgebraLiftOf Q a / S.monoidAlgebraLiftOf Q b :=
  S.extend_eq_div Q hiso x a b hb hx

lemma monoidAlgebraLift_mem_smallField (c : MonoidAlgebra S.K' M) : S.monoidAlgebraLift c ∈ S.N := by
  rw [monoidAlgebraLift_apply, Finsupp.sum]
  exact S.N.sum_mem fun a _ => S.N.mul_mem (S.K'_N (c.coeff a).2) (S.ηN _)

theorem exists_isometry_map_eq_evalAt_of_isGeneric (hU : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) {A : Subfield P} (hA : S.IsSmallSubfield A) {z : Fin m → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) (hgen : IsGeneric (residueSubfield A) (fun l => residue (z l))) :
    ∃ g₀ : P ≃+* P, (∀ x, ‖g₀ x‖ = ‖x‖) ∧ (∀ x ∈ S.K', g₀ x = x) ∧
      ∀ h : M, g₀ (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) := by
  obtain ⟨gz, -, hgz, -⟩ := S.trans z hz
  set Q : M →+* P := (gz : P →+* P).comp ((η : K →+* P).comp (M.val : M →+* K)) with hQdef
  have hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) := fun h => by rw [← hgz h]; rfl
  have hiso := S.norm_monoidAlgebraLiftOf_eq_of_isGeneric hA hz hgen Q hQ
  have hone : S.monoidAlgebraLift 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hσ : ∀ x : S.fractionSubfield, ‖S.extendRingHom Q hiso x‖ = ‖(x : P)‖ := fun x => by
    obtain ⟨a, b, hb, hx⟩ := x.2
    rw [S.extendRingHom_apply_eq_div Q hiso x a b hb hx, hx, norm_div, norm_div, hiso, hiso]
  have hLN : (S.fractionSubfield : Set P) ⊆ S.N := by
    rintro _ ⟨a, b, -, rfl⟩
    exact S.N.div_mem (S.monoidAlgebraLift_mem_smallField a) (S.monoidAlgebraLift_mem_smallField b)
  have hcard : Cardinal.mk S.fractionSubfield < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    (Cardinal.mk_le_mk_of_subset hLN).trans_lt S.small.2
  obtain ⟨g, hg, hgσ⟩ := hU P ⟨S.ac, S.sphP, S.onto⟩ S.fractionSubfield (S.extendRingHom Q hiso) hσ (Or.inl ⟨S.small.1, hcard⟩)
  refine ⟨g, hg, fun x hx => ?_, fun h => ?_⟩
  · have hxL : x ∈ S.fractionSubfield := ⟨MonoidAlgebra.single 1 ⟨x, hx⟩, 1, hone, by
      rw [map_one, div_one, monoidAlgebraLift_single]; simp⟩
    have := hgσ ⟨x, hxL⟩
    rw [S.extendRingHom_apply_eq_div Q hiso ⟨x, hxL⟩ (MonoidAlgebra.single 1 ⟨x, hx⟩) 1 hone
      (by rw [map_one, div_one, monoidAlgebraLift_single]; simp)] at this
    rw [this, map_one, div_one, monoidAlgebraLiftOf_single, map_one, mul_one]
  · have hxL : η h ∈ S.fractionSubfield := ⟨MonoidAlgebra.single h 1, 1, hone, by
      rw [map_one, div_one, monoidAlgebraLift_single]; simp⟩
    have := hgσ ⟨η h, hxL⟩
    rw [S.extendRingHom_apply_eq_div Q hiso ⟨η h, hxL⟩ (MonoidAlgebra.single h 1) 1 hone
      (by rw [map_one, div_one, monoidAlgebraLift_single]; simp)] at this
    rw [this, map_one, div_one, monoidAlgebraLiftOf_single, ← hQ]; simp

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

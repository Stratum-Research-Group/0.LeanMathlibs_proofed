import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialValuation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {r : ℕ} (A : Subalgebra k K)
  (Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)

noncomputable def evalMonomials : AddMonoidAlgebra A Q' →+* K :=
  AddMonoidAlgebra.liftNCRingHom (A.val : A →+* K)
    ((laurentMonomialHom e).comp (AddMonoidHom.toMultiplicative Q'.subtype)) (fun _ _ => Commute.all _ _)

theorem evalMonomials_single (q : Q') (a : A) : evalMonomials A Q' e (AddMonoidAlgebra.single q a) = (a : K) * unitMonomial e q := by
  simp [evalMonomials, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single, laurentMonomialHom]

theorem evalMonomials_eq_sum (f : AddMonoidAlgebra A Q') :
    evalMonomials A Q' e f = ∑ q ∈ f.coeff.support, (f.coeff q : K) * unitMonomial e q := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl (fun q _ => evalMonomials_single A Q' e q (f.coeff q))

variable {A Q' e}

theorem exists_evalMonomials_eq {A' : Subalgebra k K} (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
    {x : K} (hx : x ∈ A') : ∃ f, evalMonomials A Q' e f = x := by
  subst hA'
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · exact ⟨AddMonoidAlgebra.single 0 ⟨x, hx⟩, by rw [evalMonomials_single]; simp [unitMonomial_zero]⟩
    · exact ⟨AddMonoidAlgebra.single ⟨q, hq⟩ 1, by rw [evalMonomials_single]; simp⟩
  | algebraMap c =>
    exact ⟨AddMonoidAlgebra.single 0 (algebraMap k A c), by rw [evalMonomials_single]; simp [unitMonomial_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨f + g, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨f * g, map_mul _ _ _⟩

theorem exists_evalMonomials_eq_support_subset {A' : Subalgebra k K} (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
    {G : Set (Fin r → ℤ)} (hG : ∀ a ∈ Q', ∀ b ∈ G, a + b ∈ G) {x : K}
    (hx : x ∈ spanIn A' {y | ∃ m ∈ Q', m ∈ G ∧ y = unitMonomial e m}) :
    ∃ f : AddMonoidAlgebra A Q', evalMonomials A Q' e f = x ∧ ∀ q ∈ f.coeff.support, (q : Fin r → ℤ) ∈ G := by
  classical
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, hm, hmG, rfl⟩ := hy
    refine ⟨AddMonoidAlgebra.single ⟨m, hm⟩ 1, by rw [evalMonomials_single]; simp, ?_⟩
    intro q hq
    rw [AddMonoidAlgebra.coeff_single] at hq
    have := Finsupp.support_single_subset hq
    rw [Finset.mem_singleton] at this
    rw [this]
    exact hmG
  | zero => exact ⟨0, map_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, rfl, hf⟩ := hx
    obtain ⟨g, rfl, hg⟩ := hy
    refine ⟨f + g, map_add _ _ _, fun q hq => ?_⟩
    rw [AddMonoidAlgebra.coeff_add] at hq
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
    · exact hf q h
    · exact hg q h
  | smul c y _ hy =>
    obtain ⟨f, rfl, hf⟩ := hy
    obtain ⟨g, hg⟩ := exists_evalMonomials_eq hA' c.2
    refine ⟨g * f, ?_, fun q hq => ?_⟩
    · rw [map_mul, hg, Subalgebra.smul_def, smul_eq_mul]
    · obtain ⟨q1, -, q2, hq2, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset g f hq)
      exact hG _ q1.2 _ (hf q2 hq2)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mul_mem_spanIn_of_mem_spanIn_localizationAt {B : Subalgebra k K} {P : Ideal B} (hP : P.IsPrime) {S : Set K} {x : K}
    (hx : x ∈ spanIn (localizationAt B P) S) : ∃ d : B, d ∉ P ∧ (d : K) * x ∈ spanIn B S := by
  have h1 : (1 : B) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, h1, by simp only [OneMemClass.coe_one, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨1, h1, by rw [mul_zero]; exact zero_mem_spanIn⟩
  | add x y _ _ hx hy =>
    obtain ⟨d1, hd1, h1x⟩ := hx
    obtain ⟨d2, hd2, h2y⟩ := hy
    refine ⟨d1 * d2, fun h => (hP.mem_or_mem h).elim hd1 hd2, ?_⟩
    have : ((d1 * d2 : B) : K) * (x + y) = (d2 : K) * ((d1 : K) * x) + (d1 : K) * ((d2 : K) * y) := by
      push_cast; ring
    rw [this]
    exact add_mem_spanIn (mul_mem_spanIn d2.2 h1x) (mul_mem_spanIn d1.2 h2y)
  | smul c y _ hy =>
    obtain ⟨d, hd, hdy⟩ := hy
    obtain ⟨a, b, hb, hc⟩ := (mem_localizationAt_iff hP).1 c.2
    refine ⟨b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
    have hb0 := coe_ne_zero_of_notMem hb
    have : ((b * d : B) : K) * (c • y) = (a : K) * ((d : K) * y) := by
      rw [Subalgebra.smul_def, smul_eq_mul, hc]; push_cast; field_simp
    rw [this]
    exact mul_mem_spanIn a.2 hdy

theorem exists_mul_mem_of_mem_localizationAt {B : Subalgebra k K} {P : Ideal B} (hP : P.IsPrime) {ι : Type*} (s : Finset ι) (h : ι → K)
    (hh : ∀ i ∈ s, h i ∈ localizationAt B P) : ∃ β : B, β ∉ P ∧ ∀ i ∈ s, (β : K) * h i ∈ B := by
  classical
  have h1 : (1 : B) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  induction s using Finset.induction_on with
  | empty => exact ⟨1, h1, by simp⟩
  | insert i s hi ih =>
    obtain ⟨β, hβ, hβs⟩ := ih (fun j hj => hh j (Finset.mem_insert_of_mem hj))
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hP).1 (hh i (Finset.mem_insert_self i s))
    refine ⟨b * β, fun h => (hP.mem_or_mem h).elim hb hβ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have hb0 := coe_ne_zero_of_notMem hb
      have : ((b * β : B) : K) * h j = (β : K) * a := by rw [hab]; push_cast; field_simp
      rw [this]
      exact B.mul_mem β.2 a.2
    · have : ((b * β : B) : K) * h j = (b : K) * ((β : K) * h j) := by push_cast; ring
      rw [this]
      exact B.mul_mem b.2 (hβs j hj)

end

theorem exists_add_mem_of_mem_span {r : ℕ} {Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') {ι : Type*}
    (s : Finset ι) (x : ι → Fin r → ℤ) (hx : ∀ i ∈ s, x i ∈ Submodule.span ℤ F') :
    ∃ w ∈ F', ∀ i ∈ s, x i + w ∈ F' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, hF.zero, by simp⟩
  | insert i s hi ih =>
    obtain ⟨w, hw, hws⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_sub_of_mem_span hF (hx i (Finset.mem_insert_self i s))
    refine ⟨w + b, hF.add_mem hw hb, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hab, show a - b + (w + b) = a + w by abel]
      exact hF.add_mem ha hw
    · rw [← add_assoc]
      exact hF.add_mem (hws j hj) hb

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace

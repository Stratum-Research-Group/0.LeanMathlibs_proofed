import Desingularization.SemistableReduction.LogChartAlgebra.FacePrimeIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExponentProjection
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mul_eq_of_isEtaleInclusion {P A : Subalgebra k K} (hPA : P ≤ A) (hEt : IsEtaleInclusion P A hPA) {p : Ideal A}
    {f g α β : K} (hf : f ∈ P) (hg : g ∈ P) (hα : α ∈ A) (hβ : β ∈ A) (hβp : (⟨β, hβ⟩ : A) ∉ p)
    (h : β * f = α * g) :
    ∃ t : P, Subalgebra.inclusion hPA t ∉ p ∧ ∃ h' ∈ P, (t : K) * f = h' * g := by
  let _ : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have _ : Algebra.Etale P A := hEt
  have _ : Module.Flat P A := inferInstance
  have hsmul : ∀ (q : P) (a : A), ((q • a : A) : K) = (q : K) * (a : K) := fun q a => rfl
  obtain ⟨fv, hfv⟩ : ∃ fv : Fin 2 → P, fv = ![⟨f, hf⟩, -⟨g, hg⟩] := ⟨_, rfl⟩
  obtain ⟨xv, hxv⟩ : ∃ xv : Fin 2 → A, xv = ![⟨β, hβ⟩, ⟨α, hα⟩] := ⟨_, rfl⟩
  have hrel : ∑ i : Fin 2, fv i • xv i = 0 := by
    rw [Fin.sum_univ_two, hfv, hxv]
    apply Subtype.ext
    rw [Subalgebra.coe_add, hsmul, hsmul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subalgebra.coe_neg, ZeroMemClass.coe_zero]
    linear_combination h
  obtain ⟨n, a, y, hx, hz⟩ := @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero P A _ _ Algebra.toModule _ (Fin 2) _ fv xv hrel
  by_contra hcon
  push Not at hcon
  have hmem : ∀ j, Subalgebra.inclusion hPA (a 0 j) ∈ p := by
    intro j
    by_contra hj
    apply hcon (a 0 j) hj (a 1 j) (a 1 j).2
    have := congrArg Subtype.val (hz j)
    rw [Fin.sum_univ_two, hfv] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_neg, ZeroMemClass.coe_zero] at this
    linear_combination this
  have hx0 := hx 0
  simp only [hxv, Matrix.cons_val_zero] at hx0
  apply hβp
  rw [hx0]
  exact Ideal.sum_mem _ fun j _ => by
    rw [Algebra.smul_def]; exact p.mul_mem_right _ (hmem j)
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
variable {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
variable (hL : LinearIndependent k (monomialFamily e Q y W))

open Classical in
noncomputable def exponentProjectionLinear (S : Set (Fin r → ℤ)) : Submodule.span k (Set.range (monomialFamily e Q y W)) →ₗ[k] K :=
  (Module.Basis.span hL).constr k fun t => if (t.1 : Fin r → ℤ) ∈ S then monomialFamily e Q y W t else 0

open Classical in
noncomputable def exponentProjection (S : Set (Fin r → ℤ)) (x : K) : K :=
  if h : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) then exponentProjectionLinear hL S ⟨x, h⟩ else 0

theorem exponentProjection_monomialFamily_of_mem (S : Set (Fin r → ℤ)) (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) (ht : (t.1 : Fin r → ℤ) ∈ S) :
    exponentProjection hL S (monomialFamily e Q y W t) = monomialFamily e Q y W t := by
  have h : monomialFamily e Q y W t ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := Submodule.subset_span ⟨t, rfl⟩
  have h2 : (⟨monomialFamily e Q y W t, h⟩ : Submodule.span k (Set.range (monomialFamily e Q y W))) = Module.Basis.span hL t := by
    ext; rw [Module.Basis.span_apply]
  rw [exponentProjection, dif_pos h, h2, exponentProjectionLinear, Module.Basis.constr_basis]
  simp [ht]

theorem exponentProjection_monomialFamily_of_not_mem (S : Set (Fin r → ℤ)) (t : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) (ht : (t.1 : Fin r → ℤ) ∉ S) :
    exponentProjection hL S (monomialFamily e Q y W t) = 0 := by
  have h : monomialFamily e Q y W t ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := Submodule.subset_span ⟨t, rfl⟩
  have h2 : (⟨monomialFamily e Q y W t, h⟩ : Submodule.span k (Set.range (monomialFamily e Q y W))) = Module.Basis.span hL t := by
    ext; rw [Module.Basis.span_apply]
  rw [exponentProjection, dif_pos h, h2, exponentProjectionLinear, Module.Basis.constr_basis]
  simp [ht]

theorem exponentProjection_add (S : Set (Fin r → ℤ)) {x z : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W)))
    (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    exponentProjection hL S (x + z) = exponentProjection hL S x + exponentProjection hL S z := by
  rw [exponentProjection, exponentProjection, exponentProjection, dif_pos hx, dif_pos hz, dif_pos (add_mem hx hz), ← map_add]; rfl

theorem exponentProjection_smul (S : Set (Fin r → ℤ)) (a : k) {x : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    exponentProjection hL S (a • x) = a • exponentProjection hL S x := by
  rw [exponentProjection, exponentProjection, dif_pos hx, dif_pos (Submodule.smul_mem _ a hx), ← map_smul]; rfl

theorem exponentProjection_zero (S : Set (Fin r → ℤ)) : exponentProjection hL S (0 : K) = 0 := by
  rw [exponentProjection, dif_pos (zero_mem _)]; convert map_zero (exponentProjectionLinear hL S)

theorem exponentProjection_eq_zero_of_forall_not_mem (S : Set (Fin r → ℤ)) (hS : ∀ t : Q × ((Fin c ⊕ Fin d) →₀ ℕ), (t.1 : Fin r → ℤ) ∉ S)
    {x : K} (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) : exponentProjection hL S x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hm => obtain ⟨t, rfl⟩ := hm; exact exponentProjection_monomialFamily_of_not_mem hL S t (hS t)
  | zero => exact exponentProjection_zero hL S
  | add x z hx hz ihx ihz => rw [exponentProjection_add hL S hx hz, ihx, ihz, add_zero]
  | smul a x hx ih => rw [exponentProjection_smul hL S a hx, ih, smul_zero]

theorem exponentProjection_eq_faceProjection (F : AddSubmonoid (Fin r → ℤ)) (x : K) :
    exponentProjection hL (F : Set (Fin r → ℤ)) x = FaceProjection.faceProjection hL F x := by
  by_cases hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W))
  · induction hx using Submodule.span_induction with
    | mem x hm =>
      obtain ⟨t, rfl⟩ := hm
      by_cases ht : (t.1 : Fin r → ℤ) ∈ F
      · rw [exponentProjection_monomialFamily_of_mem hL _ t ht, faceProjection_monomialFamily_of_mem hL F t ht]
      · rw [exponentProjection_monomialFamily_of_not_mem hL _ t ht, faceProjection_monomialFamily_of_not_mem hL F t ht]
    | zero => rw [exponentProjection_zero, faceProjection_zero]
    | add x z hx hz ihx ihz => rw [exponentProjection_add hL _ hx hz, faceProjection_add hL F hx hz, ihx, ihz]
    | smul a x hx ih => rw [exponentProjection_smul hL _ a hx, faceProjection_smul hL F a hx, ih]
  · rw [exponentProjection, FaceProjection.faceProjection, dif_neg hx, dif_neg hx]

theorem exponentProjection_mul_monomialFamily (S : Set (Fin r → ℤ)) (s : Q × ((Fin c ⊕ Fin d) →₀ ℕ)) {x : K}
    (hx : x ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    exponentProjection hL S (x * monomialFamily e Q y W s) = exponentProjection hL {b | b + (s.1 : Fin r → ℤ) ∈ S} x * monomialFamily e Q y W s := by
  have hs : monomialFamily e Q y W s ∈ Submodule.span k (Set.range (monomialFamily e Q y W)) := Submodule.subset_span ⟨s, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨t, rfl⟩ := hm
    have hc : ((t + s).1 : Fin r → ℤ) = (t.1 : Fin r → ℤ) + s.1 := by
      rw [Prod.fst_add, AddSubmonoid.coe_add]
    rw [← monomialFamily_add]
    by_cases h : (t.1 : Fin r → ℤ) + s.1 ∈ S
    · rw [exponentProjection_monomialFamily_of_mem hL S _ (by rw [hc]; exact h), exponentProjection_monomialFamily_of_mem hL _ t h, monomialFamily_add]
    · rw [exponentProjection_monomialFamily_of_not_mem hL S _ (by rw [hc]; exact h), exponentProjection_monomialFamily_of_not_mem hL _ t h, zero_mul]
  | zero => rw [zero_mul, exponentProjection_zero, exponentProjection_zero, zero_mul]
  | add x z hx hz ihx ihz =>
    rw [add_mul, exponentProjection_add hL S (mul_mem_span_monomialFamily k e Q y W hx hs) (mul_mem_span_monomialFamily k e Q y W hz hs), ihx, ihz,
      exponentProjection_add hL _ hx hz, add_mul]
  | smul a x hx ih =>
    rw [smul_mul_assoc, exponentProjection_smul hL S a (mul_mem_span_monomialFamily k e Q y W hx hs), ih, exponentProjection_smul hL _ a hx,
      smul_mul_assoc]

theorem exists_mem_face_add_sub_mem_of_mul_laurentMonomial_eq (F : AddSubmonoid (Fin r → ℤ)) {a1 a2 : Fin r → ℤ} (ha1 : a1 ∈ Q) (ha2 : a2 ∈ Q)
    {t h : K} (ht : t ∈ monomialSubalgebra (k := k) e Q y W) (hh : h ∈ monomialSubalgebra (k := k) e Q y W)
    (hF : FaceProjection.faceProjection hL F t ≠ 0) (heq : t * laurentMonomial e a1 = h * laurentMonomial e a2) :
    ∃ b ∈ F, b + a1 - a2 ∈ Q := by
  by_contra hcon
  push Not at hcon
  have hm1 : laurentMonomial e a1 = monomialFamily e Q y W (⟨a1, ha1⟩, 0) := by simp [monomialFamily]
  have hm2 : laurentMonomial e a2 = monomialFamily e Q y W (⟨a2, ha2⟩, 0) := by simp [monomialFamily]
  have key : exponentProjection hL {x | x - a1 ∈ F ∧ x - a2 ∉ Q} (t * laurentMonomial e a1) =
      exponentProjection hL {x | x - a1 ∈ F ∧ x - a2 ∉ Q} (h * laurentMonomial e a2) := by rw [heq]
  rw [hm1, hm2, exponentProjection_mul_monomialFamily hL _ _ (mem_span_monomialFamily_of_mem k e Q y W ht),
    exponentProjection_mul_monomialFamily hL _ _ (mem_span_monomialFamily_of_mem k e Q y W hh),
    exponentProjection_eq_zero_of_forall_not_mem hL _ ?_ (mem_span_monomialFamily_of_mem k e Q y W hh), zero_mul] at key
  · have hset : {b : Fin r → ℤ | b + ((⟨a1, ha1⟩, (0 : (Fin c ⊕ Fin d) →₀ ℕ)) : Q × _).1.1 ∈
        {x | x - a1 ∈ F ∧ x - a2 ∉ Q}} = (F : Set (Fin r → ℤ)) := by
      ext b
      simp only [Set.mem_setOf_eq, add_sub_cancel_right, SetLike.mem_coe]
      exact ⟨fun h => h.1, fun hb => ⟨hb, hcon b hb⟩⟩
    rw [hset, exponentProjection_eq_faceProjection] at key
    exact hF ((mul_eq_zero.1 key).resolve_right (by rw [← hm1]; exact laurentMonomial_ne_zero e a1))
  · rintro s ⟨-, hs⟩
    apply hs
    simp only [add_sub_cancel_right]
    exact s.1.2
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExponentProjection

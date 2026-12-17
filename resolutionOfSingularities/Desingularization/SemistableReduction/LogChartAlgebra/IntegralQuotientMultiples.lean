import Desingularization.SemistableReduction.LogChartAlgebra.FaceProjection
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes

section
variable {P A R' K : Type*} [CommRing P] [CommRing A] [Algebra P A] [Module.Flat P A] [CommRing R'] [Field K]

theorem exists_mul_eq_of_isIntegral_quotient (ι : A →+* K) (ιR : R' →+* K) (q₀ : Ideal A) [q₀.IsPrime] (pF : Ideal P) [pF.IsPrime]
    (jR : P ⧸ pF →+* R') (hj : Function.Injective (ιR.comp jR))
    (hsec : ∀ p : P, ∃ p' : P, Ideal.Quotient.mk pF p' = Ideal.Quotient.mk pF p ∧
      ιR (jR (Ideal.Quotient.mk pF p)) = ι (algebraMap P A p'))
    (hRnorm : ∀ z : K, ιR.IsIntegralElem z → ∃ r : R', ιR r = z)
    (hRloc : ∀ r : R', ∃ u t : A, t ∉ q₀ ∧ ιR r * ι t = ι u) (hι : Function.Injective ι) :
    ∀ x : FractionRing (P ⧸ pF), IsIntegral (P ⧸ pF) x → ∃ s : P, algebraMap P A s ∉ q₀ ∧ ∃ d : P,
      algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) (Ideal.Quotient.mk pF s) * x =
        algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) (Ideal.Quotient.mk pF d) := by
  classical
  intro x hx
  obtain ⟨α, β, hβ, hxab⟩ := IsFractionRing.div_surjective (A := P ⧸ pF) x
  have hβL : algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) β ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hβ
  have hxm : x * algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) β =
      algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) α := by
    rw [← hxab, div_mul_cancel₀ _ hβL]
  have hcancel : ∀ a b : FractionRing (P ⧸ pF), a * algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) β =
      b * algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) β → a = b := fun a b h => mul_right_cancel₀ hβL h
  clear hxab
  let j : P ⧸ pF →+* K := ιR.comp jR
  let lf : FractionRing (P ⧸ pF) →+* K := IsFractionRing.lift hj
  have hlfa : ∀ z, lf (algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF)) z) = j z := fun z =>
    IsFractionRing.lift_algebraMap hj z
  have hX : ∃ r : R', ιR r = lf x := by
    apply hRnorm
    obtain ⟨p, hpm, hp⟩ := hx
    refine ⟨p.map jR, hpm.map jR, ?_⟩
    rw [Polynomial.eval₂_map]
    have h := congrArg lf hp
    rw [Polynomial.hom_eval₂, map_zero] at h
    have hcomp : lf.comp (algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF))) = ιR.comp jR := RingHom.ext hlfa
    rw [hcomp] at h; exact h
  obtain ⟨r0, hr0⟩ := hX
  obtain ⟨u, t, ht, hut⟩ := hRloc r0
  rw [hr0] at hut
  obtain ⟨pa₀, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨pb₀, rfl⟩ := Ideal.Quotient.mk_surjective β
  obtain ⟨pa, hpa, hja⟩ := hsec pa₀
  obtain ⟨pb, hpb, hjb⟩ := hsec pb₀
  rw [← hpa] at hja hxm
  rw [← hpb] at hjb hxm hcancel
  have hlf : lf x * ι (algebraMap P A pb) = ι (algebraMap P A pa) := by
    have h := congrArg lf hxm
    rw [map_mul, hlfa, hlfa] at h
    rw [← hja, ← hjb]; exact h
  have hcross : algebraMap P A pa * t = u * algebraMap P A pb := by
    apply hι
    rw [map_mul, map_mul, ← hlf, ← hut]; ring
  have hrel0 : ∑ i, ![pa, -pb] i • ![t, u] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, map_neg]
    rw [hcross]; ring
  obtain ⟨n, aa, yy, hxy, hrel⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := P) (M := A)
    (f := ![pa, -pb]) (x := ![t, u]) hrel0
  have hex : ∃ i, algebraMap P A (aa 0 i) ∉ q₀ := by
    by_contra hcon
    push_neg at hcon
    apply ht
    have h0 := hxy 0
    simp only [Matrix.cons_val_zero] at h0
    rw [h0]
    exact Ideal.sum_mem _ (fun i _ => by rw [Algebra.smul_def]; exact q₀.mul_mem_right _ (hcon i))
  obtain ⟨i, hi⟩ := hex
  have hr := hrel i
  rw [Fin.sum_univ_two] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
  refine ⟨aa 0 i, hi, aa 1 i, hcancel _ _ ?_⟩
  have hD : Ideal.Quotient.mk pF (aa 0 i) * Ideal.Quotient.mk pF pa =
      Ideal.Quotient.mk pF (aa 1 i) * Ideal.Quotient.mk pF pb := by
    rw [← map_mul, ← map_mul]; congr 1; linear_combination hr
  rw [mul_assoc, hxm, ← map_mul (algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF))),
    ← map_mul (algebraMap (P ⧸ pF) (FractionRing (P ⧸ pF))), hD]

end

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes

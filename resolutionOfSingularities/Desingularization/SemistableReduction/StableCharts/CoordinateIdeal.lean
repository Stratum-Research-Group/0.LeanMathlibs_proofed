import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesNearness
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

noncomputable def coordsUpdateZero (C : MonomialChart w K) (i : Fin C.r) : C.CoordinateIndex → C.R := fun j =>
  if j = Sum.inl i then 0 else coordsInChart C j

def coordIdeal (C : MonomialChart w K) (i : Fin C.r) : Ideal C.R := Ideal.span {coordsInChart C (Sum.inl i)}

theorem coordsInChart_inl (C : MonomialChart w K) (i : Fin C.r) : ((coordsInChart C (Sum.inl i) : C.R) : Ω) = C.x i := rfl

theorem aeval_sub_aeval_coordsUpdateZero_mem_coordIdeal (C : MonomialChart w K) (i : Fin C.r) (q : MvPolynomial C.CoordinateIndex k) :
    MvPolynomial.aeval (coordsInChart C) q - MvPolynomial.aeval (coordsUpdateZero C i) q ∈ coordIdeal C i := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
  | mul_X p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have e : MvPolynomial.aeval (coordsInChart C) p * coordsInChart C n - MvPolynomial.aeval (coordsUpdateZero C i) p * coordsUpdateZero C i n =
        (MvPolynomial.aeval (coordsInChart C) p - MvPolynomial.aeval (coordsUpdateZero C i) p) * coordsInChart C n +
          MvPolynomial.aeval (coordsUpdateZero C i) p * (coordsInChart C n - coordsUpdateZero C i n) := by ring
    rw [e]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    unfold coordsUpdateZero
    split_ifs with h
    · subst h; rw [sub_zero]; exact Ideal.subset_span rfl
    · rw [sub_self]; exact zero_mem _

theorem mem_coordIdeal_iff {C : MonomialChart w K} {i : Fin C.r} {f : C.R} : f ∈ coordIdeal C i ↔ ∃ c : C.R, f = c * coordsInChart C (Sum.inl i) := by
  rw [coordIdeal, Ideal.mem_span_singleton']
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

theorem memIdealSpan_iff_mem_coordIdeal (C : MonomialChart w K) (i : Fin C.r) (f : C.R) :
    MemIdealSpan C.R (fun j : ({Sum.inl i} : Finset (Fin C.r ⊕ Fin C.c)) => C.params j) f ↔ f ∈ coordIdeal C i := by
  classical
  let j0 : ({Sum.inl i} : Finset (Fin C.r ⊕ Fin C.c)) := ⟨Sum.inl i, Finset.mem_singleton_self _⟩
  have hall : ∀ j : ({Sum.inl i} : Finset (Fin C.r ⊕ Fin C.c)), j = j0 := fun j =>
    Subtype.ext (Finset.mem_singleton.1 j.2)
  constructor
  · rintro ⟨a, ha, e⟩
    rw [Fintype.sum_eq_single j0 (fun j hj => absurd (hall j) hj)] at e
    exact mem_coordIdeal_iff.2 ⟨⟨a j0, ha j0⟩, Subtype.ext e⟩
  · intro hf
    obtain ⟨c, hc⟩ := mem_coordIdeal_iff.1 hf
    refine ⟨fun _ => (c : Ω), fun _ => c.2, ?_⟩
    rw [Fintype.sum_eq_single j0 (fun j hj => absurd (hall j) hj), hc]
    rfl

theorem coordIdeal_isPrime (hCP : CoordinateIdealsPrime k Ω w) (C : MonomialChart w K) (i : Fin C.r) : (coordIdeal C i).IsPrime := by
  refine ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
  · have h1 : (1 : C.R) ∈ coordIdeal C i := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := mem_coordIdeal_iff.1 h1
    have e := congrArg (fun z : C.R => w (z : Ω)) hc
    simp only [OneMemClass.coe_one, map_one, MulMemClass.coe_mul, map_mul, coordsInChart_inl] at e
    have h2 : w (c : Ω) * w (C.x i) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' (C.valuation_le_one c.2)) (C.x_mem i).2
    rw [← e] at h2; exact lt_irrefl _ h2
  · have H := (hCP K C {Sum.inl i}).1 f f.2 g g.2 ((memIdealSpan_iff_mem_coordIdeal C i (f * g)).2 hfg)
    rcases H with H | H
    · exact Or.inl ((memIdealSpan_iff_mem_coordIdeal C i f).1 H)
    · exact Or.inr ((memIdealSpan_iff_mem_coordIdeal C i g).1 H)

theorem apply_eq_zero_of_mem_coordIdeal {C : MonomialChart w K} {i : Fin C.r} (Q : C.R →ₐ[k] Ω) (hQ : Q (coordsInChart C (Sum.inl i)) = 0)
    {f : C.R} (hf : f ∈ coordIdeal C i) : Q f = 0 := by
  obtain ⟨c, rfl⟩ := mem_coordIdeal_iff.1 hf
  rw [map_mul, hQ, mul_zero]

theorem isIntegral_of_mem_adjoin_thetaInChart {C : MonomialChart w K} {θ : Ω} {G : (MvPolynomial C.CoordinateIndex k)[X]} (hstd : C.IsStandardEtale θ G) {g : C.R}
    (hg : g ∈ Algebra.adjoin k (insert (thetaInChart hstd) (Set.range (coordsInChart C)))) :
    letI : Algebra (MvPolynomial C.CoordinateIndex k) C.R := (MvPolynomial.aeval (coordsInChart C)).toRingHom.toAlgebra
    IsIntegral (MvPolynomial C.CoordinateIndex k) g := by
  letI : Algebra (MvPolynomial C.CoordinateIndex k) C.R := (MvPolynomial.aeval (coordsInChart C)).toRingHom.toAlgebra
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · refine ⟨G, hstd.1, ?_⟩
      rw [← Polynomial.eval_map]
      exact polynomialInChart_eval_thetaInChart hstd
    · have : algebraMap (MvPolynomial C.CoordinateIndex k) C.R (MvPolynomial.X j) = coordsInChart C j := by
        show MvPolynomial.aeval (coordsInChart C) (MvPolynomial.X j) = _
        rw [MvPolynomial.aeval_X]
      rw [← this]; exact isIntegral_algebraMap
  | algebraMap c =>
    have : algebraMap (MvPolynomial C.CoordinateIndex k) C.R (MvPolynomial.C c) = algebraMap k C.R c := by
      show MvPolynomial.aeval (coordsInChart C) (MvPolynomial.C c) = _
      rw [MvPolynomial.aeval_C]
    rw [← this]; exact isIntegral_algebraMap
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem mem_coordIdeal_of_map_coordsUpdateZero_eq_zero (hS : ChartHasMonicStandardPresentation k Ω w) (hCP : CoordinateIdealsPrime k Ω w) (C : MonomialChart w K) (i : Fin C.r) (Q : C.R →ₐ[k] Ω)
    (hQ : ∀ j, Q (coordsInChart C j) = ((coordsUpdateZero C i j : C.R) : Ω)) (h : C.R) (hh : Q h = 0) : h ∈ coordIdeal C i := by
  classical
  obtain ⟨-, θ, G, hstd⟩ := hS K C
  obtain ⟨g, h', hg, -, h1, e⟩ := exists_mul_eq_mem_adjoin_thetaInChart hstd h
  haveI hI : (coordIdeal C i).IsPrime := coordIdeal_isPrime hCP C i
  have hQx : Q (coordsInChart C (Sum.inl i)) = 0 := by rw [hQ]; simp [coordsUpdateZero]
  have hQg : Q g = 0 := by rw [← e, map_mul, hh, zero_mul]
  have hh' : h' ∉ coordIdeal C i := by
    intro hm
    obtain ⟨c, hc⟩ := mem_coordIdeal_iff.1 hm
    have e2 := congrArg (fun z : C.R => w (z : Ω)) hc
    simp only [MulMemClass.coe_mul, map_mul, coordsInChart_inl] at e2
    have h2 : w (c : Ω) * w (C.x i) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' (C.valuation_le_one c.2)) (C.x_mem i).2
    rw [← e2, h1] at h2; exact lt_irrefl _ h2
  suffices hgI : g ∈ coordIdeal C i by
    rw [← e] at hgI
    rcases hI.mem_or_mem hgI with H | H
    · exact H
    · exact absurd H hh'
  by_contra hgI
  letI : Algebra (MvPolynomial C.CoordinateIndex k) C.R := (MvPolynomial.aeval (coordsInChart C)).toRingHom.toAlgebra
  obtain ⟨P, hPm, hP⟩ := isIntegral_of_mem_adjoin_thetaInChart hstd hg
  haveI : IsDomain (C.R ⧸ coordIdeal C i) := (Ideal.Quotient.isDomain_iff_prime _).2 hI
  set mk := Ideal.Quotient.mk (coordIdeal C i)
  set p : (C.R ⧸ coordIdeal C i)[X] := P.map (mk.comp (algebraMap (MvPolynomial C.CoordinateIndex k) C.R)) with hpdef
  haveI : Nontrivial (C.R ⧸ coordIdeal C i) := Ideal.Quotient.nontrivial_iff.2 hI.ne_top
  have hp0 : p ≠ 0 := (hPm.map _).ne_zero
  have hpg : p.eval (mk g) = 0 := by
    rw [hpdef, Polynomial.eval_map, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨q, hpq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero] at hpq hnd
  have hq0 : q.coeff 0 ≠ 0 := fun h0 => hnd (Polynomial.X_dvd_iff.2 h0)
  have hgD : mk g ≠ 0 := fun h0 => hgI (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hqg : q.eval (mk g) = 0 := by
    have := hpg
    rw [hpq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hgD)
  set m := Polynomial.rootMultiplicity 0 p
  have hcm : p.coeff m = q.coeff 0 := by
    have := Polynomial.coeff_X_pow_mul q m 0
    rw [zero_add] at this
    rw [hpq]; exact this
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := q)
  have hr2 := congrArg (Polynomial.eval (mk g)) hr
  rw [Polynomial.eval_sub, Polynomial.eval_C, hqg, Polynomial.eval_mul, Polynomial.eval_X] at hr2
  obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (-(r.eval (mk g)))
  set c : C.R := algebraMap (MvPolynomial C.CoordinateIndex k) C.R (P.coeff m) with hcdef
  have hpc : p.coeff m = mk c := by rw [hpdef, Polynomial.coeff_map]; rfl
  have hcI : c - g * y' ∈ coordIdeal C i := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy', ← hpc, hcm]
    linear_combination -hr2
  have hQc : Q c = 0 := by
    have := apply_eq_zero_of_mem_coordIdeal Q hQx hcI
    rw [map_sub, map_mul, hQg, zero_mul, sub_zero] at this
    exact this
  have hc1 : Q c = ((MvPolynomial.aeval (coordsUpdateZero C i) (P.coeff m) : C.R) : Ω) := by
    rw [hcdef]
    show Q (MvPolynomial.aeval (coordsInChart C) (P.coeff m)) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    show _ = C.R.val (MvPolynomial.aeval (coordsUpdateZero C i) (P.coeff m))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hf : (fun j => Q (coordsInChart C j)) = fun j => C.R.val (coordsUpdateZero C i j) := funext hQ
    rw [hf]
  have hz : MvPolynomial.aeval (coordsUpdateZero C i) (P.coeff m) = 0 := by
    apply Subtype.ext; rw [← hc1, hQc]; rfl
  have hcI2 : c ∈ coordIdeal C i := by
    have := aeval_sub_aeval_coordsUpdateZero_mem_coordIdeal C i (P.coeff m)
    rw [hz, sub_zero] at this
    exact this
  apply hq0
  rw [← hcm, hpc]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hcI2

end Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension

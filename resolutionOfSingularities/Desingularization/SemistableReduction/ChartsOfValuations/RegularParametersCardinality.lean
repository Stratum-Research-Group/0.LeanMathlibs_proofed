import Desingularization.SemistableReduction.ChartsOfValuations.RegularParametersIntegralExtension

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.Charts.RegularChartDimension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem sub_rename_aeval_mem_span_X_inl {ι : Type} {s : ℕ} (F : MvPolynomial (ι ⊕ Fin s) k) :
    F - MvPolynomial.rename Sum.inr
        (MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial (Fin s) k)) MvPolynomial.X) F) ∈
      Ideal.span (Set.range fun i : ι => (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ Fin s) k)) := by
  set Jd := Ideal.span (Set.range fun i : ι => (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ Fin s) k))
  rw [← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ k Jd) = (Ideal.Quotient.mkₐ k Jd).comp ((MvPolynomial.rename Sum.inr).comp
      (MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial (Fin s) k)) MvPolynomial.X))) := by
    apply MvPolynomial.algHom_ext
    rintro (i | l)
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, map_zero]
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, rfl⟩
    · simp
  have h := congrArg (fun φ : MvPolynomial (ι ⊕ Fin s) k →ₐ[k] _ => φ F) this
  simpa [Ideal.Quotient.mkₐ_eq_mk] using h

theorem isIntegral_adjoin_range_of_mem_adjoin {κ : Type} (zw : κ → Ω) (θ : Ω) (G : (MvPolynomial κ k)[X]) (hG : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval zw).toRingHom).eval θ = 0) :
    ∀ x ∈ Algebra.adjoin k (insert θ (Set.range zw)),
      IsIntegral (IntermediateField.adjoin k (Set.range zw)) x := by
  set l := IntermediateField.adjoin k (Set.range zw)
  let xl : κ → l := fun i => ⟨zw i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hcomp : (algebraMap l Ω).comp (MvPolynomial.aeval (R := k) xl).toRingHom =
      (MvPolynomial.aeval (R := k) zw).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [xl]
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨G.map (MvPolynomial.aeval (R := k) xl).toRingHom, hG.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hroot
    · show IsIntegral l (algebraMap l Ω (xl i))
      exact isIntegral_algebraMap
  | algebraMap r => exact (isIntegral_algebraMap (R := k) (A := Ω)).tower_top
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem card_eq_trdeg_of_isIntegral {κ : Type} [Fintype κ] (K : IntermediateField k Ω) (zw : κ → Ω) (hzwK : ∀ i, zw i ∈ K)
    (hind : AlgebraicIndependent k zw)
    (halg : ∀ a ∈ K, IsIntegral (IntermediateField.adjoin k (Set.range zw)) a) :
    ((Fintype.card κ : ℕ) : Cardinal.{u}) = Algebra.trdeg k K := by
  set l := IntermediateField.adjoin k (Set.range zw)
  have hle : l ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hzwK)
  rw [← trdeg_eq_of_isIntegral hle halg]
  let x : κ → l := fun i => ⟨zw i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := AlgebraicIndependent.of_comp l.val hind
  have hmap : (Algebra.adjoin k (Set.range x)).map l.val = Algebra.adjoin k (Set.range zw) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hbasis : IsTranscendenceBasis k x := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hx, ⟨fun e => ?_⟩⟩
    obtain ⟨r, hr, s', hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 e.2
    rw [← hmap] at hr hs
    obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨s'', hs'', rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases hs0 : s'' = 0
    · have : e = 0 := Subtype.ext (by rw [hrs, hs0]; simp)
      rw [this]; exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s'', hs''⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, fun hp => hs0 ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) hp
      have h1 := (by simpa [Polynomial.coeff_C] using this :
        (⟨s'', hs''⟩ : Algebra.adjoin k (Set.range x)) = 0)
      exact congrArg Subtype.val h1
    · have hs0' : ((s'' : l) : Ω) ≠ 0 := fun h0 => hs0 (Subtype.ext h0)
      apply Subtype.val_injective
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      change ((s'' : l) : Ω) * (e : Ω) - ((r' : l) : Ω) = 0
      have he : (e : Ω) = ((r' : l) : Ω) / ((s'' : l) : Ω) := hrs
      rw [he, mul_div_cancel₀ _ hs0', sub_self]
  have := hbasis.lift_cardinalMk_eq_trdeg
  simpa using this

end Desingularization.SemistableReduction.Charts.RegularChartDimension

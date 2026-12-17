import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.DvdIn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductDoubleChartData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

section
variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]
variable (ι : KV →ₐ[Λ] Kh) {A : Subalgebra Λ KV} {σ : Type*} (y : σ → Kh)

noncomputable def evalRingHom : MvPolynomial σ A →+* Kh :=
  MvPolynomial.eval₂Hom ((ι : KV →+* Kh).comp A.val.toRingHom) y

theorem evalRingHom_C (a : A) : evalRingHom (A := A) ι y (MvPolynomial.C a) = ι (a : KV) := by
  simp [evalRingHom]

theorem evalRingHom_X (i : σ) : evalRingHom (A := A) ι y (MvPolynomial.X i) = y i := by
  simp [evalRingHom]

theorem evalRingHom_injective (hind : ∀ P : MvPolynomial σ KV, MvPolynomial.eval₂ (ι : KV →+* Kh) y P = 0 → P = 0) :
    Function.Injective (evalRingHom (A := A) ι y) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : evalRingHom ι y P = MvPolynomial.eval₂ (ι : KV →+* Kh) y (MvPolynomial.map A.val.toRingHom P) := by
    simp only [evalRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
  rw [h1] at hP
  have h2 := hind _ hP
  exact MvPolynomial.map_injective _ Subtype.val_injective (by rw [h2, map_zero])

theorem mem_span_singleton_of_embedding_eq_mul (hind : ∀ P : MvPolynomial σ KV, MvPolynomial.eval₂ (ι : KV →+* Kh) y P = 0 → P = 0)
    (DR : Subalgebra Λ Kh) (S0 : MvPolynomial σ A)
    (hgen : ∀ b ∈ DR, ∃ (q : MvPolynomial σ A) (n : ℕ), b * evalRingHom ι y S0 ^ n = evalRingHom ι y q)
    (hs : IsUnitIn DR (evalRingHom ι y S0)) (hev : ∀ q : MvPolynomial σ A, evalRingHom ι y q ∈ DR) (x : A) (hx : (Ideal.span {x}).IsPrime)
    (hxn : ¬ IsUnitIn DR (ι (x : KV))) (a : A) (b : Kh) (hb : b ∈ DR) (e : ι (a : KV) = ι (x : KV) * b) :
    a ∈ Ideal.span {x} := by
  obtain ⟨q, n, hq⟩ := hgen b hb
  have h1 : MvPolynomial.C a * S0 ^ n = MvPolynomial.C x * q := by
    apply evalRingHom_injective ι y hind
    rw [map_mul, map_mul, map_pow, evalRingHom_C, evalRingHom_C, e, mul_assoc, hq]
  have := hx
  have h2 := congrArg (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {x}))) h1
  rw [map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x), map_zero, zero_mul, map_pow] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · rw [MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at h
    exact h
  · exfalso
    have h3 : S0 ∈ RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
      RingHom.mem_ker.2 (pow_eq_zero_iff'.1 h).1
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton] at h3
    obtain ⟨S1, hS1⟩ := Ideal.mem_span_singleton'.1 h3
    have h4 : evalRingHom ι y S0 = ι (x : KV) * evalRingHom ι y S1 := by
      rw [← hS1, map_mul, evalRingHom_C, mul_comm]
    rw [h4] at hs
    exact hxn ((isUnitIn_mul_iff (evalRingHom_C ι y x ▸ hev _) (hev S1)).1 hs).1

theorem exists_mul_evalRingHom_pow_eq_of_mem_adjoin (S0 : MvPolynomial σ A) (T : Set Kh)
    (hT : ∀ t ∈ T, ∃ (q : MvPolynomial σ A) (n : ℕ), t * evalRingHom ι y S0 ^ n = evalRingHom ι y q) :
    ∀ b ∈ Algebra.adjoin Λ T, ∃ (q : MvPolynomial σ A) (n : ℕ), b * evalRingHom ι y S0 ^ n = evalRingHom ι y q := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap Λ A c), 0, ?_⟩
    rw [pow_zero, mul_one, evalRingHom_C]
    simp
  | add b₁ b₂ _ _ h₁ h₂ =>
    obtain ⟨q₁, n₁, e₁⟩ := h₁; obtain ⟨q₂, n₂, e₂⟩ := h₂
    refine ⟨q₁ * S0 ^ n₂ + q₂ * S0 ^ n₁, n₁ + n₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e₁, ← e₂]; ring
  | mul b₁ b₂ _ _ h₁ h₂ =>
    obtain ⟨q₁, n₁, e₁⟩ := h₁; obtain ⟨q₂, n₂, e₂⟩ := h₂
    refine ⟨q₁ * q₂, n₁ + n₂, ?_⟩
    rw [map_mul, ← e₁, ← e₂]; ring

end

section
variable {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh]

theorem isUnitIn_of_isUnit {R : Subalgebra Λ Kh} {u : R} (hu : IsUnit u) : IsUnitIn R (u : Kh) := by
  have h1 : ((hu.unit⁻¹ : Rˣ) : R) * u = 1 := hu.val_inv_mul
  have h2 : (((hu.unit⁻¹ : Rˣ) : R) : Kh) * (u : Kh) = 1 := by
    exact congrArg Subtype.val h1
  have hne : (u : Kh) ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact zero_ne_one h2
  exact ⟨u.2, hne, by rw [← eq_inv_of_mul_eq_one_left h2]; exact ((hu.unit⁻¹ : Rˣ) : R).2⟩

theorem isUnitIn_one (R : Subalgebra Λ Kh) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_prod {R : Subalgebra Λ Kh} {α : Type*} (s : Finset α) (f : α → Kh) (h : ∀ a ∈ s, IsUnitIn R (f a)) :
    IsUnitIn R (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (isUnitIn_mul_iff (h a (Finset.mem_insert_self a s)).1 (ih fun b hb => h b (Finset.mem_insert_of_mem hb)).1).2
      ⟨h a (Finset.mem_insert_self a s), ih fun b hb => h b (Finset.mem_insert_of_mem hb)⟩

theorem isUnitIn_pow {R : Subalgebra Λ Kh} {x : Kh} (hx : IsUnitIn R x) : ∀ n : ℕ, IsUnitIn R (x ^ n)
  | 0 => by rw [pow_zero]; exact isUnitIn_one R
  | n + 1 => by rw [pow_succ]; exact (isUnitIn_mul_iff (isUnitIn_pow hx n).1 hx.1).2 ⟨isUnitIn_pow hx n, hx⟩

end

section
variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]
  (ι : KV →ₐ[Λ] Kh) (A : Subalgebra Λ KV) (R : Subalgebra Λ Kh) {r e : ℕ} (X : Fin r → Kh) (I : Finset (Fin r))
  (lam : Fin r → R) (phi : Fin e → R)

noncomputable def productVariablesOfData : ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) → Kh :=
  Sum.elim (fun i => ((lam i.1 : R) : Kh)) (Sum.elim (fun i => X i.1) (fun k => ((phi k : R) : Kh)))

theorem exists_evalRingHom_denominator_of_eq_adjoin (h₀ : Kh) (B₀ : Subalgebra Λ Kh) (hlamU : ∀ i ∈ I, IsUnit (lam i))
    (unitX : ∀ i ∉ I, ∃ x : R, (x : Kh) = X i ∧ IsUnit x)
    (hB₀ : B₀ = Algebra.adjoin Λ ((fun a : A => ι (a : KV)) '' Set.univ ∪
        {x | ∃ i ∈ I, x = (lam i : Kh) ∨ x = (lam i : Kh)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹} ∪
        Set.range (fun k => ((phi k : R) : Kh))))
    (h₀B : h₀ ∈ B₀) (h₀ne : h₀ ≠ 0) (hR : R = Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹})) :
    ∃ S0 : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) A,
    (∀ b ∈ R, ∃ (q : MvPolynomial _ A) (n : ℕ), b * evalRingHom ι (productVariablesOfData R X I lam phi) S0 ^ n = evalRingHom ι (productVariablesOfData R X I lam phi) q) ∧
    IsUnitIn R (evalRingHom ι (productVariablesOfData R X I lam phi) S0) ∧ ∀ q : MvPolynomial _ A, evalRingHom ι (productVariablesOfData R X I lam phi) q ∈ R := by
  classical
  set y := productVariablesOfData R X I lam phi with hy
  have hB0R : B₀ ≤ R := by
    rw [hR]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hιA : ∀ a : A, ι (a : KV) ∈ B₀ := fun a => by
    rw [hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
  have hlam0 : ∀ i (hi : i ∈ I), ((lam i : R) : Kh) ≠ 0 := fun i hi => (isUnitIn_of_isUnit (hlamU i hi)).2.1
  have hX : ∀ i, i ∉ I → IsUnitIn R (X i) := fun i hi => by
    obtain ⟨x, hx, hu⟩ := unitX i hi; exact hx ▸ isUnitIn_of_isUnit hu
  obtain ⟨dpoly, hdp⟩ : ∃ d : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) A,
      d = (∏ i : {i // i ∈ I}, MvPolynomial.X (Sum.inl i)) *
        ∏ i : {i // i ∉ I}, MvPolynomial.X (Sum.inr (Sum.inl i)) := ⟨_, rfl⟩
  have hd : evalRingHom ι y dpoly = (∏ i : {i // i ∈ I}, ((lam i.1 : R) : Kh)) * ∏ i : {i // i ∉ I}, X i.1 := by
    rw [hdp]; simp [map_prod, evalRingHom_X, hy, productVariablesOfData]
  have hev : ∀ q : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) A, evalRingHom ι y q ∈ R := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [evalRingHom_C]; exact hB0R (hιA a)
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul, evalRingHom_X]; refine mul_mem hf ?_
      rcases j with i | i | k
      · exact (lam i.1).2
      · exact (hX i.1 i.2).1
      · exact (phi k).2
  have hdU : IsUnitIn R (evalRingHom ι y dpoly) := by
    rw [hd]
    exact (isUnitIn_mul_iff (isUnitIn_prod _ _ fun i _ => isUnitIn_of_isUnit (hlamU i.1 i.2)).1
      (isUnitIn_prod _ _ fun i _ => hX i.1 i.2).1).2
      ⟨isUnitIn_prod _ _ fun i _ => isUnitIn_of_isUnit (hlamU i.1 i.2), isUnitIn_prod _ _ fun i _ => hX i.1 i.2⟩
  have hB : ∀ b ∈ B₀, ∃ (q : MvPolynomial _ A) (n : ℕ), b * evalRingHom ι y dpoly ^ n = evalRingHom ι y q := by
    rw [hB₀]
    apply exists_mul_evalRingHom_pow_eq_of_mem_adjoin
    rintro t (((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩)
    · exact ⟨MvPolynomial.C a, 0, by rw [pow_zero, mul_one, evalRingHom_C]⟩
    · exact ⟨MvPolynomial.X (Sum.inl ⟨i, hi⟩), 0, by rw [pow_zero, mul_one, evalRingHom_X]; rfl⟩
    · refine ⟨(∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : {i // i ∈ I}), MvPolynomial.X (Sum.inl j)) *
        ∏ j : {i // i ∉ I}, MvPolynomial.X (Sum.inr (Sum.inl j)), 1, ?_⟩
      rw [pow_one, hd, ← Finset.mul_prod_erase Finset.univ (fun j : {i // i ∈ I} => ((lam j.1 : R) : Kh))
        (Finset.mem_univ ⟨i, hi⟩)]
      simp only [map_mul, map_prod, evalRingHom_X, hy, productVariablesOfData, Sum.elim_inl, Sum.elim_inr]
      field_simp [hlam0 i hi]
    · exact ⟨MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩)), 0, by rw [pow_zero, mul_one, evalRingHom_X]; rfl⟩
    · refine ⟨(∏ j : {i // i ∈ I}, MvPolynomial.X (Sum.inl j)) *
        ∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : {i // i ∉ I}), MvPolynomial.X (Sum.inr (Sum.inl j)), 1, ?_⟩
      rw [pow_one, hd, ← Finset.mul_prod_erase Finset.univ (fun j : {i // i ∉ I} => X j.1)
        (Finset.mem_univ ⟨i, hi⟩)]
      simp only [map_mul, map_prod, evalRingHom_X, hy, productVariablesOfData, Sum.elim_inl, Sum.elim_inr]
      field_simp [(hX i hi).2.1]
    · exact ⟨MvPolynomial.X (Sum.inr (Sum.inr k)), 0, by rw [pow_zero, mul_one, evalRingHom_X]; rfl⟩
  obtain ⟨Fp, Nn, hF⟩ := hB h₀ h₀B
  have hh0 : IsUnitIn R h₀ := by
    refine ⟨hB0R h₀B, h₀ne, ?_⟩
    rw [hR]; exact Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨dpoly * Fp, ?_, ?_, hev⟩
  · rw [hR]
    apply exists_mul_evalRingHom_pow_eq_of_mem_adjoin
    rintro t (ht | rfl)
    · obtain ⟨q, n, hq⟩ := hB t ht
      refine ⟨q * Fp ^ n, n, ?_⟩
      rw [map_mul, map_mul, map_pow, mul_pow, ← mul_assoc, hq]
    · refine ⟨dpoly ^ (Nn + 1), 1, ?_⟩
      rw [map_mul, map_pow, pow_one, ← hF]
      field_simp [h₀ne]; ring
  · rw [map_mul, ← hF]
    exact (isUnitIn_mul_iff hdU.1 (mul_mem hh0.1 (pow_mem hdU.1 _))).2
      ⟨hdU, (isUnitIn_mul_iff hh0.1 (pow_mem hdU.1 _)).2 ⟨hh0, isUnitIn_pow hdU Nn⟩⟩

end

section
variable {p : ℕ} [Fact p.Prime]
variable {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field kb]
  [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
  {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ Kh kb Kb}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}

noncomputable def productVariables (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductDoubleChartOverData F FGh ι X D zc) : ({i // i ∈ P.I} ⊕ {i // i ∉ P.I} ⊕ Fin P.e) → Kh :=
  productVariablesOfData D.R X P.I P.lam P.phi

theorem exists_evalRingHom_denominator_productVariables (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductDoubleChartOverData F FGh ι X D zc) : ∃ S0 : MvPolynomial ({i // i ∈ P.I} ⊕ {i // i ∉ P.I} ⊕ Fin P.e) zc.A,
    (∀ b ∈ D.R, ∃ (q : MvPolynomial _ zc.A) (n : ℕ), b * evalRingHom ι (productVariables P) S0 ^ n = evalRingHom ι (productVariables P) q) ∧
    IsUnitIn D.R (evalRingHom ι (productVariables P) S0) ∧ ∀ q : MvPolynomial _ zc.A, evalRingHom ι (productVariables P) q ∈ D.R :=
  exists_evalRingHom_denominator_of_eq_adjoin ι zc.A D.R X P.I P.lam P.phi P.h₀ P.B₀ (fun i hi => (P.hlam i hi).1) P.unitX P.hB₀ P.h₀B P.h₀ne P.hR

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane

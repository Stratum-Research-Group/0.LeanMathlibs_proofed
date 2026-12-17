import Mathlib

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Foliation.CodimOne.Local

open IsLocalRing Polynomial
open scoped IntermediateField

theorem quotient_mem_maximalIdeal_iff {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) [IsLocalRing (R ⧸ I)] (x : R) :
    Ideal.Quotient.mk I x ∈ maximalIdeal (R ⧸ I) ↔ x ∈ maximalIdeal R := by
  simp only [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hx; exact h (hx.map _)
  · intro h hx
    apply h
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑(hx.unit⁻¹) : R ⧸ I)
    by_contra hxu
    have hxm : x ∈ maximalIdeal R := hxu
    have h1 : x * y - 1 ∈ I := by
      rw [← Ideal.Quotient.eq, _root_.map_mul, hy, _root_.map_one]; exact hx.mul_val_inv
    have h2 : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).sub_mem (Ideal.mul_mem_right y _ hxm) (hI h1)
      simpa using this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h2)

theorem isUnit_of_isUnit_quotient {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) [IsLocalRing (R ⧸ I)] {x : R}
    (hx : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  by_contra h
  exact ((quotient_mem_maximalIdeal_iff hI x).2 h) hx

theorem isLocalRing_quotient_of_le_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hI : I ≤ maximalIdeal R) : IsLocalRing (R ⧸ I) := by
  have hne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hI))
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem henselianLocalRing_quotient {R : Type*} [CommRing R] [HenselianLocalRing R] (I : Ideal R)
    (hI : I ≤ maximalIdeal R) : HenselianLocalRing (R ⧸ I) := by
  haveI hL : IsLocalRing (R ⧸ I) := isLocalRing_quotient_of_le_maximalIdeal I hI
  refine { toIsLocalRing := hL, is_henselian := ?_ }
  intro f hf a₀ h₀ h₁
  have hl : f ∈ Polynomial.lifts (Ideal.Quotient.mk I) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 (fun n => Ideal.Quotient.mk_surjective _)
  obtain ⟨F, hFf, -, hFm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hf
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  have e1 : f.eval (Ideal.Quotient.mk I b₀) = Ideal.Quotient.mk I (F.eval b₀) := by
    rw [← hFf, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have e2 : f.derivative.eval (Ideal.Quotient.mk I b₀) =
      Ideal.Quotient.mk I (F.derivative.eval b₀) := by
    rw [← hFf, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hb0 : F.eval b₀ ∈ maximalIdeal R := (quotient_mem_maximalIdeal_iff hI _).1 (e1 ▸ h₀)
  have hb1 : IsUnit (F.derivative.eval b₀) := isUnit_of_isUnit_quotient hI (e2 ▸ h₁)
  obtain ⟨b, hb, hbb⟩ := HenselianLocalRing.is_henselian F hFm b₀ hb0 hb1
  refine ⟨Ideal.Quotient.mk I b, ?_, ?_⟩
  · show Polynomial.eval _ f = 0
    rw [← hFf, Polynomial.eval_map, Polynomial.eval₂_at_apply, hb.eq_zero, _root_.map_zero]
  · rw [← _root_.map_sub]; exact (quotient_mem_maximalIdeal_iff hI _).2 hbb

theorem ringHom_eq_of_eqOn_algebraMap_and_adjoin {F E S : Type*} [Field F] [Field E] [Algebra F E] [CommRing S]
    (f g : E →+* S) (hF : ∀ x : F, f (algebraMap F E x) = g (algebraMap F E x)) {s : Set E}
    (hs : ∀ x ∈ s, f x = g x) : ∀ x ∈ IntermediateField.adjoin F s, f x = g x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap x => exact hF x
  | add x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
      by_cases h0 : x = 0
      · simp [h0]
      · have u1 : f x * f x⁻¹ = 1 := by rw [← _root_.map_mul, mul_inv_cancel₀ h0, _root_.map_one]
        have u2 : g x * g x⁻¹ = 1 := by rw [← _root_.map_mul, mul_inv_cancel₀ h0, _root_.map_one]
        calc f x⁻¹ = f x⁻¹ * (g x * g x⁻¹) := by rw [u2, mul_one]
          _ = (f x⁻¹ * f x) * g x⁻¹ := by rw [hx]; ring
          _ = g x⁻¹ := by rw [mul_comm (f x⁻¹), u1, one_mul]
  | mul x y _ _ hx hy => simp [hx, hy]

theorem algHom_of_finite_extension_unique {k κ S : Type*} [Field k] [CharZero k] [Field κ] [Algebra k κ] [CommRing S]
    [IsLocalRing S] [Algebra k S] {d : ℕ} (tt : Fin d → κ)
    [FiniteDimensional (IntermediateField.adjoin k (Set.range tt)) κ]
    (σ₁ σ₂ : κ →ₐ[k] S) (ht : ∀ j, σ₁ (tt j) = σ₂ (tt j))
    (hm : ∀ c, σ₁ c - σ₂ c ∈ maximalIdeal S) : σ₁ = σ₂ := by
  set K0 := IntermediateField.adjoin k (Set.range tt)
  have h0 : ∀ x ∈ K0, σ₁ x = σ₂ x :=
    ringHom_eq_of_eqOn_algebraMap_and_adjoin (F := k) (σ₁ : κ →+* S) (σ₂ : κ →+* S) (fun x => by simp)
      (by rintro _ ⟨j, rfl⟩; exact ht j)
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  haveI : CharZero K0 := charZero_of_injective_algebraMap (algebraMap k K0).injective
  ext c
  have hint : IsIntegral K0 c := Algebra.IsIntegral.isIntegral c
  set p := minpoly K0 c with hp
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  let ρ₁ : K0 →+* S := (σ₁ : κ →+* S).comp (algebraMap K0 κ)
  have hρ : ρ₁ = (σ₂ : κ →+* S).comp (algebraMap K0 κ) := by
    ext x; exact h0 x x.2
  have hev : ∀ (σ : κ →ₐ[k] S) (q : K0[X]), (σ : κ →+* S).comp (algebraMap K0 κ) = ρ₁ →
      (q.map ρ₁).eval (σ c) = σ (aeval c q) := by
    intro σ q hσ
    rw [Polynomial.eval_map, ← hσ, aeval_def]
    exact (Polynomial.hom_eval₂ q (algebraMap K0 κ) (σ : κ →+* S) c).symm
  have r1 : (p.map ρ₁).eval (σ₁ c) = 0 := by
    rw [hev σ₁ p rfl, hp, minpoly.aeval, _root_.map_zero]
  have r2 : (p.map ρ₁).eval (σ₂ c) = 0 := by
    rw [hev σ₂ p hρ.symm, hp, minpoly.aeval, _root_.map_zero]
  have hd : IsUnit ((p.map ρ₁).derivative.eval (σ₁ c)) := by
    rw [Polynomial.derivative_map, hev σ₁ _ rfl]
    exact (Ne.isUnit (hsep.aeval_derivative_ne_zero (minpoly.aeval K0 c))).map σ₁
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub r1 r2
    (fun h => (mem_maximalIdeal _).1 (hm c) h) hd

theorem exists_algHom_of_finite_extension_to_henselian_quotient {k κ R : Type*} [Field k] [CharZero k] [Field κ] [Algebra k κ] [CommRing R]
    [HenselianLocalRing R] [Algebra k R] {d : ℕ} (tt : Fin d → κ) (hind : AlgebraicIndependent k tt)
    [FiniteDimensional (IntermediateField.adjoin k (Set.range tt)) κ]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) (π : κ →ₐ[k] R ⧸ I) (τ : Fin d → R)
    (hτ : ∀ j, Ideal.Quotient.mk I (τ j) = π (tt j)) :
    ∃ σ : κ →ₐ[k] R, (∀ j, σ (tt j) = τ j) ∧ ∀ c, Ideal.Quotient.mk I (σ c) = π c := by
  haveI hLQ : IsLocalRing (R ⧸ I) := isLocalRing_quotient_of_le_maximalIdeal I hI
  set K0 := IntermediateField.adjoin k (Set.range tt) with hK0
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  haveI : CharZero K0 := charZero_of_injective_algebraMap (algebraMap k K0).injective

  let g : MvPolynomial (Fin d) k →ₐ[k] R := MvPolynomial.aeval τ
  have hgπ : ∀ P, Ideal.Quotient.mk I (g P) = π (MvPolynomial.aeval tt P) := by
    have : (Ideal.Quotient.mkₐ k I).comp g = π.comp (MvPolynomial.aeval tt) := by
      apply MvPolynomial.algHom_ext; intro j; simp [g, hτ]
    intro P
    have := congrArg (fun φ : MvPolynomial (Fin d) k →ₐ[k] R ⧸ I => φ P) this
    simpa using this
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin d) k), IsUnit (g y) := by
    rintro ⟨P, hP⟩
    have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
    apply isUnit_of_isUnit_quotient hI
    rw [hgπ]
    apply IsUnit.map
    apply Ne.isUnit
    intro h; apply hP0
    apply (algebraicIndependent_iff_injective_aeval.1 hind)
    rw [h, _root_.map_zero]
  let L : FractionRing (MvPolynomial (Fin d) k) →ₐ[k] R := IsLocalization.liftAlgHom hunit
  let e := hind.aevalEquivField
  let σ0 : K0 →ₐ[k] R := L.comp e.symm.toAlgHom
  have hσ0e : ∀ a, σ0 (e a) = L a := by intro a; simp [σ0]
  have hLX : ∀ j, L (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X j)) = τ j := by
    intro j; simp [L, IsLocalization.lift_eq, g]
  have heX : ∀ j, ((e (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X j)) : K0) : κ) = tt j := by
    intro j; simp [e]
  have hσ0t : ∀ j, σ0 ⟨tt j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ = τ j := by
    intro j
    have : (⟨tt j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : K0) =
        e (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X j)) := Subtype.ext (heX j).symm
    rw [this, hσ0e, hLX]
  have hσ0π : ∀ x : K0, Ideal.Quotient.mk I (σ0 x) = π (x : κ) := by
    have key : ((Ideal.Quotient.mk I).comp (σ0 : K0 →+* R)).comp (e : FractionRing (MvPolynomial (Fin d) k) →+* K0) =
        ((π : κ →+* R ⧸ I).comp (algebraMap K0 κ)).comp (e : FractionRing (MvPolynomial (Fin d) k) →+* K0) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin d) k))
      apply MvPolynomial.ringHom_ext
      · intro r
        have h1 : (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))) (MvPolynomial.C r)
            = algebraMap k (FractionRing (MvPolynomial (Fin d) k)) r := by
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        simp only [RingHom.comp_apply, h1]
        have h2 : (e : FractionRing (MvPolynomial (Fin d) k) →+* K0) (algebraMap k _ r) = algebraMap k K0 r :=
          e.commutes r
        rw [h2, ← IsScalarTower.algebraMap_apply k K0 κ]
        simp
      · intro j
        simp only [RingHom.comp_apply]
        erw [hσ0e, hLX, hτ, ← heX j]
        rfl
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    have := congrArg (fun φ : FractionRing (MvPolynomial (Fin d) k) →+* R ⧸ I => φ a) key
    simpa using this

  obtain ⟨α, hα⟩ := Field.exists_primitive_element K0 κ
  have hint : IsIntegral K0 α := Algebra.IsIntegral.isIntegral α
  set p := minpoly K0 α with hp
  letI alg0 : Algebra K0 R := (σ0 : K0 →+* R).toAlgebra
  haveI : IsScalarTower k K0 R := IsScalarTower.of_algebraMap_eq (fun c => (σ0.commutes c).symm)
  have hE : ∀ (q : K0[X]) (b : R), Ideal.Quotient.mk I ((q.map (algebraMap K0 R)).eval b) =
      (q.map ((π : κ →+* R ⧸ I).comp (algebraMap K0 κ))).eval (Ideal.Quotient.mk I b) := by
    intro q b
    rw [eval_map, eval_map, Polynomial.hom_eval₂]
    congr 1
    ext x; exact hσ0π x
  have hπ : ∀ q : K0[X], (q.map ((π : κ →+* R ⧸ I).comp (algebraMap K0 κ))).eval (π α) = π (aeval α q) := by
    intro q
    rw [eval_map, aeval_def]
    exact (Polynomial.hom_eval₂ q (algebraMap K0 κ) (π : κ →+* R ⧸ I) α).symm
  obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective (π α)
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hd0 : aeval α (derivative p) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval K0 α)
  have hF0 : (p.map (algebraMap K0 R)).eval b₀ ∈ maximalIdeal R := by
    rw [← quotient_mem_maximalIdeal_iff hI, hE, hb₀, hπ, hp, minpoly.aeval, _root_.map_zero]
    exact Ideal.zero_mem _
  have hF1 : IsUnit ((p.map (algebraMap K0 R)).derivative.eval b₀) := by
    apply isUnit_of_isUnit_quotient hI
    rw [derivative_map, hE, hb₀, hπ]
    exact (Ne.isUnit hd0).map π
  obtain ⟨y, hy, hyb⟩ := HenselianLocalRing.is_henselian _ ((minpoly.monic hint).map _) b₀ hF0 hF1
  let pb := IntermediateField.adjoin.powerBasis hint
  have hpb : minpoly K0 pb.gen = p := by
    rw [IntermediateField.adjoin.powerBasis_gen]; exact IntermediateField.minpoly_gen K0 α
  have hy' : aeval y (minpoly K0 pb.gen) = 0 := by
    rw [hpb, aeval_def, ← eval_map]; exact hy
  let σ1 : K0⟮α⟯ →ₐ[K0] R := pb.lift y hy'
  let ι : κ →ₐ[K0] K0⟮α⟯ := ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv).symm.toAlgHom
  let σK : κ →ₐ[K0] R := σ1.comp ι
  have hια : ι α = IntermediateField.AdjoinSimple.gen K0 α := by
    apply Subtype.ext
    simp [ι]
  have hσKα : σK α = y := by
    show σ1 (ι α) = y
    rw [hια, ← IntermediateField.adjoin.powerBasis_gen hint]
    exact pb.lift_gen y hy'
  refine ⟨σK.restrictScalars k, ?_, ?_⟩
  · intro j
    show σK (algebraMap K0 κ ⟨tt j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩) = τ j
    rw [σK.commutes]
    exact hσ0t j
  · have hroot : Ideal.Quotient.mk I y = π α := by
      symm
      refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := p.map ((π : κ →+* R ⧸ I).comp (algebraMap K0 κ)))
        ?_ ?_ ?_ ?_
      · rw [hπ, hp, minpoly.aeval, _root_.map_zero]
      · rw [← hE]; rw [hy.eq_zero, _root_.map_zero]
      · intro hu
        have : Ideal.Quotient.mk I (y - b₀) ∈ maximalIdeal (R ⧸ I) := (quotient_mem_maximalIdeal_iff hI _).2 hyb
        rw [_root_.map_sub, hb₀] at this
        have h2 : π α - Ideal.Quotient.mk I y = -(Ideal.Quotient.mk I y - π α) := by ring
        rw [h2] at hu
        have hu' := hu.neg
        rw [neg_neg] at hu'
        exact this hu'
      · rw [derivative_map, hπ]; exact (Ne.isUnit hd0).map π
    intro c
    have hc : c ∈ IntermediateField.adjoin K0 {α} := by
      rw [hα]; exact IntermediateField.mem_top
    refine ringHom_eq_of_eqOn_algebraMap_and_adjoin (F := K0) ((Ideal.Quotient.mk I).comp ((σK.restrictScalars k : κ →ₐ[k] R) : κ →+* R))
      (π : κ →+* R ⧸ I) ?_ ?_ c hc
    · intro x
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      rw [σK.commutes]
      exact hσ0π x
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      rw [hσKα, hroot]

end Foliation.CodimOne.Local

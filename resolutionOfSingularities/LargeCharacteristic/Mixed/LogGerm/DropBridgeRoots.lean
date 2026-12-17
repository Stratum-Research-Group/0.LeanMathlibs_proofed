import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.CentreIdealFacts
import Mathlib.RingTheory.MvPowerSeries.Rename

noncomputable section

universe u

open Polynomial

namespace LargeCharacteristic.Mixed

theorem logDropRoots_criterion {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    (ν : RealValuation (AlgebraicClosure (FractionRing (MvPowerSeries σ k))))
    (hν : ∀ (g : MvPowerSeries σ k) (a : ℝ), 0 ≤ a → (g ∈ C.ideal a ↔ (a : WithTop ℝ) ≤
      ν (algebraMap (MvPowerSeries σ k) (AlgebraicClosure (FractionRing (MvPowerSeries σ k))) g)))
    {P : (MvPowerSeries σ k)[X]} (hP : P.Monic) {A : ℝ} (hA : 0 ≤ A) :
    (∀ θ ∈ (P.map (algebraMap (MvPowerSeries σ k)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ k))))).roots, (A : WithTop ℝ) ≤ ν θ) ↔
      ∀ l ≤ P.natDegree, P.coeff (P.natDegree - l) ∈ C.ideal (l * A) := by
  set L := FractionRing (MvPowerSeries σ k)
  set E := AlgebraicClosure L
  let v : RealValuation L := ν.comap (algebraMap L E)
  have hw : ∀ z : L, ν (algebraMap L E z) = v z := fun z => rfl
  have hPL : (P.map (algebraMap (MvPowerSeries σ k) L)).Monic := hP.map _
  have hroots : ((P.map (algebraMap (MvPowerSeries σ k) L)).map (algebraMap L E)) =
      P.map (algebraMap (MvPowerSeries σ k) E) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have key := weakNewton_roots_ge_iff v ν hw hPL (IsAlgClosed.splits _) A
  rw [hroots, hP.natDegree_map] at key
  simp only [Polynomial.coeff_map] at key
  rw [key]
  refine forall₂_congr fun l _ => ?_
  rw [hν _ _ (mul_nonneg (Nat.cast_nonneg l) hA)]
  rw [← hw, ← IsScalarTower.algebraMap_apply (MvPowerSeries σ k) L E]

theorem logDropRoots_root_bound {K : Type*} [Field K] (ν : RealValuation K) {A : ℝ}
    {M : ℕ} {c : ℕ → K} {θ : K} (hc : ∀ l ∈ Finset.Icc 1 M, ((l * A : ℝ) : WithTop ℝ) ≤ ν (c l))
    (heq : θ ^ M + ∑ l ∈ Finset.Icc 1 M, c l * θ ^ (M - l) = 0) : (A : WithTop ℝ) ≤ ν θ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht, WithTop.coe_lt_coe] at hlt
  have hpow : ∀ n : ℕ, ν (θ ^ n) = (((n : ℝ) * t : ℝ) : WithTop ℝ) := by
    intro n
    rw [AddValuation.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum : (((M : ℝ) * t : ℝ) : WithTop ℝ) < ν (∑ l ∈ Finset.Icc 1 M, c l * θ ^ (M - l)) := by
    refine Finset.sum_induction _ (fun z => (((M : ℝ) * t : ℝ) : WithTop ℝ) < ν z) ?_ ?_ ?_
    · intro p q hp hq
      exact lt_of_lt_of_le (lt_min hp hq) (ν.map_add p q)
    · rw [AddValuation.map_zero]
      exact WithTop.coe_lt_top _
    · intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
      have hlM : l ≤ M := (Finset.mem_Icc.1 hl).2
      rw [AddValuation.map_mul, hpow]
      refine lt_of_lt_of_le ?_ (add_le_add (hc l hl) le_rfl)
      rw [← WithTop.coe_add, WithTop.coe_lt_coe, Nat.cast_sub hlM]
      have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      nlinarith
  have hθ : θ ^ M = -∑ l ∈ Finset.Icc 1 M, c l * θ ^ (M - l) := eq_neg_of_add_eq_zero_left heq
  have := congrArg ν hθ
  rw [AddValuation.map_neg, hpow] at this
  rw [this] at hsum
  exact lt_irrefl _ hsum

def logDropRootsIo {τ V κ R : Type*} [Fintype τ] [CommRing κ] [CommRing R]
    (Ψ : R →+* MvPowerSeries τ κ) : MvPolynomial V R →+* MvPowerSeries (τ ⊕ V) κ :=
  MvPolynomial.eval₂Hom
    ((MvPowerSeries.rename (⇑(Function.Embedding.inl : τ ↪ τ ⊕ V))).toRingHom.comp Ψ)
    (fun v => MvPowerSeries.X (Sum.inr v))

theorem logDropRootsIo_coeff {τ V κ R : Type*} [Fintype τ] [CommRing κ] [CommRing R]
    (Ψ : R →+* MvPowerSeries τ κ) (P : MvPolynomial V R) (β : τ ⊕ V →₀ ℕ) :
    MvPowerSeries.coeff β (logDropRootsIo Ψ P) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp β).1
        (Ψ (P.coeff (Finsupp.sumFinsuppEquivProdFinsupp β).2)) := by
  classical
  induction P using MvPolynomial.induction_on generalizing β
  · rename_i c
    simp only [logDropRootsIo, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.coeff_C]
    by_cases hb : (Finsupp.sumFinsuppEquivProdFinsupp β).2 = 0
    · have hβ : β = Finsupp.embDomain (Function.Embedding.inl : τ ↪ τ ⊕ V)
          (Finsupp.sumFinsuppEquivProdFinsupp β).1 := by
        ext x
        rcases x with x | y
        · rw [show (Sum.inl x : τ ⊕ V) = (Function.Embedding.inl : τ ↪ τ ⊕ V) x from rfl,
            Finsupp.embDomain_apply_self, Finsupp.fst_sumFinsuppEquivProdFinsupp]
          rfl
        · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨z, hz⟩; cases hz)]
          rw [← Finsupp.snd_sumFinsuppEquivProdFinsupp, hb]
          rfl
      rw [hb, if_pos rfl]
      conv_lhs => rw [hβ]
      exact MvPowerSeries.coeff_embDomain_rename _ _ _
    · rw [if_neg (Ne.symm hb), map_zero, map_zero]
      apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨δ, hδ⟩
      apply hb
      ext y
      rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, ← hδ, Finsupp.mapDomain_of_notMem_range]
      · rfl
      · rintro ⟨z, hz⟩; cases hz
  · rename_i p q hp hq
    rw [map_add, map_add, hp, hq, MvPolynomial.coeff_add_apply, map_add, map_add]
  · rename_i p v hp
    have hXv : logDropRootsIo (V := V) Ψ (MvPolynomial.X v) = MvPowerSeries.X (Sum.inr v) := by
      simp only [logDropRootsIo, MvPolynomial.eval₂Hom_X']
    rw [map_mul, hXv, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial, MvPolynomial.X,
      MvPolynomial.coeff_mul_monomial']
    have hiff : Finsupp.single (Sum.inr v : τ ⊕ V) 1 ≤ β ↔
        Finsupp.single v 1 ≤ (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
      rw [Finsupp.single_le_iff, Finsupp.single_le_iff, Finsupp.snd_sumFinsuppEquivProdFinsupp]
    by_cases h1 : Finsupp.single (Sum.inr v : τ ⊕ V) 1 ≤ β
    · rw [if_pos h1, if_pos (hiff.1 h1), hp, mul_one, mul_one]
      have e1 : (Finsupp.sumFinsuppEquivProdFinsupp (β - Finsupp.single (Sum.inr v) 1)).1 =
          (Finsupp.sumFinsuppEquivProdFinsupp β).1 := by
        ext x
        simp [Finsupp.tsub_apply]
      have e2 : (Finsupp.sumFinsuppEquivProdFinsupp (β - Finsupp.single (Sum.inr v) 1)).2 =
          (Finsupp.sumFinsuppEquivProdFinsupp β).2 - Finsupp.single v 1 := by
        ext y
        simp [Finsupp.tsub_apply, Finsupp.single_apply]
      rw [e1, e2]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h)), map_zero, map_zero]

theorem logDropRoots_nu_prod {ι Ω : Type*} [Fintype ι] [Field Ω] (ν : RealValuation Ω)
    (y : ι → Ω) (n : ι → ℕ) (a : ι → ℝ) (hy : ∀ j, ((a j : ℝ) : WithTop ℝ) ≤ ν (y j)) :
    ((∑ j, (n j : ℝ) * a j : ℝ) : WithTop ℝ) ≤ ν (∏ j, y j ^ n j) := by
  classical
  have hpow : ∀ j (k : ℕ), (((k : ℝ) * a j : ℝ) : WithTop ℝ) ≤ ν (y j ^ k) := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, AddValuation.map_mul]
      refine le_trans ?_ (add_le_add ih (hy j))
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by push_cast; ring_nf; exact le_rfl)
  have key : ∀ S : Finset ι,
      ((∑ j ∈ S, (n j : ℝ) * a j : ℝ) : WithTop ℝ) ≤ ν (∏ j ∈ S, y j ^ n j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, AddValuation.map_mul, WithTop.coe_add]
      exact add_le_add (hpow j (n j)) ih
  exact key Finset.univ

theorem logDropRoots_nonneg_of_point {R G W Ω : Type*} [CommRing R] [CommRing G] [Algebra R G]
    [Algebra.IsIntegral R G] [CommRing W] [Field Ω] [Algebra W Ω] (io : R →+* W)
    (ν : RealValuation Ω) (hν0 : ∀ h : W, 0 ≤ ν (algebraMap W Ω h)) (t : G →+* Ω)
    (ht : t.comp (algebraMap R G) = (algebraMap W Ω).comp io) (y : G) : 0 ≤ ν (t y) := by
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) y
  refine RealValuation.nonneg_of_isIntegral ν hν0 ⟨p.map io, hpm.map io, ?_⟩
  rw [Polynomial.eval₂_map, ← ht, ← Polynomial.hom_eval₂, hp, map_zero]

theorem logDropRoots_roots_of_points {R G κ σ : Type*} [CommRing R] [IsDomain R] [CommRing G]
    [Algebra R G] [Module.Finite R G] [Fintype σ] [Field κ]
    (io : R →+* MvPowerSeries σ κ) (hio : Function.Injective io)
    (ν : RealValuation (AlgebraicClosure (FractionRing (MvPowerSeries σ κ)))) {A : ℝ} (z : G)
    (P : R[X]) (hP : P.map (algebraMap R (FractionRing R)) = genericCharpoly R G z)
    (hz : ∀ t : G →+* AlgebraicClosure (FractionRing (MvPowerSeries σ κ)),
      t.comp (algebraMap R G) = (algebraMap _ _).comp io → (A : WithTop ℝ) ≤ ν (t z)) :
    ∀ θ ∈ (P.map ((algebraMap (MvPowerSeries σ κ)
      (AlgebraicClosure (FractionRing (MvPowerSeries σ κ)))).comp io)).roots,
      (A : WithTop ℝ) ≤ ν θ := by
  classical
  set Ω := AlgebraicClosure (FractionRing (MvPowerSeries σ κ))
  set r : R →+* Ω := (algebraMap (MvPowerSeries σ κ) Ω).comp io with hrdef
  have hW : Function.Injective (algebraMap (MvPowerSeries σ κ) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)) Ω]
    exact (algebraMap (FractionRing (MvPowerSeries σ κ)) Ω).injective.comp
      (IsFractionRing.injective (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)))
  have hr : Function.Injective r := hW.comp hio
  let j : FractionRing R →+* Ω := IsFractionRing.lift hr
  letI : Algebra (FractionRing R) Ω := j.toAlgebra
  let lam : AlgebraicClosure (FractionRing R) →ₐ[FractionRing R] Ω := IsAlgClosed.lift
  have hlam : ∀ p : R, lam (algebraMap R (AlgebraicClosure (FractionRing R)) p) = r p := by
    intro p
    rw [IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)),
      lam.commutes]
    exact IsFractionRing.lift_algebraMap hr p
  obtain ⟨S, mult, -, hm1, -, hprod⟩ := genericCharpoly_eq_prod_geometricPoint (R := R) (E := G)
  have hmap : P.map r = ∏ g ∈ S, (Polynomial.X - Polynomial.C (lam (g z))) ^ mult g := by
    have e1 : P.map r = ((P.map (algebraMap R (FractionRing R))).map
        (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).map lam.toRingHom := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)),
        hlam]
    rw [e1, hP, hprod z, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    simp
  intro θ hθ
  have hθ' : (P.map r).IsRoot θ := (Polynomial.mem_roots'.1 hθ).2
  rw [hmap, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hθ'
  obtain ⟨g, hg, hg0⟩ := hθ'
  rw [Polynomial.eval_pow, pow_eq_zero_iff (by have := hm1 g hg; omega), Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hg0
  rw [hg0]
  refine hz (lam.toRingHom.comp g.toRingHom) ?_
  ext p
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact hlam p

section DropBridgeRoots

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} {g : Gauge Ng} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logDropRoots_weight (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] {κ : Type u} [Field κ]
    (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ ≃+* logConeBase x Y e N nY nE)
    (hΦe : ∀ j, Φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j.1))
    (i : Fin m) {K : ℕ} (hK : 0 < K) (kY : Fin a → ℕ) (kE : Fin s → ℕ)
    (hkY : ∀ j, (w j : ℝ) = (kY j : ℝ) / K) (M : ℕ) (c : ℕ → logGrRed x Y e N nY nE)
    (hM : 1 ≤ M)
    (hc : ∀ l, c l ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ),
      l * K ≤ ∑ j, b j * kY j + ∑ j, γ j * kE j ∧
      z = (∏ j, logGrRedMk x Y e N nY nE
          (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ^ b j) *
        ∏ j, logGrRedE x Y e N nY nE j ^ γ j})
    (heq : logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ M +
      ∑ l ∈ Finset.Icc 1 M,
        c l * logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ (M - l) = 0)
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (l : ℕ) (hlμ : l ≤ F.deg)
    (b : LogConeVar a nE →₀ ℕ) (hb : b ∈ ((F.f i).coeff (F.deg - l)).support)
    (γ : Fin f ⊕ {j : Fin s // nE j = 0} →₀ ℕ)
    (hγ : MvPowerSeries.coeff γ (Φ.symm (((F.f i).coeff (F.deg - l)).coeff b)) ≠ 0) :
    l * K ≤ ∑ j, b (Sum.inl j) * kY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * kE j.1 +
      ∑ j : {j : Fin s // nE j = 0}, γ (Sum.inr j) * kE j.1 := by
  classical
  let Ψ : logConeBase x Y e N nY nE →+* MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ :=
    Φ.symm.toRingHom
  let io := logDropRootsIo (V := LogConeVar a nE) Ψ
  let ω : (Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE → ℝ :=
    Sum.elim (Sum.elim (fun _ => 0) (fun j => (kE j.1 : ℝ)))
      (Sum.elim (fun j => (kY j : ℝ)) (fun j => (kE j.1 : ℝ)))
  have hω : ∀ t, 0 ≤ ω t := by
    rintro ((k | j) | (j | j)) <;> simp [ω]
  let C : Centre ((Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE) κ := Centre.standard ω hω
  let ν := LocalInvariant.rootIdealValuation C
  have hν : ∀ (h : MvPowerSeries ((Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE) κ) (r : ℝ),
      0 ≤ r → (h ∈ C.ideal r ↔ (r : WithTop ℝ) ≤ ν (algebraMap _
        (AlgebraicClosure (FractionRing
          (MvPowerSeries ((Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE) κ))) h)) :=
    fun h r _ => (LocalInvariant.rootIdealValuation_algebraMap C h r).symm
  have hν0 := LocalInvariant.rootIdealValuation_algebraMap_nonneg C
  have hX : ∀ t, ((ω t : ℝ) : WithTop ℝ) ≤ ν (algebraMap _
      (AlgebraicClosure (FractionRing
        (MvPowerSeries ((Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE) κ)))
      (MvPowerSeries.X t)) :=
    fun t => (LocalInvariant.rootIdealValuation_algebraMap C _ _).2
      (Centre.standard_X_mem_ideal ω hω t)
  have hio : Function.Injective io := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    ext b'
    rw [MvPolynomial.coeff_zero_apply]
    apply Φ.symm.injective
    rw [map_zero]
    ext γ'
    have h1 := logDropRootsIo_coeff Ψ P (Finsupp.sumFinsuppEquivProdFinsupp.symm (γ', b'))
    rw [Equiv.apply_symm_apply, show logDropRootsIo Ψ P = 0 from hP, map_zero] at h1
    rw [map_zero]
    exact h1.symm
  letI : Algebra (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (logGr x Y e N nY nE) := (logConeMap x Y e N nY nE).toAlgebra
  have hfin : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := logConeMap_finite hS.toIsLogConeData
  haveI : Algebra.IsIntegral (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := Algebra.IsIntegral.of_finite _ _
  have hchar : (F.f i).map (algebraMap _ (FractionRing _)) =
      genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) (logConeX x Y e N nY nE i) := by
    rw [hF.map_eq i, logConeCharpoly, dif_pos hfin]
  have hz : ∀ t : logGr x Y e N nY nE →+* AlgebraicClosure (FractionRing
        (MvPowerSeries ((Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE) κ)),
      t.comp (algebraMap _ (logGr x Y e N nY nE)) = (algebraMap _ _).comp io →
      ((K : ℝ) : WithTop ℝ) ≤ ν (t (logConeX x Y e N nY nE i)) := by
    intro t ht
    have hnn : ∀ y, 0 ≤ ν (t y) := logDropRoots_nonneg_of_point io ν hν0 t ht
    let t0 : logGrRed x Y e N nY nE →+* AlgebraicClosure (FractionRing
        (MvPowerSeries ((Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE) κ)) :=
      Ideal.Quotient.lift (nilradical (logGr x Y e N nY nE)) t (fun y hy =>
        ((mem_nilradical.1 hy).map t).eq_zero)
    have ht0 : ∀ y, t0 (logGrRedMk x Y e N nY nE y) = t y := fun y =>
      Ideal.Quotient.lift_mk _ _ _
    have htr : ∀ p, t (logConeMap x Y e N nY nE p) = algebraMap _ _ (io p) := fun p =>
      RingHom.congr_fun ht p
    have hYv : ∀ j, ((kY j : ℝ) : WithTop ℝ) ≤ ν (t0 (logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))) := by
      intro j
      rw [ht0]
      have h1 : (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j) : logGr x Y e N nY nE) =
          logConeMap x Y e N nY nE (MvPolynomial.X (Sum.inl j)) := by
        simp [logConeMap, logConeGen]
      have h2 : io (MvPolynomial.X (Sum.inl j)) = MvPowerSeries.X (Sum.inr (Sum.inl j)) := by
        simp [io, logDropRootsIo]
      rw [h1, htr, h2]
      exact hX (Sum.inr (Sum.inl j))
    have hEv : ∀ j, ((kE j : ℝ) : WithTop ℝ) ≤ ν (t0 (logGrRedE x Y e N nY nE j)) := by
      intro j
      rw [logGrRedE, ht0]
      by_cases hj : 0 < nE j
      · have h1 : (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j) : logGr x Y e N nY nE) =
            logConeMap x Y e N nY nE (MvPolynomial.X (Sum.inr ⟨j, hj⟩)) := by
          simp [logConeMap, logConeGen]
        have h2 : io (MvPolynomial.X (Sum.inr ⟨j, hj⟩)) =
            MvPowerSeries.X (Sum.inr (Sum.inr ⟨j, hj⟩)) := by
          simp [io, logDropRootsIo]
        rw [h1, htr, h2]
        exact hX (Sum.inr (Sum.inr ⟨j, hj⟩))
      · have hj0 : nE j = 0 := by omega
        have hv : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
          apply Subtype.ext
          simp [logVertexE, Laurent.monomial, hj0]
          rfl
        have h1 : (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j) : logGr x Y e N nY nE) =
            logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ (e j))) := by
          rw [hv, logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
          rfl
        have h3 : Ψ (Ideal.Quotient.mk _ (e j)) = MvPowerSeries.X (Sum.inr ⟨j, hj0⟩) := by
          rw [← hΦe ⟨j, hj0⟩]
          exact Φ.symm_apply_apply _
        have h2 : io (MvPolynomial.C (Ideal.Quotient.mk _ (e j))) =
            MvPowerSeries.X (Sum.inl (Sum.inr ⟨j, hj0⟩)) := by
          show MvPolynomial.eval₂Hom _ _ _ = _
          rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, h3]
          exact MvPowerSeries.rename_X _ _
        rw [h1, htr, h2]
        exact hX (Sum.inl (Sum.inr ⟨j, hj0⟩))
    have hcv : ∀ l', (((l' * K : ℕ) : ℝ) : WithTop ℝ) ≤ ν (t0 (c l')) := by
      intro l'
      refine Submodule.span_induction (p := fun z _ => (((l' * K : ℕ) : ℝ) : WithTop ℝ) ≤ ν (t0 z))
        ?_ ?_ ?_ ?_ (hc l')
      · rintro z ⟨b', γ', hw', rfl⟩
        rw [map_mul, map_prod, map_prod, AddValuation.map_mul]
        simp only [map_pow]
        have h1 := logDropRoots_nu_prod ν _ b' (fun j => (kY j : ℝ)) hYv
        have h2 := logDropRoots_nu_prod ν _ γ' (fun j => (kE j : ℝ)) hEv
        refine le_trans ?_ (add_le_add h1 h2)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        exact_mod_cast hw'
      · rw [map_zero, AddValuation.map_zero]
        exact le_top
      · intro y z _ _ hy hz
        rw [map_add]
        exact le_trans (le_min hy hz) (ν.map_add _ _)
      · intro r y _ hy
        rw [smul_eq_mul, map_mul, AddValuation.map_mul]
        obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
        have h0 : 0 ≤ ν (t0 (Ideal.Quotient.mk _ r')) := by
          have := hnn r'
          rwa [← ht0] at this
        calc (((l' * K : ℕ) : ℝ) : WithTop ℝ) = 0 + (((l' * K : ℕ) : ℝ) : WithTop ℝ) := by
              rw [zero_add]
          _ ≤ _ := add_le_add h0 hy
    have heq' := congrArg t0 heq
    rw [map_add, map_zero, map_pow, map_sum] at heq'
    simp only [map_mul, map_pow, ht0] at heq'
    refine logDropRoots_root_bound ν (c := fun l' => t0 (c l')) (fun l' _ => ?_) heq'
    have := hcv l'
    push_cast at this
    exact this
  have hroots := logDropRoots_roots_of_points io hio ν (A := (K : ℝ)) (logConeX x Y e N nY nE i)
    (F.f i) hchar hz
  have hQ : ((F.f i).map io).Monic := (F.monic i).map io
  have hQdeg : ((F.f i).map io).natDegree = F.deg := by
    rw [(F.monic i).natDegree_map, F.natDegree_eq i]
  have hcrit := (logDropRoots_criterion C ν hν hQ (A := (K : ℝ)) (Nat.cast_nonneg K)).1
    (by rw [Polynomial.map_map]; exact hroots)
  have hmem := hcrit l (by rw [hQdeg]; exact hlμ)
  rw [hQdeg, Polynomial.coeff_map, C.mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl)] at hmem
  have hβ := hmem (Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, b)) (by
    show MvPowerSeries.coeff _ (logDropRootsIo Ψ _) ≠ 0
    rw [logDropRootsIo_coeff, Equiv.apply_symm_apply]
    exact hγ)
  have hβ' : (l : ℝ) * K ≤ exponentWeight ω (Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, b)) := hβ
  simp only [exponentWeight, Fintype.sum_sum_type, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, ω, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, zero_add] at hβ'
  have hfin' : ((l * K : ℕ) : ℝ) ≤ ((∑ j, b (Sum.inl j) * kY j +
      ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * kE j.1 +
      ∑ j : {j : Fin s // nE j = 0}, γ (Sum.inr j) * kE j.1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hfin'

end DropBridgeRoots

end LargeCharacteristic.Mixed

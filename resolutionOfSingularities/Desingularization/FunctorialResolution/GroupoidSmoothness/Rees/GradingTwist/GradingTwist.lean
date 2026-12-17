import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TwistInvariance
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.GradingTwist

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

open Polynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma eq_sum_homogeneous (f : Q.bigradedAlgebra) :
    f = ∑ ν ∈ (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support, Q.generator (coeff_mem_gradedPiece Q f.2 ν) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact (AddMonoidAlgebra.sum_coeff_single _).symm

lemma ringHom_ext_reesAlgebra {R : Type*} [Semiring R] {φ ψ : Q.bigradedAlgebra →+* R}
    (h : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν), φ (Q.generator hx) = ψ (Q.generator hx)) : φ = ψ := by
  refine RingHom.ext fun f => ?_
  rw [eq_sum_homogeneous Q f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ => h ν _ _

noncomputable def secondGradingAlgebra : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] Polynomial (AddMonoidAlgebra K (ℕ × ℕ)) :=
  AddMonoidAlgebra.lift K (Polynomial (AddMonoidAlgebra K (ℕ × ℕ))) (ℕ × ℕ)
    { toFun := fun ν => monomial (Multiplicative.toAdd ν).2 (AddMonoidAlgebra.single (Multiplicative.toAdd ν) 1)
      map_one' := by
        simp only [toAdd_one, Prod.snd_zero, monomial_zero_left]
        rw [show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (1 : K)) = 1 from rfl, map_one]
      map_mul' := fun _ _ => by
        simp [monomial_mul_monomial, AddMonoidAlgebra.single_mul_single] }

lemma secondGradingAlgebra_single (ν : ℕ × ℕ) (x : K) :
    secondGradingAlgebra (AddMonoidAlgebra.single ν x) = monomial ν.2 (AddMonoidAlgebra.single ν x) := by
  simp only [secondGradingAlgebra, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Polynomial.smul_monomial, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end

section

open Polynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

noncomputable def secondGradingFun (f : Q.bigradedAlgebra) : Polynomial Q.bigradedAlgebra :=
  ∑ ν ∈ (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support, monomial ν.2 (Q.generator (coeff_mem_gradedPiece Q f.2 ν))

lemma map_secondGradingFun (f : Q.bigradedAlgebra) :
    Polynomial.map Q.bigradedAlgebra.val.toRingHom (secondGradingFun Q f) = secondGradingAlgebra (f : AddMonoidAlgebra K (ℕ × ℕ)) := by
  have hf : (f : AddMonoidAlgebra K (ℕ × ℕ)) = ∑ ν ∈ (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support,
      AddMonoidAlgebra.single ν ((f : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν) :=
    (AddMonoidAlgebra.sum_coeff_single _).symm
  conv_rhs => rw [hf]
  rw [map_sum, secondGradingFun, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Polynomial.map_monomial, secondGradingAlgebra_single]
  rfl

lemma map_val_injective : Function.Injective (Polynomial.map (Q.bigradedAlgebra.val.toRingHom)) := by
  exact Polynomial.map_injective _ (fun a b h => Subtype.ext h)

noncomputable def secondGrading : Q.bigradedAlgebra →+* Polynomial Q.bigradedAlgebra where
  toFun := secondGradingFun Q
  map_one' := map_val_injective Q (by rw [map_secondGradingFun, Polynomial.map_one, OneMemClass.coe_one, map_one])
  map_mul' a b := map_val_injective Q (by rw [Polynomial.map_mul, map_secondGradingFun, map_secondGradingFun, map_secondGradingFun, MulMemClass.coe_mul, map_mul])
  map_zero' := map_val_injective Q (by rw [map_secondGradingFun, Polynomial.map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' a b := map_val_injective Q (by rw [Polynomial.map_add, map_secondGradingFun, map_secondGradingFun, map_secondGradingFun, AddMemClass.coe_add, map_add])

lemma secondGrading_homogeneous {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : secondGrading Q (Q.generator hx) = monomial ν.2 (Q.generator hx) := by
  apply map_val_injective Q
  show Polynomial.map _ (secondGradingFun Q (Q.generator hx)) = _
  rw [map_secondGradingFun, Polynomial.map_monomial]
  exact secondGradingAlgebra_single ν x

end

section

open Polynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

open LaurentPolynomial in
noncomputable def reesGradingToChart : Q.bigradedAlgebra →+* LaurentPolynomial (Q.Chart h₁ h₂) :=
  (toLaurent : Polynomial (Q.Chart h₁ h₂) →+* LaurentPolynomial (Q.Chart h₁ h₂)).comp
    ((mapRingHom (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))).comp (secondGrading Q))

lemma reesGradingToChart_homogeneous {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    reesGradingToChart h₁ h₂ (Q.generator hx) = LaurentPolynomial.C (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) *
      LaurentPolynomial.T (ν.2 : ℤ) := by
  simp only [reesGradingToChart, RingHom.coe_comp, Function.comp_apply, secondGrading_homogeneous,
    Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T]

lemma isUnit_reesGradingToChart : IsUnit (reesGradingToChart h₁ h₂ (Q.generator h₁ * Q.generator h₂)) := by
  have hu : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  rw [map_mul, reesGradingToChart_homogeneous, reesGradingToChart_homogeneous]
  have e : ∀ (a b : Q.Chart h₁ h₂) (i j : ℤ), LaurentPolynomial.C a * LaurentPolynomial.T i *
      (LaurentPolynomial.C b * LaurentPolynomial.T j) = LaurentPolynomial.C (a * b) * LaurentPolynomial.T (i + j) := by
    intro a b i j
    rw [map_mul, LaurentPolynomial.T_add]
    ring
  rw [e]
  exact (hu.map LaurentPolynomial.C).mul (LaurentPolynomial.isUnit_T _)

end
section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

open LaurentPolynomial

noncomputable def chartGrading : Q.Chart h₁ h₂ →+* LaurentPolynomial (Q.Chart h₁ h₂) :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) (isUnit_reesGradingToChart h₁ h₂)

lemma chartGrading_algebraMap (s : Q.bigradedAlgebra) : chartGrading h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) = reesGradingToChart h₁ h₂ s := by
  unfold chartGrading
  rw [IsLocalization.Away.lift_eq]

lemma chartGrading_homogeneous {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    chartGrading h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) =
      C (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) * T (ν.2 : ℤ) := by
  rw [chartGrading_algebraMap, reesGradingToChart_homogeneous]

lemma ringHom_ext_chart {R : Type*} [CommRing R] {φ ψ : Q.Chart h₁ h₂ →+* R}
    (h : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν),
      φ (algebraMap Q.bigradedAlgebra _ (Q.generator hx)) = ψ (algebraMap Q.bigradedAlgebra _ (Q.generator hx))) : φ = ψ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
  exact ringHom_ext_reesAlgebra Q (fun ν x hx => h ν x hx)

def IsHomogeneousOfDegree (i : ℤ) (z : Q.Chart h₁ h₂) : Prop := chartGrading h₁ h₂ z = C z * T i

lemma isHomogeneous_algebraMap_homogeneous {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    IsHomogeneousOfDegree h₁ h₂ (ν.2 : ℤ) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) := by
  exact chartGrading_homogeneous h₁ h₂ hx

lemma isHomogeneous_mul {i j : ℤ} {z z' : Q.Chart h₁ h₂} (hz : IsHomogeneousOfDegree h₁ h₂ i z) (hz' : IsHomogeneousOfDegree h₁ h₂ j z') :
    IsHomogeneousOfDegree h₁ h₂ (i + j) (z * z') := by
  unfold IsHomogeneousOfDegree at *
  rw [map_mul, hz, hz', map_mul, T_add]
  ring

lemma laurent_eval₂_eq_sum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Sˣ) (p : LaurentPolynomial R) :
    eval₂ f x p = ∑ i ∈ p.coeff.support, f (p.coeff i) * ((x ^ i : Sˣ) : S) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_C_mul_T, eval₂_C_mul_T]

lemma eq_sum_coeff_chartGrading (x : Q.Chart h₁ h₂) : x = ∑ i ∈ (chartGrading h₁ h₂ x).coeff.support, (chartGrading h₁ h₂ x).coeff i := by
  have key : (eval₂ (RingHom.id (Q.Chart h₁ h₂)) 1).comp (chartGrading h₁ h₂) = RingHom.id _ :=
    ringHom_ext_chart h₁ h₂ fun ν y hy => by
      rw [RingHom.comp_apply, chartGrading_homogeneous, eval₂_C_mul_T]
      simp
  calc x = ((eval₂ (RingHom.id (Q.Chart h₁ h₂)) 1).comp (chartGrading h₁ h₂)) x := by rw [key]; rfl
    _ = _ := by
      rw [RingHom.comp_apply, laurent_eval₂_eq_sum]
      simp

noncomputable def doubleGrading : LaurentPolynomial (Q.Chart h₁ h₂) →ₐ[Q.Chart h₁ h₂]
    LaurentPolynomial (LaurentPolynomial (Q.Chart h₁ h₂)) :=
  AddMonoidAlgebra.lift (Q.Chart h₁ h₂) (LaurentPolynomial (LaurentPolynomial (Q.Chart h₁ h₂))) ℤ
    { toFun := fun i => C (T (Multiplicative.toAdd i)) * T (Multiplicative.toAdd i)
      map_one' := by simp [T_zero]
      map_mul' := fun a b => by simp only [toAdd_mul, T_add, map_mul]; ring }

lemma doubleGrading_single (i : ℤ) (c : Q.Chart h₁ h₂) :
    doubleGrading h₁ h₂ (AddMonoidAlgebra.single i c) = AddMonoidAlgebra.single i (C c * T i) := by
  simp only [doubleGrading, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.smul_single, T, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

lemma doubleGrading_coeff (p : LaurentPolynomial (Q.Chart h₁ h₂)) (i : ℤ) :
    (doubleGrading h₁ h₂ p).coeff i = C (p.coeff i) * T i := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  rw [Finsupp.sum, map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [doubleGrading_single, AddMonoidAlgebra.coeff_single]
  by_cases hi : i ∈ p.coeff.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Finsupp.single_apply, if_neg hj]) (fun h => absurd hi h),
      Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero (fun j hj => by rw [Finsupp.single_apply, if_neg (by rintro rfl; exact hi hj)]),
      Finsupp.notMem_support_iff.mp hi, map_zero, zero_mul]

set_option maxHeartbeats 850000 in
lemma isHomogeneous_coeff_chartGrading (x : Q.Chart h₁ h₂) (i : ℤ) : IsHomogeneousOfDegree h₁ h₂ i ((chartGrading h₁ h₂ x).coeff i) := by
  have key : (AddMonoidAlgebra.mapRingHom ℤ (chartGrading h₁ h₂)).comp (chartGrading h₁ h₂) =
      (doubleGrading h₁ h₂).toRingHom.comp (chartGrading h₁ h₂) :=
    by
      refine ringHom_ext_chart h₁ h₂ (R := LaurentPolynomial (LaurentPolynomial (Q.Chart h₁ h₂)))
        (φ := (AddMonoidAlgebra.mapRingHom ℤ (chartGrading h₁ h₂)).comp (chartGrading h₁ h₂))
        (ψ := (doubleGrading h₁ h₂).toRingHom.comp (chartGrading h₁ h₂)) ?_
      intro ν y hy
      let z : Q.Chart h₁ h₂ := algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hy)
      have hz := chartGrading_homogeneous h₁ h₂ hy
      have hz' : chartGrading h₁ h₂ z = AddMonoidAlgebra.single (ν.2 : ℤ) z :=
        hz.trans (LaurentPolynomial.single_eq_C_mul_T z (ν.2 : ℤ)).symm
      change AddMonoidAlgebra.mapRingHom ℤ (chartGrading h₁ h₂) (chartGrading h₁ h₂ z) =
        doubleGrading h₁ h₂ (chartGrading h₁ h₂ z)
      rw [hz', AddMonoidAlgebra.mapRingHom_single, doubleGrading_single, hz]
  have h := congrArg (fun p => p.coeff i) (RingHom.congr_fun key x)
  simp only [RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    doubleGrading_coeff] at h
  exact h

end
section

open TensorProduct

lemma fittingIdeal_map_le {B R Ω N : Type u} [CommRing B] [CommRing R] [AddCommGroup Ω] [Module B Ω]
    [AddCommGroup N] [Module R N] (ψ : B →+* R) (f : Ω →+ N)
    (hf : ∀ (b : B) (ω : Ω), f (b • ω) = ψ b • f ω)
    (hspan : Submodule.span R (Set.range f) = ⊤) (D : ℕ) :
    (fittingIdeal B Ω D).map ψ ≤ fittingIdeal R N D := by
  rw [Ideal.map_le_iff_le_comap]
  unfold fittingIdeal
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  rw [Ideal.span_le]
  rintro x ⟨r, c, hr, rfl⟩
  have hm' : Submodule.span R (Set.range fun i => f (m i)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨ω, rfl⟩
    have hω : ω ∈ Submodule.span B (Set.range m) := by rw [hm]; trivial
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hω
    rw [← hb, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.map_det]
  have hrel : ∀ a, ∑ i, ψ (r a i) • f (m i) = 0 := fun a => by
    rw [← map_zero f, ← hr a, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hf _ _).symm
  exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem (fun i => f (m i))
    (Submodule.mem_iSup_of_mem hm' (Ideal.subset_span ⟨fun a i => ψ (r a i), c, hrel, rfl⟩)))

lemma fittingIdeal_eq_bot_of_not_finite {B Ω : Type u} [CommRing B] [AddCommGroup Ω] [Module B Ω]
    (h : ¬ Module.Finite B Ω) (D : ℕ) : fittingIdeal B Ω D = ⊥ := by
  classical
  unfold fittingIdeal
  refine le_bot_iff.mp (iSup_le fun n => iSup_le fun m => iSup_le fun hm => absurd ?_ h)
  exact ⟨⟨Finset.univ.image m, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hm⟩⟩

lemma exists_linear_of_derivation {P B R N : Type u} [CommRing P] [CommRing B] [Algebra P B] [CommRing R]
    [AddCommGroup N] [Module R N] (ψ : B →+* R) (D : B → N) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = ψ x • D y + ψ y • D x) (halg : ∀ p, D (algebraMap P B p) = 0) :
    ∃ f : KaehlerDifferential P B →+ N, (∀ (b : B) ω, f (b • ω) = ψ b • f ω) ∧
      ∀ x, f (KaehlerDifferential.D P B x) = D x := by
  letI : Module B N := Module.compHom N ψ
  letI : Module P N := Module.compHom N (ψ.comp (algebraMap P B))
  haveI : IsScalarTower P B N := ⟨fun p b n => by
    show ψ (p • b) • n = ψ (algebraMap P B p) • ψ b • n
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation P B N := Derivation.mk'
    { toFun := D
      map_add' := hadd
      map_smul' := fun p x => by
        show D (p • x) = ψ (algebraMap P B p) • D x
        rw [Algebra.smul_def, hmul, halg, smul_zero, add_zero] }
    (fun a b => hmul a b)
  refine ⟨(Derivation.liftKaehlerDifferential d).toAddMonoidHom, fun b ω => ?_, fun x => ?_⟩
  · exact (Derivation.liftKaehlerDifferential d).map_smul b ω
  · exact Derivation.liftKaehlerDifferential_comp_D d x

lemma one_tmul_smul {B R Ω : Type u} [CommRing B] [CommRing R] [Algebra B R] [AddCommGroup Ω] [Module B Ω]
    (b : B) (x : Ω) : (1 : R) ⊗ₜ[B] (b • x) = algebraMap B R b • ((1 : R) ⊗ₜ[B] x) := by
  exact (algebraMap_smul_one_tmul b x).symm

lemma span_one_tmul_D_eq_top {P B R : Type u} [CommRing P] [CommRing B] [Algebra P B] [CommRing R] [Algebra B R] :
    Submodule.span R (Set.range fun z : B => (1 : R) ⊗ₜ[B] KaehlerDifferential.D P B z) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  induction y using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul r ω =>
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D P B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    rw [show r ⊗ₜ[B] ω = r • ((1 : R) ⊗ₜ[B] ω) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    refine Submodule.smul_mem _ r ?_
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact Submodule.subset_span ⟨z, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
    | smul b x _ hx => rw [one_tmul_smul]; exact Submodule.smul_mem _ _ hx
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end
section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

open LaurentPolynomial TensorProduct

lemma exists_homogeneous_decomposition (x : Q.Chart h₁ h₂) :
    ∃ (s : Finset ℤ) (a : ℤ → Q.Chart h₁ h₂), x = ∑ i ∈ s, a i ∧ ∀ i, IsHomogeneousOfDegree h₁ h₂ i (a i) := by
  exact ⟨(chartGrading h₁ h₂ x).coeff.support, fun i => (chartGrading h₁ h₂ x).coeff i,
    eq_sum_coeff_chartGrading h₁ h₂ x, fun i => isHomogeneous_coeff_chartGrading h₁ h₂ x i⟩

lemma algebraMap_mem_degree_zero (a : A) : algebraMap A K a ∈ Q.piece 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Q.one_mem_piece

lemma exists_isHomogeneous_algebraMap (a : A) : ∃ i, IsHomogeneousOfDegree h₁ h₂ i (algebraMap A (Q.Chart h₁ h₂) a) := by
  have e : algebraMap A Q.bigradedAlgebra a = Q.generator (algebraMap_mem_degree_zero (Q := Q) a) := Subtype.ext rfl
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), e]
  exact ⟨_, isHomogeneous_algebraMap_homogeneous h₁ h₂ _⟩

lemma isHomogeneous_inverse {i : ℤ} {z z' : Q.Chart h₁ h₂} (hz : IsHomogeneousOfDegree h₁ h₂ i z) (h1 : z * z' = 1) :
    IsHomogeneousOfDegree h₁ h₂ (-i) z' := by
  unfold IsHomogeneousOfDegree at *
  have h1' : chartGrading h₁ h₂ z * chartGrading h₁ h₂ z' = 1 := by rw [← map_mul, h1, map_one]
  rw [hz] at h1'
  have hinv : C z * T i * (C z' * T (-i)) = 1 := by
    rw [show C z * T i * (C z' * T (-i)) = C (z * z') * T (i + -i) by rw [map_mul, T_add]; ring, h1,
      add_neg_cancel, T_zero, map_one, one_mul]
  calc chartGrading h₁ h₂ z' = chartGrading h₁ h₂ z' * (C z * T i * (C z' * T (-i))) := by rw [hinv, mul_one]
    _ = (C z * T i * chartGrading h₁ h₂ z') * (C z' * T (-i)) := by ring
    _ = C z' * T (-i) := by rw [h1', one_mul]

lemma exists_isHomogeneous_homogeneous {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ∃ i, IsHomogeneousOfDegree h₁ h₂ i (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) := by
  exact ⟨_, isHomogeneous_algebraMap_homogeneous h₁ h₂ hx⟩

lemma exists_isHomogeneous_mul {z z' : Q.Chart h₁ h₂} (hz : ∃ i, IsHomogeneousOfDegree h₁ h₂ i z) (hz' : ∃ j, IsHomogeneousOfDegree h₁ h₂ j z') :
    ∃ l, IsHomogeneousOfDegree h₁ h₂ l (z * z') := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hz'
  exact ⟨i + j, isHomogeneous_mul h₁ h₂ hi hj⟩

lemma exists_isHomogeneous_T : ∃ i, IsHomogeneousOfDegree h₁ h₂ i (Q.chartParameter h₁ h₂) := by
  unfold BigradedData.chartParameter
  rw [map_mul]
  obtain ⟨i, hi⟩ := exists_isHomogeneous_mul h₁ h₂ (exists_isHomogeneous_homogeneous h₁ h₂ h₁)
    (exists_isHomogeneous_homogeneous h₁ h₂ h₂)
  rw [← map_mul] at hi
  exact exists_isHomogeneous_mul h₁ h₂ (exists_isHomogeneous_mul h₁ h₂ (exists_isHomogeneous_homogeneous h₁ h₂ _)
    (exists_isHomogeneous_homogeneous h₁ h₂ h₁)) ⟨-i, isHomogeneous_inverse h₁ h₂ hi (IsLocalization.Away.mul_invSelf _)⟩

noncomputable def twistedExtension {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N] (w : Rˣ)
    (δ : Q.Chart h₁ h₂ →+ N) : LaurentPolynomial (Q.Chart h₁ h₂) →+ N where
  toFun p := p.coeff.sum fun i c => ((w ^ i : Rˣ) : R) • δ c
  map_zero' := by simp only [AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => by rw [map_add, smul_add])

lemma twistedExtension_C_mul_T {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N] (w : Rˣ)
    (δ : Q.Chart h₁ h₂ →+ N) (z : Q.Chart h₁ h₂) (i : ℤ) :
    twistedExtension h₁ h₂ w δ (C z * T i) = ((w ^ i : Rˣ) : R) • δ z := by
  show (C z * T i).coeff.sum (fun j c => ((w ^ j : Rˣ) : R) • δ c) = _
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [map_zero, smul_zero])]

variable (k : Type u) [Field k] [Algebra k A]

lemma algebraMap_constant (c : k) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
    algebraMap (Polynomial k) (Q.Chart h₁ h₂) (Polynomial.C c) = algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  show Polynomial.aeval (Q.chartParameter h₁ h₂) (Polynomial.C c) = _
  rw [Polynomial.aeval_C]
  rfl

lemma derivation_twist {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N] (φ : Q.Chart h₁ h₂ →+* R) (w : Rˣ)
    (δ : Q.Chart h₁ h₂ →+ N) (hδT : δ (Q.chartParameter h₁ h₂) = 0)
    (hδk : ∀ c : k, δ (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) = 0)
    (hδmul : ∀ z z', δ (z * z') = φ z • δ z' + φ z' • δ z) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
    ∃ f : KaehlerDifferential (Polynomial k) (Q.Chart h₁ h₂) →+ N,
      (∀ (b : Q.Chart h₁ h₂) ω, f (b • ω) = ((eval₂ φ w).comp (chartGrading h₁ h₂)) b • f ω) ∧
      ∀ z, δ z ∈ Submodule.span R (Set.range f) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  set ψ := (eval₂ φ w).comp (chartGrading h₁ h₂) with hψ
  let D : Q.Chart h₁ h₂ →+ N := (twistedExtension h₁ h₂ w δ).comp (chartGrading h₁ h₂).toAddMonoidHom
  have hDh : ∀ {i : ℤ} {z : Q.Chart h₁ h₂}, IsHomogeneousOfDegree h₁ h₂ i z → D z = ((w ^ i : Rˣ) : R) • δ z := by
    intro i z hz
    show twistedExtension h₁ h₂ w δ (chartGrading h₁ h₂ z) = _
    rw [hz, twistedExtension_C_mul_T]
  have hψh : ∀ {i : ℤ} {z : Q.Chart h₁ h₂}, IsHomogeneousOfDegree h₁ h₂ i z → ψ z = φ z * ((w ^ i : Rˣ) : R) := by
    intro i z hz
    rw [hψ, RingHom.comp_apply, hz, eval₂_C_mul_T]
  have hLh : ∀ {i j : ℤ} {z z' : Q.Chart h₁ h₂}, IsHomogeneousOfDegree h₁ h₂ i z → IsHomogeneousOfDegree h₁ h₂ j z' →
      D (z * z') = ψ z • D z' + ψ z' • D z := by
    intro i j z z' hz hz'
    rw [hDh (isHomogeneous_mul h₁ h₂ hz hz'), hDh hz, hDh hz', hψh hz, hψh hz', hδmul, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, zpow_add, Units.val_mul]
    congr 2 <;> ring
  have hL : ∀ z z' : Q.Chart h₁ h₂, D (z * z') = ψ z • D z' + ψ z' • D z := by
    intro z z'
    obtain ⟨s, a, rfl, ha⟩ := exists_homogeneous_decomposition h₁ h₂ z
    obtain ⟨s', b, rfl, hb⟩ := exists_homogeneous_decomposition h₁ h₂ z'
    rw [Finset.sum_mul_sum]
    simp only [RingHom.map_finsetSum, map_sum D]
    rw [Finset.sum_smul_sum, Finset.sum_smul_sum, Finset.sum_comm (s := s'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hLh (ha i) (hb j)
  have hDt : D (Q.chartParameter h₁ h₂) = 0 := by
    obtain ⟨i, hi⟩ := exists_isHomogeneous_T h₁ h₂
    rw [hDh hi, hδT, smul_zero]
  have hDk : ∀ c : k, D (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) = 0 := by
    intro c
    obtain ⟨i, hi⟩ := exists_isHomogeneous_algebraMap h₁ h₂ (algebraMap k A c)
    rw [hDh hi, hδk, smul_zero]
  have hX : algebraMap (Polynomial k) (Q.Chart h₁ h₂) Polynomial.X = Q.chartParameter h₁ h₂ := Polynomial.aeval_X _
  have halg : ∀ p : Polynomial k, D (algebraMap (Polynomial k) (Q.Chart h₁ h₂) p) = 0 := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      have e : algebraMap (Polynomial k) (Q.Chart h₁ h₂) (Polynomial.C c) =
          algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c) := by
        show Polynomial.aeval _ _ = _
        rw [Polynomial.aeval_C]
        rfl
      rw [e]
      exact hDk c
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n c ih => rw [pow_succ, ← mul_assoc, map_mul, hL, ih, smul_zero, add_zero, hX, hDt, smul_zero]
  obtain ⟨f, hf1, hf2⟩ := exists_linear_of_derivation ψ D (fun x y => map_add D x y) hL halg
  refine ⟨f, hf1, fun z => ?_⟩
  obtain ⟨s, a, rfl, ha⟩ := exists_homogeneous_decomposition h₁ h₂ z
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : δ (a i) = ((w ^ (-i) : Rˣ) : R) • f (KaehlerDifferential.D (Polynomial k) (Q.Chart h₁ h₂) (a i)) := by
    rw [hf2, hDh (ha i), smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

set_option maxHeartbeats 1600000 in
lemma fittingIdeal_map_twist_le {R : Type u} [CommRing R] (φ : Q.Chart h₁ h₂ →+* R) (w : Rˣ) (D : ℕ) :
    (chartFittingIdeal k Q h₁ h₂ D).map ((eval₂ φ w).comp (chartGrading h₁ h₂)) ≤ (chartFittingIdeal k Q h₁ h₂ D).map φ := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  show (fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential (Polynomial k) (Q.Chart h₁ h₂)) D).map _ ≤
    (fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential (Polynomial k) (Q.Chart h₁ h₂)) D).map φ
  by_cases hfin : Module.Finite (Q.Chart h₁ h₂) (KaehlerDifferential (Polynomial k) (Q.Chart h₁ h₂))
  swap
  · rw [fittingIdeal_eq_bot_of_not_finite hfin, Ideal.map_bot]
    exact bot_le
  letI : Algebra (Q.Chart h₁ h₂) R := φ.toAlgebra
  have hbc := (fittingIdeal_baseChange : FittingIdealBaseChange.{u}) (Q.Chart h₁ h₂) R
    (KaehlerDifferential (Polynomial k) (Q.Chart h₁ h₂)) D hfin
  refine le_trans ?_ hbc.le
  let δ : Q.Chart h₁ h₂ →+ TensorProduct (Q.Chart h₁ h₂) R (KaehlerDifferential (Polynomial k) (Q.Chart h₁ h₂)) :=
    AddMonoidHom.mk' (fun z => (1 : R) ⊗ₜ[Q.Chart h₁ h₂] KaehlerDifferential.D (Polynomial k) (Q.Chart h₁ h₂) z)
      (fun a b => by rw [map_add, TensorProduct.tmul_add])
  have hδ0 : ∀ p : Polynomial k, δ (algebraMap (Polynomial k) (Q.Chart h₁ h₂) p) = 0 := fun p => by
    show (1 : R) ⊗ₜ[Q.Chart h₁ h₂] KaehlerDifferential.D (Polynomial k) (Q.Chart h₁ h₂) _ = 0
    rw [Derivation.map_algebraMap, TensorProduct.tmul_zero]
  obtain ⟨f, hf, hspan⟩ := derivation_twist h₁ h₂ k φ w δ
    (by rw [← Polynomial.aeval_X (R := k) (Q.chartParameter h₁ h₂)]; exact hδ0 Polynomial.X)
    (fun c => by
      have e : algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c) = algebraMap (Polynomial k) (Q.Chart h₁ h₂) (Polynomial.C c) := by
        show _ = Polynomial.aeval _ _
        rw [Polynomial.aeval_C]
        rfl
      rw [e]
      exact hδ0 _)
    (fun z z' => by
      show (1 : R) ⊗ₜ[Q.Chart h₁ h₂] KaehlerDifferential.D (Polynomial k) (Q.Chart h₁ h₂) (z * z') =
        φ z • ((1 : R) ⊗ₜ[Q.Chart h₁ h₂] KaehlerDifferential.D (Polynomial k) (Q.Chart h₁ h₂) z') +
          φ z' • ((1 : R) ⊗ₜ[Q.Chart h₁ h₂] KaehlerDifferential.D (Polynomial k) (Q.Chart h₁ h₂) z)
      rw [Derivation.leibniz, TensorProduct.tmul_add, one_tmul_smul, one_tmul_smul]
      rfl)
  refine fittingIdeal_map_le _ f hf ?_ D
  rw [eq_top_iff, ← span_one_tmul_D_eq_top (P := Polynomial k) (B := Q.Chart h₁ h₂) (R := R), Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  exact hspan z

end
section

open LaurentPolynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K}

lemma sSup_norm_map {κ : Type u} [Field κ] {B : Type u} [CommRing B] (φ : B →+* HahnRing κ) (I : Ideal B) :
    sSup ((fun f => hahnNorm (φ f)) '' (I : Set B)) = sSup (hahnNorm '' ((I.map φ : Ideal (HahnRing κ)) : Set (HahnRing κ))) := by
  have hle : ∀ x : HahnRing κ, hahnNorm x ≤ 1 := HahnNorm.hahnNorm_le_one
  have hbdd1 : BddAbove ((fun f => hahnNorm (φ f)) '' (I : Set B)) := ⟨1, by rintro _ ⟨f, _, rfl⟩; exact hle _⟩
  have hbdd2 : BddAbove (hahnNorm '' ((I.map φ : Ideal (HahnRing κ)) : Set (HahnRing κ))) :=
    ⟨1, by rintro _ ⟨f, _, rfl⟩; exact hle _⟩
  have hne1 : ((fun f => hahnNorm (φ f)) '' (I : Set B)).Nonempty := ⟨_, 0, I.zero_mem, rfl⟩
  apply le_antisymm
  · apply csSup_le_csSup hbdd2 hne1
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨φ f, Ideal.mem_map_of_mem φ hf, rfl⟩
  · refine csSup_le ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have h0 : 0 ≤ sSup ((fun f => hahnNorm (φ f)) '' (I : Set B)) :=
      le_csSup_of_le hbdd1 ⟨0, I.zero_mem, rfl⟩ (HahnNorm.hahnNorm_nonneg _)
    have hy' : y ∈ Ideal.span (φ '' (I : Set B)) := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact le_csSup hbdd1 ⟨f, hf, rfl⟩
    | zero => rw [HahnNorm.hahnNorm_zero]; exact h0
    | add x y _ _ hx hy => exact (HahnNorm.hahnNorm_add_le_max x y).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, HahnNorm.hahnNorm_mul]
      exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (hle a)).trans hx

noncomputable def twistEval {Λ : Type u} [CommRing Λ] (P : Q.bigradedAlgebra →+* Λ) (w : Λ) : Q.bigradedAlgebra →+* Λ :=
  (Polynomial.eval₂RingHom P w).comp (secondGrading Q)

lemma twistEval_homogeneous {Λ : Type u} [CommRing Λ] (P : Q.bigradedAlgebra →+* Λ) (w : Λ) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    twistEval P w (Q.generator hx) = P (Q.generator hx) * w ^ ν.2 := by
  rw [twistEval, RingHom.comp_apply, secondGrading_homogeneous, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

lemma toChart_algebraMap {Λ : Type u} [CommRing Λ] (P : Q.FibrePoint Λ) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (s : Q.bigradedAlgebra) :
    P.toChart h₁ h₂ hu (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) = P.eval s := by
  unfold BigradedData.FibrePoint.toChart
  rw [IsLocalization.Away.lift_eq]

lemma units_zpow_natCast {R : Type u} [CommRing R] (w : Rˣ) (j : ℕ) : ((w ^ (j : ℤ) : Rˣ) : R) = (w : R) ^ j := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem fittingValueAtArc_twist_eq : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueInvariantUnderTwist.{u} := by
  unfold FittingValueInvariantUnderTwist
  intro k _ A K _ _ _ _ Q κ _ _ P t u hP _
  let Pg : Q.FibrePoint (HahnRing κ) :=
    { eval := twistEval P.eval ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ)
      eval_spec := by
        obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
        refine ⟨n, n', m₁, m₂, h₁, h₂, ?_⟩
        rw [twistEval_homogeneous, twistEval_homogeneous, mul_mul_mul_comm]
        exact hu.mul (((Units.isUnit _).pow _).mul ((Units.isUnit _).pow _)) }
  have hPg : ∀ s, Pg.eval s = twistEval P.eval ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) s := fun _ => rfl
  refine ⟨Pg, ?_, ?_, ?_, ?_⟩
  · intro n n' m h
    rw [hPg, hPg, twistEval_homogeneous, twistEval_homogeneous, hP n n' m h]
    dsimp only
    have hu1 : (u : HahnRing κ) * ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) = 1 := Units.mul_inv u
    rw [pow_succ]
    linear_combination (-(t * P.eval (Q.generator h) * ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) ^ n')) * hu1
  · intro a
    have e : algebraMap A Q.bigradedAlgebra a = Q.generator (algebraMap_mem_degree_zero (Q := Q) a) := Subtype.ext rfl
    rw [hPg, e, twistEval_homogeneous]
    simp
  · intro ν x hx
    rw [hPg, twistEval_homogeneous, mul_comm]
  · intro D n n' a₁ a₂ h₁ h₂ hu hu'
    have hPg' : Pg.toChart h₁ h₂ hu' = (eval₂ (P.toChart h₁ h₂ hu) u⁻¹).comp (chartGrading h₁ h₂) :=
      ringHom_ext_chart h₁ h₂ fun ν x hx => by
        rw [RingHom.comp_apply, chartGrading_homogeneous, eval₂_C_mul_T, toChart_algebraMap, toChart_algebraMap,
          units_zpow_natCast, hPg, twistEval_homogeneous]
    have hP' : P.toChart h₁ h₂ hu = (eval₂ (Pg.toChart h₁ h₂ hu') u).comp (chartGrading h₁ h₂) :=
      ringHom_ext_chart h₁ h₂ fun ν x hx => by
        rw [RingHom.comp_apply, chartGrading_homogeneous, eval₂_C_mul_T, toChart_algebraMap, toChart_algebraMap,
          units_zpow_natCast, hPg, twistEval_homogeneous, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    have heq : (chartFittingIdeal k Q h₁ h₂ D).map (Pg.toChart h₁ h₂ hu') =
        (chartFittingIdeal k Q h₁ h₂ D).map (P.toChart h₁ h₂ hu) := by
      apply le_antisymm
      · rw [hPg']
        exact fittingIdeal_map_twist_le h₁ h₂ k _ _ D
      · conv_lhs => rw [hP']
        exact fittingIdeal_map_twist_le h₁ h₂ k _ _ D
    unfold fittingValueAtArc
    rw [sSup_norm_map, sSup_norm_map, heq]

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.GradingTwist

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem fittingValueAtArc_eq_of_twist : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueInvariantUnderTwist.{u} := by
  exact GradingTwist.fittingValueAtArc_twist_eq

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

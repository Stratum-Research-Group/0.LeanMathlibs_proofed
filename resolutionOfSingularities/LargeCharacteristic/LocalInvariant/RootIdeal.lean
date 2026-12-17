import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Foundations.PowerSeriesRing

noncomputable section

namespace LargeCharacteristic

open IsLocalRing Polynomial

namespace LocalInvariant

variable {σ κ : Type*} [Fintype σ] [Field κ]

abbrev rootIdealField (σ κ : Type*) [Fintype σ] [Field κ] : Type _ :=
  AlgebraicClosure (FractionRing (MvPowerSeries σ κ))

def rootIdealBase (C : Centre σ κ) : RealValuation (FractionRing (MvPowerSeries σ κ)) :=
  C.exists_realValuation_fractionRing.choose

theorem rootIdealBase_spec (C : Centre σ κ) (h : MvPowerSeries σ κ) (a : ℝ) :
    ((a : WithTop ℝ) ≤ rootIdealBase C (algebraMap _ (FractionRing (MvPowerSeries σ κ)) h) ↔
      h ∈ C.ideal a) :=
  C.exists_realValuation_fractionRing.choose_spec h a

def rootIdealValuation (C : Centre σ κ) : RealValuation (rootIdealField σ κ) :=
  (RealValuation.exists_extension (E := rootIdealField σ κ) (rootIdealBase C)).choose

theorem rootIdealValuation_extends (C : Centre σ κ) (x : FractionRing (MvPowerSeries σ κ)) :
    rootIdealValuation C (algebraMap _ (rootIdealField σ κ) x) = rootIdealBase C x :=
  (RealValuation.exists_extension (E := rootIdealField σ κ) (rootIdealBase C)).choose_spec x

theorem rootIdealValuation_algebraMap (C : Centre σ κ) (h : MvPowerSeries σ κ) (a : ℝ) :
    ((a : WithTop ℝ) ≤
        rootIdealValuation C (algebraMap (MvPowerSeries σ κ) (rootIdealField σ κ) h) ↔
      h ∈ C.ideal a) := by
  rw [IsScalarTower.algebraMap_apply (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ))
    (rootIdealField σ κ), rootIdealValuation_extends]
  exact rootIdealBase_spec C h a

theorem rootIdealValuation_algebraMap_nonneg (C : Centre σ κ) (h : MvPowerSeries σ κ) :
    0 ≤ rootIdealValuation C (algebraMap (MvPowerSeries σ κ) (rootIdealField σ κ) h) := by
  have h0 := (rootIdealValuation_algebraMap C h 0).2 (by rw [C.ideal_of_nonpos le_rfl]; trivial)
  simpa using h0

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem rootIdeal_nonneg {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (C : Centre σ (ResidueField D)) (g : D →+* rootIdealField σ (ResidueField D))
    (hg : g.comp φ = algebraMap _ _) (d : D) : 0 ≤ rootIdealValuation C (g d) := by
  letI := φ.toAlgebra
  haveI : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  let g' : D →ₐ[MvPowerSeries σ (ResidueField D)] rootIdealField σ (ResidueField D) :=
    { g with commutes' := fun r => DFunLike.congr_fun hg r }
  have hint : IsIntegral (MvPowerSeries σ (ResidueField D)) (g d) :=
    (Algebra.IsIntegral.isIntegral d).map g'
  exact RealValuation.nonneg_of_isIntegral (rootIdealValuation C)
    (rootIdealValuation_algebraMap_nonneg C) hint

def rootIdeal {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (C : Centre σ (ResidueField D)) (a : ℝ) : Ideal D where
  carrier := {d | ∀ g : D →+* rootIdealField σ (ResidueField D), g.comp φ = algebraMap _ _ →
    ((a : ℝ) : WithTop ℝ) ≤ rootIdealValuation C (g d)}
  add_mem' := fun {d e} hd he g hg => by
    rw [map_add]
    exact le_trans (le_min (hd g hg) (he g hg)) ((rootIdealValuation C).map_add _ _)
  zero_mem' := fun g _ => by simp
  smul_mem' := fun r {d} hd g hg => by
    rw [smul_eq_mul, map_mul, (rootIdealValuation C).map_mul]
    calc ((a : ℝ) : WithTop ℝ) = 0 + ((a : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add (rootIdeal_nonneg hφ C g hg r) (hd g hg)

variable {φ : MvPowerSeries σ (ResidueField D) →+* D}

theorem rootIdeal_mem_iff (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) (a : ℝ)
    (d : D) : d ∈ rootIdeal hφ C a ↔
      ∀ g : D →+* rootIdealField σ (ResidueField D), g.comp φ = algebraMap _ _ →
        ((a : ℝ) : WithTop ℝ) ≤ rootIdealValuation C (g d) :=
  Iff.rfl

theorem rootIdeal_antitone (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) :
    Antitone (rootIdeal hφ C) := fun _ _ hab _ hd g hg =>
  le_trans (WithTop.coe_le_coe.2 hab) (hd g hg)

theorem rootIdeal_mul_le (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) (a b : ℝ) :
    rootIdeal hφ C a * rootIdeal hφ C b ≤ rootIdeal hφ C (a + b) := by
  rw [Ideal.mul_le]
  intro d hd e he g hg
  rw [map_mul, (rootIdealValuation C).map_mul, WithTop.coe_add]
  exact add_le_add (hd g hg) (he g hg)

theorem rootIdeal_of_nonpos (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) {a : ℝ}
    (ha : a ≤ 0) : rootIdeal hφ C a = ⊤ := by
  rw [eq_top_iff]
  intro d _ g hg
  exact le_trans (by exact_mod_cast ha) (rootIdeal_nonneg hφ C g hg d)

theorem rootIdeal_rank_eq :
    letI := φ.toAlgebra
    genericRank (MvPowerSeries σ (ResidueField D)) D = projectionRank D φ :=
  rfl

theorem rootIdeal_exists_point (hφ : IsProjection D φ) (hρ : 0 < projectionRank D φ) :
    ∃ g : D →+* rootIdealField σ (ResidueField D), g.comp φ = algebraMap _ _ := by
  classical
  letI := φ.toAlgebra
  haveI : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  obtain ⟨S, m, -, -, hsum, -⟩ :=
    genericCharpoly_eq_prod_geometricPoint (R := MvPowerSeries σ (ResidueField D)) (E := D)
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty, rootIdeal_rank_eq] at hsum
    omega
  obtain ⟨g, -⟩ := hne
  exact ⟨g, RingHom.ext fun r => g.commutes r⟩

theorem rootIdeal_map_mem_iff (hφ : IsProjection D φ) (hρ : 0 < projectionRank D φ)
    (C : Centre σ (ResidueField D)) (h : MvPowerSeries σ (ResidueField D)) (a : ℝ) :
    φ h ∈ rootIdeal hφ C a ↔ h ∈ C.ideal a := by
  constructor
  · intro hh
    obtain ⟨g, hg⟩ := rootIdeal_exists_point hφ hρ
    have h1 := hh g hg
    rwa [show g (φ h) = algebraMap _ _ h from DFunLike.congr_fun hg h,
      rootIdealValuation_algebraMap] at h1
  · intro hh g hg
    rw [show g (φ h) = algebraMap _ _ h from DFunLike.congr_fun hg h,
      rootIdealValuation_algebraMap]
    exact hh

theorem rootIdeal_map_le (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) (a : ℝ) :
    (C.ideal a).map φ ≤ rootIdeal hφ C a := by
  rw [Ideal.map_le_iff_le_comap]
  intro h hh g hg
  rw [show g (φ h) = algebraMap _ _ h from DFunLike.congr_fun hg h,
    rootIdealValuation_algebraMap]
  exact hh

theorem rootIdeal_sub_mem_iff (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) {x : D}
    {P : (MvPowerSeries σ (ResidueField D))[X]} (hPm : P.Monic)
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
      projectionCharpoly D φ x)
    (c : MvPowerSeries σ (ResidueField D)) (a : ℝ) :
    x - φ c ∈ rootIdeal hφ C a ↔
      ∀ l ≤ P.natDegree, (taylor c P).coeff (P.natDegree - l) ∈ C.ideal (l * a) := by
  classical
  letI := φ.toAlgebra
  haveI hfin : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  have hχ : projectionCharpoly D φ x = genericCharpoly (MvPowerSeries σ (ResidueField D)) D x := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  obtain ⟨S, m, hS, hm, -, hprod⟩ :=
    genericCharpoly_eq_prod_geometricPoint (R := MvPowerSeries σ (ResidueField D)) (E := D)
  set c' : rootIdealField σ (ResidueField D) := algebraMap _ _ c with hc'
  have hQm : ((taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D))))).Monic := by
    rw [taylor_apply]
    exact (hPm.comp (monic_X_add_C c) (by rw [natDegree_X_add_C]; exact one_ne_zero)).map _
  have hQdeg : ((taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D))))).natDegree
      = P.natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _), natDegree_taylor]
  have hQprod : ((taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D))))).map
      (algebraMap _ (rootIdealField σ (ResidueField D))) =
        ∏ g ∈ S, (X - Polynomial.C (g x - c')) ^ m g := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, taylor_apply, Polynomial.map_comp,
      IsScalarTower.algebraMap_eq (MvPowerSeries σ (ResidueField D))
        (FractionRing (MvPowerSeries σ (ResidueField D))) (rootIdealField σ (ResidueField D)),
      ← Polynomial.map_map, hP, hχ, hprod x, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [pow_comp, sub_comp, X_comp, C_comp]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply, ← hc']
    rw [map_sub]
    ring
  have hsplit : (((taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D))))).map
      (algebraMap _ (rootIdealField σ (ResidueField D)))).Splits := by
    rw [hQprod]
    exact Splits.prod fun g _ => (Splits.X_sub_C _).pow _
  have hroots : ∀ θ, θ ∈ (((taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D))))).map
      (algebraMap _ (rootIdealField σ (ResidueField D)))).roots ↔
        ∃ g : GeometricPoint (MvPowerSeries σ (ResidueField D)) D, θ = g x - c' := by
    intro θ
    rw [hQprod, mem_roots (Monic.ne_zero (by
      rw [← hQprod]; exact hQm.map _)), IsRoot, eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨g, -, hg⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hg
      exact ⟨g, sub_eq_zero.mp (pow_eq_zero_iff'.mp hg).1⟩
    · rintro ⟨g, rfl⟩
      refine ⟨g, hS g, ?_⟩
      rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by have := hm g (hS g); omega)]
  have hNewton := weakNewton_roots_ge_iff (rootIdealBase C) (rootIdealValuation C)
    (rootIdealValuation_extends C) hQm hsplit a
  rw [hQdeg] at hNewton
  have hrhs : (∀ l ≤ P.natDegree, (((l : ℝ) * a : ℝ) : WithTop ℝ) ≤ rootIdealBase C
      (((taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D))))).coeff
        (P.natDegree - l))) ↔
      ∀ l ≤ P.natDegree, (taylor c P).coeff (P.natDegree - l) ∈ C.ideal (l * a) := by
    refine forall₂_congr fun l _ => ?_
    rw [coeff_map]
    exact rootIdealBase_spec C _ _
  rw [← hrhs, ← hNewton]
  constructor
  · intro h θ hθ
    obtain ⟨g, rfl⟩ := (hroots θ).1 hθ
    have h1 := h g (RingHom.ext fun r => g.commutes r)
    rwa [map_sub, show (g : D →+* rootIdealField σ (ResidueField D)) (φ c) = c' from g.commutes c]
      at h1
  · intro h g hg
    let g' : GeometricPoint (MvPowerSeries σ (ResidueField D)) D :=
      { g with commutes' := fun r => DFunLike.congr_fun hg r }
    have h1 := h _ ((hroots _).2 ⟨g', rfl⟩)
    rw [map_sub, show g (φ c) = c' from DFunLike.congr_fun hg c]
    exact h1

theorem rootIdeal_exists_charpoly (hφ : IsProjection D φ) (d : D) :
    ∃ P : (MvPowerSeries σ (ResidueField D))[X], P.Monic ∧
      P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
        projectionCharpoly D φ d := by
  obtain ⟨f, hf⟩ := exists_isCharacteristicSystem hφ (fun _ : Unit => d)
  exact ⟨f.f (), f.monic (), hf.map_eq ()⟩

theorem rootIdeal_mem_iff_coeff (hφ : IsProjection D φ) (C : Centre σ (ResidueField D)) {d : D}
    {P : (MvPowerSeries σ (ResidueField D))[X]} (hPm : P.Monic)
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
      projectionCharpoly D φ d) (a : ℝ) :
    d ∈ rootIdeal hφ C a ↔ ∀ l ≤ P.natDegree, P.coeff (P.natDegree - l) ∈ C.ideal (l * a) := by
  have h := rootIdeal_sub_mem_iff hφ C hPm hP 0 a
  rwa [map_zero, sub_zero, taylor_zero] at h

theorem rootIdeal_congr (hφ : IsProjection D φ) {C C' : Centre σ (ResidueField D)}
    (h : ∀ a, C.ideal a = C'.ideal a) (a : ℝ) : rootIdeal hφ C a = rootIdeal hφ C' a := by
  ext d
  obtain ⟨P, hPm, hP⟩ := rootIdeal_exists_charpoly hφ d
  rw [rootIdeal_mem_iff_coeff hφ C hPm hP, rootIdeal_mem_iff_coeff hφ C' hPm hP]
  simp only [h]

theorem rootIdeal_admissible_iff (hφ : IsProjection D φ) {ι : Type*} {x : ι → D}
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    (c : ι → MvPowerSeries σ (ResidueField D)) (C : Centre σ (ResidueField D)) :
    f.Admissible c C ↔ (∀ s, C.w s ≤ 1) ∧ ∀ i, x i - φ (c i) ∈ rootIdeal hφ C 1 := by
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [rootIdeal_sub_mem_iff hφ C (f.monic i) (hf.map_eq i) (c i) 1, f.natDegree_eq i]
  constructor
  · intro h l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [C.ideal_of_nonpos (by simp)]
      exact Submodule.mem_top
    · simpa using h l hl0 hl
  · intro h l hl1 hl
    simpa using h l hl

theorem rootIdeal_exists_sub_mem {ι : Type*} {x : ι → D}
    (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    (c : ι → MvPowerSeries σ (ResidueField D)) (d : D) :
    ∃ h, d - φ h ∈ Ideal.span (Set.range fun i => x i - φ (c i)) := by
  obtain ⟨P, rfl⟩ := hx d
  induction P using MvPolynomial.induction_on with
  | C v => exact ⟨v, by simp⟩
  | add p q hp hq =>
    obtain ⟨h1, h1m⟩ := hp
    obtain ⟨h2, h2m⟩ := hq
    refine ⟨h1 + h2, ?_⟩
    have : MvPolynomial.eval₂Hom φ x (p + q) - φ (h1 + h2) =
        (MvPolynomial.eval₂Hom φ x p - φ h1) + (MvPolynomial.eval₂Hom φ x q - φ h2) := by
      rw [map_add, map_add]; ring
    rw [this]
    exact Ideal.add_mem _ h1m h2m
  | mul_X p i hp =>
    obtain ⟨h1, h1m⟩ := hp
    refine ⟨h1 * c i, ?_⟩
    have : MvPolynomial.eval₂Hom φ x (p * MvPolynomial.X i) - φ (h1 * c i) =
        (MvPolynomial.eval₂Hom φ x p - φ h1) * x i + φ h1 * (x i - φ (c i)) := by
      rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1m)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

theorem rootIdeal_eq_sup (hφ : IsProjection D φ) {ι : Type*} {x : ι → D}
    (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) {a : ℝ} (ha : a ≤ 1) :
    rootIdeal hφ C a = Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ (C.ideal a).map φ := by
  have hρ : 0 < projectionRank D φ := hf.deg_eq ▸ f.deg_pos
  have hJ : Ideal.span (Set.range fun i => x i - φ (c i)) ≤ rootIdeal hφ C a := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact rootIdeal_antitone hφ C ha (((rootIdeal_admissible_iff hφ hf c C).1 h).2 i)
  refine le_antisymm (fun d hd => ?_) (sup_le hJ (rootIdeal_map_le hφ C a))
  obtain ⟨v, hv⟩ := rootIdeal_exists_sub_mem hx c d
  have hφv : φ v ∈ rootIdeal hφ C a := by
    have : φ v = d - (d - φ v) := by ring
    rw [this]
    exact Ideal.sub_mem _ hd (hJ hv)
  have hvI := (rootIdeal_map_mem_iff hφ hρ C v a).1 hφv
  have : d = (d - φ v) + φ v := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hv) (Ideal.mem_sup_right (Ideal.mem_map_of_mem φ hvI))

end LocalInvariant

end LargeCharacteristic

end

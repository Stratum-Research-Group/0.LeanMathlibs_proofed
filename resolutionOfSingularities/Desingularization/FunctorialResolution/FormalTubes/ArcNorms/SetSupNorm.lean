import Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.UniqueLift
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ArcNorms

open HahnNorm ArcApproximation MvPolynomial

section

variable {κ : Type u} [Field κ] {X : Type u}

noncomputable def setSupNorm (f : X → HahnRing κ) (S : Set X) : ℝ := sSup ((fun a => hahnNorm (f a)) '' S)

lemma setSupNorm_nonneg (f : X → HahnRing κ) (S : Set X) : 0 ≤ setSupNorm f S := by
  unfold setSupNorm
  apply Real.sSup_nonneg
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_nonneg _

lemma hahnNorm_le_setSupNorm {f : X → HahnRing κ} {S : Set X} {a : X} (ha : a ∈ S) : hahnNorm (f a) ≤ setSupNorm f S := by
  unfold setSupNorm
  refine le_csSup ⟨1, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨b, -, rfl⟩
  exact hahnNorm_le_one _

lemma setSupNorm_le {f : X → HahnRing κ} {S : Set X} {r : ℝ} (h : ∀ a ∈ S, hahnNorm (f a) ≤ r) (hr : 0 ≤ r) : setSupNorm f S ≤ r := by
  unfold setSupNorm
  apply Real.sSup_le _ hr
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

lemma setSupNorm_mono (f : X → HahnRing κ) {S T : Set X} (hST : S ⊆ T) : setSupNorm f S ≤ setSupNorm f T := by
  exact setSupNorm_le (fun a ha => hahnNorm_le_setSupNorm (hST ha)) (setSupNorm_nonneg f T)

lemma setSupNorm_singleton (f : X → HahnRing κ) (x : X) : setSupNorm f {x} = hahnNorm (f x) := by
  unfold setSupNorm
  rw [Set.image_singleton, csSup_singleton]

lemma hahnNorm_sum_le {ι : Type*} (s : Finset ι) (g : ι → HahnRing κ) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, hahnNorm (g i) ≤ r) :
    hahnNorm (∑ i ∈ s, g i) ≤ r := by
  refine Finset.sum_induction g (fun z => hahnNorm z ≤ r)
    (fun a b ha hb => (hahnNorm_add_le_max a b).trans (max_le ha hb)) ?_ h
  show hahnNorm 0 ≤ r
  rw [hahnNorm_zero]
  exact hr

lemma hahnNorm_le_of_forall_pow {t : HahnRing κ} (ht1 : hahnNorm t < 1) {x : HahnRing κ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ m : ℕ, hahnNorm x ≤ max r (hahnNorm t ^ m)) : hahnNorm x ≤ r := by
  refine le_of_not_gt fun hx => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (hr.trans_lt hx) ht1
  exact absurd (h m) (not_le.mpr (max_lt hx hm))

end

section

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ] {A : Type u} [CommRing A] [Algebra k A]

lemma hahnNorm_le_of_mem_span (y : A →ₐ[k] HahnRing κ) {S : Set A} {r : ℝ} (hr : 0 ≤ r) (h : ∀ a ∈ S, hahnNorm (y a) ≤ r) :
    ∀ x ∈ Ideal.span S, hahnNorm (y x) ≤ r := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rw [map_zero, hahnNorm_zero]; exact hr
  | add a b _ _ ha hb => rw [map_add]; exact (hahnNorm_add_le_max _ _).trans (max_le ha hb)
  | smul c a _ ha =>
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    calc hahnNorm (y c) * hahnNorm (y a) ≤ 1 * r :=
          mul_le_mul (hahnNorm_le_one _) ha (hahnNorm_nonneg _) zero_le_one
      _ = r := one_mul r

lemma hahnNorm_lt_of_mem_span (y : A →ₐ[k] HahnRing κ) {S : Set A} {r : ℝ} (hr : 0 < r) (h : ∀ a ∈ S, hahnNorm (y a) < r) :
    ∀ x ∈ Ideal.span S, hahnNorm (y x) < r := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rw [map_zero, hahnNorm_zero]; exact hr
  | add a b _ _ ha hb => rw [map_add]; exact (hahnNorm_add_le_max _ _).trans_lt (max_lt ha hb)
  | smul c a _ ha =>
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    calc hahnNorm (y c) * hahnNorm (y a) ≤ 1 * hahnNorm (y a) :=
          mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
      _ < r := by rw [one_mul]; exact ha

lemma setSupNorm_span (y : A →ₐ[k] HahnRing κ) (S : Set A) : setSupNorm y (Ideal.span S : Set A) = setSupNorm y S := by
  apply le_antisymm
  · exact setSupNorm_le (hahnNorm_le_of_mem_span y (setSupNorm_nonneg _ _) fun a ha => hahnNorm_le_setSupNorm ha)
      (setSupNorm_nonneg _ _)
  · exact setSupNorm_mono _ Ideal.subset_span

lemma hahnNorm_le_of_mem_sup (y : A →ₐ[k] HahnRing κ) {I J : Ideal A} {x : A} (hx : x ∈ I ⊔ J) :
    hahnNorm (y x) ≤ max (setSupNorm y (I : Set A)) (setSupNorm y (J : Set A)) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact (hahnNorm_add_le_max _ _).trans
    (max_le_max (hahnNorm_le_setSupNorm (S := (I : Set A)) hi) (hahnNorm_le_setSupNorm (S := (J : Set A)) hj))

lemma setSupNorm_sup (y : A →ₐ[k] HahnRing κ) (I J : Ideal A) :
    setSupNorm y ((I ⊔ J : Ideal A) : Set A) = max (setSupNorm y (I : Set A)) (setSupNorm y (J : Set A)) := by
  apply le_antisymm
  · exact setSupNorm_le (fun x hx => hahnNorm_le_of_mem_sup y hx)
      ((setSupNorm_nonneg _ _).trans (le_max_left _ _))
  · exact max_le (setSupNorm_mono _ (SetLike.coe_subset_coe.mpr le_sup_left))
      (setSupNorm_mono _ (SetLike.coe_subset_coe.mpr le_sup_right))

lemma setSupNorm_span_singleton (y : A →ₐ[k] HahnRing κ) (x : A) : setSupNorm y (Ideal.span {x} : Set A) = hahnNorm (y x) := by
  rw [setSupNorm_span, setSupNorm_singleton]

lemma hahnNorm_le_of_mem_map {B : Type u} [CommRing B] [Algebra k B] (ψ : B →ₐ[k] HahnRing κ) (φ : A →ₐ[k] B) {S : Set A}
    {x : B} (hx : x ∈ (Ideal.span S).map φ) : hahnNorm (ψ x) ≤ setSupNorm (ψ.comp φ) S := by
  rw [Ideal.map_span] at hx
  refine hahnNorm_le_of_mem_span ψ (setSupNorm_nonneg _ _) ?_ x hx
  rintro _ ⟨a, ha, rfl⟩
  exact hahnNorm_le_setSupNorm (f := ⇑(ψ.comp φ)) ha

end

section

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ]
  {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]

open Rigidity

private lemma algHom_eq_of_etale_of_nilpotent {C : Type*} [CommRing C] [Algebra k C] {m : ℕ} (f : Fin m → A)
    (hE : @Algebra.Etale (MvPolynomial (Fin m) k) A _ _ (MvPolynomial.aeval f).toRingHom.toAlgebra)
    (g₁ g₂ : A →ₐ[k] C) (hf : ∀ i, g₁ (f i) = g₂ (f i)) (I : Ideal C) (hI : IsNilpotent I)
    (h : ∀ a, g₁ a - g₂ a ∈ I) : g₁ = g₂ := by
  letI : Algebra (MvPolynomial (Fin m) k) A := (MvPolynomial.aeval f).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin m) k) C := (g₁.toRingHom.comp (MvPolynomial.aeval f).toRingHom).toAlgebra
  haveI := hE
  have hcomp : g₁.comp (MvPolynomial.aeval f) = g₂.comp (MvPolynomial.aeval f) :=
    MvPolynomial.algHom_ext fun i => by simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]; exact hf i
  let G₁ : A →ₐ[MvPolynomial (Fin m) k] C := { g₁.toRingHom with commutes' := fun _ => rfl }
  let G₂ : A →ₐ[MvPolynomial (Fin m) k] C :=
    { g₂.toRingHom with commutes' := fun p => (DFunLike.congr_fun hcomp p).symm }
  have hG : G₁ = G₂ := Algebra.FormallyUnramified.ext I hI fun x => Ideal.Quotient.eq.mpr (h x)
  ext a
  exact DFunLike.congr_fun hG a

private lemma isNilpotent_map_normBallIdeal {r ρ : ℝ} (hr0 : 0 ≤ r) (I : Ideal (HahnRing κ))
    (hI : ∀ x, hahnNorm x ≤ ρ → x ∈ I) {N : ℕ} (hN : r ^ N ≤ ρ) :
    IsNilpotent ((normBallIdeal (κ := κ) r hr0).map (Ideal.Quotient.mk I)) := by
  refine ⟨N, ?_⟩
  rw [← Ideal.map_pow, Ideal.zero_eq_bot, eq_bot_iff, ← Ideal.map_quotient_self I]
  refine Ideal.map_mono ((normBallIdeal_pow_le r hr0 N).trans fun x hx => hI x ?_)
  exact (mem_normBallIdeal.mp hx).trans hN

private lemma exists_uniform_sub_bound (E : EtaleCoordinateChart F A) (y₀ y₁ : A →ₐ[k] HahnRing κ)
    (hs : SameResidues y₀ y₁) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ a, hahnNorm (y₁ a - y₀ a) ≤ r := by
  letI : Algebra (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (E.numCoords + 1)) k) A := E.etale_coordinates
  haveI : IsScalarTower k (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => (MvPolynomial.aeval_C _ c).symm
  haveI : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin (E.numCoords + 1)) k) inferInstance inferInstance
  obtain ⟨s, hs'⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_uniform_bound_lt_one s (fun a => hahnNorm (y₁ a - y₀ a))
    fun a _ => hahnNorm_sub_lt_one_of_residue_eq (hs a).symm
  refine ⟨r, hr0, hr1, fun a => ?_⟩
  let S : Subalgebra k A :=
    { carrier := {a | hahnNorm (y₁ a - y₀ a) ≤ r}
      mul_mem' := fun {a b} ha hb => by
        show hahnNorm (y₁ (a * b) - y₀ (a * b)) ≤ r
        have e : y₁ (a * b) - y₀ (a * b) = y₁ a * (y₁ b - y₀ b) + (y₁ a - y₀ a) * y₀ b := by
          rw [map_mul, map_mul]; ring
        rw [e]
        refine (hahnNorm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [hahnNorm_mul]
        · calc hahnNorm (y₁ a) * hahnNorm (y₁ b - y₀ b) ≤ 1 * r :=
                mul_le_mul (hahnNorm_le_one _) hb (hahnNorm_nonneg _) zero_le_one
            _ = r := one_mul r
        · calc hahnNorm (y₁ a - y₀ a) * hahnNorm (y₀ b) ≤ r * 1 :=
                mul_le_mul ha (hahnNorm_le_one _) (hahnNorm_nonneg _) hr0
            _ = r := mul_one r
      add_mem' := fun {a b} ha hb => by
        show hahnNorm (y₁ (a + b) - y₀ (a + b)) ≤ r
        have e : y₁ (a + b) - y₀ (a + b) = (y₁ a - y₀ a) + (y₁ b - y₀ b) := by
          rw [map_add, map_add]; ring
        rw [e]
        exact (hahnNorm_add_le_max _ _).trans (max_le ha hb)
      algebraMap_mem' := fun c => by
        show hahnNorm (y₁ (algebraMap k A c) - y₀ (algebraMap k A c)) ≤ r
        rw [AlgHom.commutes, AlgHom.commutes, sub_self, hahnNorm_zero]
        exact hr0 }
  have hle : Algebra.adjoin k (s : Set A) ≤ S := Algebra.adjoin_le fun b hb => hr b (Finset.mem_coe.mp hb)
  rw [hs'] at hle
  exact hle Algebra.mem_top

theorem hahnNorm_sub_le_of_coords (E : EtaleCoordinateChart F A) (y₀ y₁ : A →ₐ[k] HahnRing κ) (hT : y₁ E.parameter = y₀ E.parameter) (hs : SameResidues y₀ y₁) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ∀ l, hahnNorm (y₁ (E.coord l) - y₀ (E.coord l)) ≤ ρ) : ∀ a, hahnNorm (y₁ a - y₀ a) ≤ ρ := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_uniform_sub_bound E y₀ y₁ hs
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ hr1
  obtain ⟨I, hI⟩ : ∃ I : Ideal (HahnRing κ), ∀ x, x ∈ I ↔ hahnNorm x ≤ ρ :=
    ⟨normBallIdeal ρ hρ.le, fun x => mem_normBallIdeal⟩
  have key : (Ideal.Quotient.mkₐ k I).comp y₁ = (Ideal.Quotient.mkₐ k I).comp y₀ := by
    refine algHom_eq_of_etale_of_nilpotent (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)
      E.etale_coordinates _ _ ?_ _ (isNilpotent_map_normBallIdeal hr0 I (fun x hx => (hI x).mpr hx) hN.le) ?_
    · refine Fin.cases ?_ fun j => ?_
      · simp only [Fin.cons_zero, AlgHom.comp_apply, hT]
      · simp only [Fin.cons_succ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq.mpr ((hI _).mpr (hw j))
    · intro b
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_sub]
      exact Ideal.mem_map_of_mem _ (mem_normBallIdeal.mpr (hr b))
  intro a
  have h1 : Ideal.Quotient.mk I (y₁ a) = Ideal.Quotient.mk I (y₀ a) := DFunLike.congr_fun key a
  exact (hI _).mp (Ideal.Quotient.eq.mp h1)

private lemma hahnNorm_sub_le_of_coords_of_nonneg (E : EtaleCoordinateChart F A) (y₀ y₁ : A →ₐ[k] HahnRing κ)
    (hT : y₁ E.parameter = y₀ E.parameter) (hs : SameResidues y₀ y₁) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hw : ∀ l, hahnNorm (y₁ (E.coord l) - y₀ (E.coord l)) ≤ ρ) : ∀ a, hahnNorm (y₁ a - y₀ a) ≤ ρ := by
  rcases hρ.lt_or_eq with hρ | rfl
  · exact hahnNorm_sub_le_of_coords E y₀ y₁ hT hs hρ hw
  · have hy : ∀ i, y₁ (E.coord i) = y₀ (E.coord i) := fun i =>
      sub_eq_zero.mp (hahnNorm_eq_zero_iff.mp (le_antisymm (hw i) (hahnNorm_nonneg _)))
    have he := eq_of_sameResidues E y₁ y₀ hT hy fun a => (hs a).symm
    intro a
    rw [he, sub_self, hahnNorm_zero]

theorem taylor_remainder_bound (E : EtaleCoordinateChart F A) (y₀ y₁ : A →ₐ[k] HahnRing κ) (ht0 : y₀ E.parameter ≠ 0) (ht1 : hahnNorm (y₀ E.parameter) < 1)
    (hT : y₁ E.parameter = y₀ E.parameter) (hs : SameResidues y₀ y₁) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρt : ρ ≤ hahnNorm (y₀ E.parameter))
    (hw : ∀ l, hahnNorm (y₁ (E.coord l) - y₀ (E.coord l)) ≤ ρ) :
    ∀ a, hahnNorm (y₁ a - y₀ a - ∑ l, (y₁ (E.coord l) - y₀ (E.coord l)) * y₀ (E.derivation l a)) ≤ ρ ^ 2 := by
  have hd := hahnNorm_sub_le_of_coords_of_nonneg E y₀ y₁ hT hs hρ hw
  obtain ⟨I, hI⟩ : ∃ I : Ideal (HahnRing κ), ∀ x, x ∈ I ↔ hahnNorm x ≤ ρ ^ 2 :=
    ⟨normBallIdeal (ρ ^ 2) (pow_nonneg hρ 2), fun x => mem_normBallIdeal⟩
  obtain ⟨w, hw'⟩ : ∃ w : Fin E.numCoords → HahnRing κ, ∀ l, w l = y₁ (E.coord l) - y₀ (E.coord l) :=
    ⟨_, fun _ => rfl⟩
  have hwl : ∀ l, hahnNorm (w l) ≤ ρ := fun l => by rw [hw']; exact hw l
  have hS : ∀ a, hahnNorm (∑ l, w l * y₀ (E.derivation l a)) ≤ ρ := fun a =>
    hahnNorm_sum_le _ _ hρ fun l _ => by
      rw [hahnNorm_mul]
      calc hahnNorm (w l) * hahnNorm (y₀ (E.derivation l a)) ≤ ρ * 1 :=
            mul_le_mul (hwl l) (hahnNorm_le_one _) (hahnNorm_nonneg _) hρ
        _ = ρ := mul_one ρ
  have hsq : ∀ x z : HahnRing κ, hahnNorm x ≤ ρ → hahnNorm z ≤ ρ → x * z ∈ I := fun x z hx hz => by
    rw [hI, hahnNorm_mul, sq]
    exact mul_le_mul hx hz (hahnNorm_nonneg _) hρ
  have hlin : ∀ a b : A, ∑ l, w l * y₀ (E.derivation l (a * b)) =
      y₀ a * ∑ l, w l * y₀ (E.derivation l b) + y₀ b * ∑ l, w l * y₀ (E.derivation l a) := fun a b => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  let σ : A →ₐ[k] HahnRing κ ⧸ I :=
    { toFun := fun a => Ideal.Quotient.mk I (y₀ a + ∑ l, w l * y₀ (E.derivation l a))
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← map_mul, Ideal.Quotient.eq]
        have e : y₀ (a * b) + ∑ l, w l * y₀ (E.derivation l (a * b)) -
            (y₀ a + ∑ l, w l * y₀ (E.derivation l a)) * (y₀ b + ∑ l, w l * y₀ (E.derivation l b)) =
            -((∑ l, w l * y₀ (E.derivation l a)) * ∑ l, w l * y₀ (E.derivation l b)) := by
          rw [hlin, map_mul]; ring
        rw [e]
        exact I.neg_mem (hsq _ _ (hS a) (hS b))
      map_zero' := by simp
      map_add' := fun a b => by
        rw [← map_add]
        congr 1
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring
      commutes' := fun c => by
        simp only [Derivation.map_algebraMap, map_zero, mul_zero, Finset.sum_const_zero, add_zero, AlgHom.commutes]
        exact (Ideal.Quotient.mkₐ k I).commutes c }
  have key : σ = (Ideal.Quotient.mkₐ k I).comp y₁ := by
    refine algHom_eq_of_etale_of_nilpotent (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)
      E.etale_coordinates _ _ ?_ _ (isNilpotent_map_normBallIdeal hρ I (fun x hx => (hI x).mpr hx) le_rfl) ?_
    · refine Fin.cases ?_ fun j => ?_
      · simp only [Fin.cons_zero]
        show Ideal.Quotient.mk I (y₀ E.parameter + ∑ l, w l * y₀ (E.derivation l E.parameter)) =
          Ideal.Quotient.mk I (y₁ E.parameter)
        simp [E.derivation_parameter, hT]
      · simp only [Fin.cons_succ]
        show Ideal.Quotient.mk I (y₀ (E.coord j) + ∑ l, w l * y₀ (E.derivation l (E.coord j))) =
          Ideal.Quotient.mk I (y₁ (E.coord j))
        simp [E.derivation_coord, hw']
    · intro a
      show Ideal.Quotient.mk I (y₀ a + ∑ l, w l * y₀ (E.derivation l a)) - Ideal.Quotient.mk I (y₁ a) ∈ _
      rw [← map_sub]
      refine Ideal.mem_map_of_mem _ (mem_normBallIdeal.mpr ?_)
      have e : y₀ a + ∑ l, w l * y₀ (E.derivation l a) - y₁ a =
          -(y₁ a - y₀ a) + ∑ l, w l * y₀ (E.derivation l a) := by ring
      rw [e]
      exact (hahnNorm_add_le_max _ _).trans (max_le (by rw [hahnNorm_neg]; exact hd a) (hS a))
  intro a
  have h1 : Ideal.Quotient.mk I (y₀ a + ∑ l, w l * y₀ (E.derivation l a)) = Ideal.Quotient.mk I (y₁ a) :=
    DFunLike.congr_fun key a
  have h2 := (hI _).mp (Ideal.Quotient.eq.mp h1)
  simp only [← hw']
  have e : y₁ a - y₀ a - ∑ l, w l * y₀ (E.derivation l a) = -(y₀ a + ∑ l, w l * y₀ (E.derivation l a) - y₁ a) := by
    ring
  rw [e, hahnNorm_neg]
  exact h2

theorem lipschitz_of_taylor (E : EtaleCoordinateChart F A) (y₀ y₁ : A →ₐ[k] HahnRing κ) (ht0 : y₀ E.parameter ≠ 0) (ht1 : hahnNorm (y₀ E.parameter) < 1)
    (hT : y₁ E.parameter = y₀ E.parameter) (hs : SameResidues y₀ y₁) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρt : ρ ≤ hahnNorm (y₀ E.parameter))
    (hw : ∀ l, hahnNorm (y₁ (E.coord l) - y₀ (E.coord l)) ≤ ρ) : ∀ a, hahnNorm (y₁ a - y₀ a) ≤ ρ := by
  exact hahnNorm_sub_le_of_coords_of_nonneg E y₀ y₁ hT hs hρ hw

end

end ArcNorms
end Desingularization.FunctorialResolution.FormalTubes

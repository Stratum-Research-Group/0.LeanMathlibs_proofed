import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointsOfCharts
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.FittingVanishing
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial

noncomputable section

namespace ChartFittingNorms

private lemma rowMinorsIdeal_antitone {S : Type*} [CommRing S] {N : ℕ} (P : (Fin N → S) → Prop)
    {p q : ℕ} (h : q ≤ p) : rowMinorsIdeal P p ≤ rowMinorsIdeal P q := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ?_ ih
    rw [rowMinorsIdeal, rowMinorsIdeal]
    refine Ideal.span_le.2 ?_
    rintro x ⟨r, c, hr, rfl⟩
    rw [Matrix.det_succ_row_zero]
    exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨fun a => r a.succ, b.succAboveEmb.trans c, fun a => hr _, rfl⟩)

private lemma fittingIdeal_le_of_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {j j' : ℕ}
    (h : j ≤ j') : fittingIdeal R M j ≤ fittingIdeal R M j' := by
  rw [fittingIdeal, fittingIdeal]
  exact iSup_mono fun n => iSup_mono fun m => iSup_mono fun _ =>
    rowMinorsIdeal_antitone (fun t : Fin n → R => ∑ i, t i • m i = 0) (by omega)

theorem fittingIdeal_le_of_equiv {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M ≃ₗ[R] M') (j : ℕ) : fittingIdeal R M j ≤ fittingIdeal R M' j := by
  rw [fittingIdeal, fittingIdeal]
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  have hm' : Submodule.span R (Set.range (fun i => e (m i))) = ⊤ := by
    have h := congrArg (Submodule.map (e : M →ₗ[R] M')) hm
    rwa [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le (fun i => e (m i)) (le_iSup_of_le hm' le_rfl)))
  refine Ideal.span_mono ?_
  rintro x ⟨r, c, hr, rfl⟩
  refine ⟨r, c, fun a => ?_, rfl⟩
  have h := congrArg e (hr a)
  simpa [map_sum, map_smul] using h

theorem fittingIdeal_congr {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M ≃ₗ[R] M') (j : ℕ) : fittingIdeal R M j = fittingIdeal R M' j := by
  exact le_antisymm (fittingIdeal_le_of_equiv e j) (fittingIdeal_le_of_equiv e.symm j)

theorem fittingIdeal_le_succ {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (j : ℕ) :
    fittingIdeal R M j ≤ fittingIdeal R M (j + 1) := by
  exact fittingIdeal_le_of_le (Nat.le_succ j)

theorem fittingIdeal_mono {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {j j' : ℕ}
    (h : j ≤ j') : fittingIdeal R M j ≤ fittingIdeal R M j' := by
  exact fittingIdeal_le_of_le h

theorem fittingIdeal_localization {R C D : Type u} [CommRing R] [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    [Algebra C D] [IsScalarTower R C D] (M : Submonoid C) [IsLocalization M D]
    [Module.Finite C (KaehlerDifferential R C)] (j : ℕ) :
    fittingIdeal D (KaehlerDifferential R D) j =
      (fittingIdeal C (KaehlerDifferential R C) j).map (algebraMap C D) := by
  haveI : Algebra.FormallyEtale C D := Algebra.FormallyEtale.of_isLocalization M
  rw [← fittingIdeal_congr (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R C D) j]
  exact fittingIdeal_baseChange C D (KaehlerDifferential R C) j inferInstance

variable {κ : Type u} [Field κ]

private lemma hahnNorm_nonneg_aux (x : HahnRing κ) : 0 ≤ hahnNorm x := by
  rw [hahnNorm]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma hahnNorm_le_one_aux (x : HahnRing κ) : hahnNorm x ≤ 1 := by
  rw [hahnNorm]
  split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (NNReal.coe_nonneg _))

private lemma hahnNorm_mul_le_aux (a x : HahnRing κ) : hahnNorm (a * x) ≤ hahnNorm x := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, hahnNorm, if_pos rfl]
    exact hahnNorm_nonneg_aux x
  by_cases hx : x = 0
  · rw [hx, mul_zero]
  rw [hahnNorm, hahnNorm, if_neg (mul_ne_zero ha hx), if_neg hx, HahnSeries.order_mul ha hx]
  apply Real.exp_le_exp.2
  push_cast
  linarith [NNReal.coe_nonneg (HahnSeries.order a)]

private lemma hahnNorm_add_le_aux (x y : HahnRing κ) :
    hahnNorm (x + y) ≤ max (hahnNorm x) (hahnNorm y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, hahnNorm, if_pos rfl]
    exact le_max_of_le_left (hahnNorm_nonneg_aux x)
  by_cases hx : x = 0
  · rw [hx, zero_add]
    exact le_max_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero]
    exact le_max_left _ _
  have h := HahnSeries.min_order_le_order_add hxy
  rw [hahnNorm, hahnNorm, hahnNorm, if_neg hxy, if_neg hx, if_neg hy]
  rcases le_total (HahnSeries.order x) (HahnSeries.order y) with hle | hle
  · rw [min_eq_left hle] at h
    exact le_max_of_le_left (Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 h)))
  · rw [min_eq_right hle] at h
    exact le_max_of_le_right (Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 h)))

lemma bddAbove_norm {α : Type u} (g : α → HahnRing κ) (S : Set α) : BddAbove ((fun a => hahnNorm (g a)) '' S) := by
  exact ⟨1, by rintro _ ⟨a, -, rfl⟩; exact hahnNorm_le_one_aux _⟩

theorem sSup_norm_map {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) (I : Ideal C) :
    sSup ((fun f => hahnNorm (φ f)) '' (I : Set C)) =
      sSup ((fun g => hahnNorm (id g)) '' ((I.map φ : Ideal (HahnRing κ)) : Set (HahnRing κ))) := by
  have hbdd := bddAbove_norm (⇑φ) (I : Set C)
  have h0 : 0 ≤ sSup ((fun f => hahnNorm (φ f)) '' (I : Set C)) :=
    le_csSup_of_le hbdd ⟨0, I.zero_mem, rfl⟩ (hahnNorm_nonneg_aux _)
  apply le_antisymm
  · refine csSup_le ((Set.nonempty_of_mem I.zero_mem).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact le_csSup (bddAbove_norm id _) ⟨φ f, Ideal.mem_map_of_mem φ hf, rfl⟩
  · refine csSup_le ((Set.nonempty_of_mem (I.map φ).zero_mem).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    show hahnNorm g ≤ _
    have hg' : g ∈ Ideal.span (φ '' (I : Set C)) := hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact le_csSup hbdd ⟨f, hf, rfl⟩
    | zero => rw [hahnNorm, if_pos rfl]; exact h0
    | add x y _ _ hx hy => exact (hahnNorm_add_le_aux x y).trans (max_le hx hy)
    | smul a x _ hx => exact (hahnNorm_mul_le_aux a x).trans hx

theorem sSup_norm_mono {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) {I I' : Ideal C} (h : I ≤ I') :
    sSup ((fun f => hahnNorm (φ f)) '' (I : Set C)) ≤ sSup ((fun f => hahnNorm (φ f)) '' (I' : Set C)) := by
  exact csSup_le_csSup (bddAbove_norm _ _) ((Set.nonempty_of_mem I.zero_mem).image _) (Set.image_mono fun x hx => h hx)

theorem sSup_norm_bot {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) :
    sSup ((fun f => hahnNorm (φ f)) '' ((⊥ : Ideal C) : Set C)) = 0 := by
  rw [Submodule.bot_coe, Set.image_singleton, map_zero, hahnNorm, if_pos rfl, csSup_singleton]

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K}

attribute [local instance] JetSetup.chartAlgebra

theorem chart_finiteType (hA : Algebra.FiniteType k A) (hSS : Q.bigradedAlgebra.FG) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    Module.Finite (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) := by
  letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).1 hSS
  haveI hAC : Algebra.FiniteType A (Q.Chart h₁ h₂) :=
    inferInstanceAs (Algebra.FiniteType A (Localization.Away (Q.generator h₁ * Q.generator h₂)))
  haveI := IsScalarTower.of_algebraMap_eq (R := k) (S := A) (A := Q.Chart h₁ h₂) fun _ => rfl
  haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans hA hAC
  haveI := IsScalarTower.of_algebraMap_eq (R := k) (S := k[X]) (A := Q.Chart h₁ h₂) fun c =>
    (Polynomial.aeval_C (Q.chartParameter h₁ h₂) c).symm
  haveI : Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  exact KaehlerDifferential.finite _ _

theorem chart_generator_cross {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
    (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1)) :
    Q.generator (Q.piece_step 0 n₁' h₂) * Q.generator h₁ * (Q.generator h₁' * Q.generator h₂') =
      Q.generator (Q.piece_step 0 n₂' h₂') * Q.generator h₁' * (Q.generator h₁ * Q.generator h₂) := by
  linear_combination (-(Q.generator h₁ * Q.generator h₁')) * JetSetup.generator_shift_mul h₂ h₂'

lemma chartParameter_mul_generators {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Q.chartParameter h₁ h₂ * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
  rw [BigradedData.chartParameter, mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, mul_one]

theorem chartFittingIdeal_map_eq (hA : Algebra.FiniteType k A) (hSS : Q.bigradedAlgebra.FG) (P : Q.FibrePoint (HahnRing κ))
    {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
    (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (hu' : IsUnit (P.eval (Q.generator h₁' * Q.generator h₂'))) (D : ℕ) :
    (chartFittingIdeal k Q h₁ h₂ D).map (P.toChart h₁ h₂ hu) = (chartFittingIdeal k Q h₁' h₂' D).map (P.toChart h₁' h₂' hu') := by
  classical
  letI i₁ := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  letI i₂ := polynomialAlgebraOf (k := k) (Q.chartParameter h₁' h₂')
  haveI := chart_finiteType hA hSS h₁ h₂
  haveI := chart_finiteType hA hSS h₁' h₂'
  obtain ⟨N, hN₁, hN₂, hunits⟩ : ∃ N : Submonoid Q.bigradedAlgebra,
      Submonoid.powers (Q.generator h₁ * Q.generator h₂) ≤ N ∧
      Submonoid.powers (Q.generator h₁' * Q.generator h₂') ≤ N ∧ ∀ y : N, IsUnit (P.eval y) := by
    refine ⟨_ ⊔ _, le_sup_left, le_sup_right, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submonoid.mem_sup.1 hx
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨j, rfl⟩ := hz
    rw [map_mul, map_pow, map_pow]
    exact (hu.pow i).mul (hu'.pow j)
  letI : Algebra (Q.Chart h₁ h₂) (Localization N) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ N hN₁
  letI : Algebra (Q.Chart h₁' h₂') (Localization N) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ N hN₂
  haveI := IsLocalization.localization_isScalarTower_of_submonoid_le (Q.Chart h₁ h₂) (Localization N) _ N hN₁
  haveI := IsLocalization.localization_isScalarTower_of_submonoid_le (Q.Chart h₁' h₂') (Localization N) _ N hN₂
  haveI := IsLocalization.isLocalization_of_submonoid_le (Q.Chart h₁ h₂) (Localization N) _ N hN₁
  haveI := IsLocalization.isLocalization_of_submonoid_le (Q.Chart h₁' h₂') (Localization N) _ N hN₂
  have hpar : algebraMap (Q.Chart h₁ h₂) (Localization N) (Q.chartParameter h₁ h₂) =
      algebraMap (Q.Chart h₁' h₂') (Localization N) (Q.chartParameter h₁' h₂') := by
    have e₁ := congrArg (algebraMap (Q.Chart h₁ h₂) (Localization N)) (chartParameter_mul_generators h₁ h₂)
    have e₂ := congrArg (algebraMap (Q.Chart h₁' h₂') (Localization N))
      (chartParameter_mul_generators h₁' h₂')
    simp only [map_mul, ← IsScalarTower.algebraMap_apply] at e₁ e₂
    have hx := congrArg (algebraMap Q.bigradedAlgebra (Localization N)) (chart_generator_cross h₁ h₂ h₁' h₂')
    simp only [map_mul] at hx
    have ua : IsUnit (algebraMap Q.bigradedAlgebra (Localization N) (Q.generator h₁ * Q.generator h₂)) :=
      IsLocalization.map_units _ (⟨_, hN₁ (Submonoid.mem_powers _)⟩ : N)
    have ub : IsUnit (algebraMap Q.bigradedAlgebra (Localization N) (Q.generator h₁' * Q.generator h₂')) :=
      IsLocalization.map_units _ (⟨_, hN₂ (Submonoid.mem_powers _)⟩ : N)
    refine (ua.mul ub).mul_left_injective ?_
    beta_reduce
    simp only [map_mul]
    linear_combination
      (algebraMap Q.bigradedAlgebra (Localization N) (Q.generator h₁') *
        algebraMap Q.bigradedAlgebra (Localization N) (Q.generator h₂')) * e₁ -
      (algebraMap Q.bigradedAlgebra (Localization N) (Q.generator h₁) *
        algebraMap Q.bigradedAlgebra (Localization N) (Q.generator h₂)) * e₂ + hx
  letI : Algebra k[X] (Localization N) :=
    ((algebraMap (Q.Chart h₁ h₂) (Localization N)).comp (algebraMap k[X] (Q.Chart h₁ h₂))).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := k[X]) (S := Q.Chart h₁ h₂) (A := Localization N) fun _ => rfl
  have hcomp : (algebraMap (Q.Chart h₁ h₂) (Localization N)).comp (algebraMap k[X] (Q.Chart h₁ h₂)) =
      (algebraMap (Q.Chart h₁' h₂') (Localization N)).comp (algebraMap k[X] (Q.Chart h₁' h₂')) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change algebraMap (Q.Chart h₁ h₂) (Localization N) (aeval (Q.chartParameter h₁ h₂) (C c)) =
        algebraMap (Q.Chart h₁' h₂') (Localization N) (aeval (Q.chartParameter h₁' h₂') (C c))
      rw [aeval_C, aeval_C]
      change algebraMap (Q.Chart h₁ h₂) (Localization N) (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) =
        algebraMap (Q.Chart h₁' h₂') (Localization N) (algebraMap A (Q.Chart h₁' h₂') (algebraMap k A c))
      rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
        IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁' h₂'),
        ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₁ h₂) (Localization N),
        ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₁' h₂') (Localization N)]
    · change algebraMap (Q.Chart h₁ h₂) (Localization N) (aeval (Q.chartParameter h₁ h₂) X) =
        algebraMap (Q.Chart h₁' h₂') (Localization N) (aeval (Q.chartParameter h₁' h₂') X)
      rw [aeval_X, aeval_X]
      exact hpar
  haveI := IsScalarTower.of_algebraMap_eq (R := k[X]) (S := Q.Chart h₁' h₂') (A := Localization N)
    fun p => RingHom.congr_fun hcomp p
  have hF₁ := fittingIdeal_localization (R := k[X]) (C := Q.Chart h₁ h₂) (D := Localization N)
    (Submonoid.map (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) N) D
  have hF₂ := fittingIdeal_localization (R := k[X]) (C := Q.Chart h₁' h₂') (D := Localization N)
    (Submonoid.map (algebraMap Q.bigradedAlgebra (Q.Chart h₁' h₂')) N) D
  let ψ : Localization N →+* HahnRing κ := IsLocalization.lift (M := N) (g := P.eval) hunits
  have hψ₁ : P.toChart h₁ h₂ hu = ψ.comp (algebraMap (Q.Chart h₁ h₂) (Localization N)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, IsLocalization.lift_comp,
      BigradedData.FibrePoint.toChart, IsLocalization.Away.lift_comp]
  have hψ₂ : P.toChart h₁' h₂' hu' = ψ.comp (algebraMap (Q.Chart h₁' h₂') (Localization N)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁' * Q.generator h₂'))
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, IsLocalization.lift_comp,
      BigradedData.FibrePoint.toChart, IsLocalization.Away.lift_comp]
  calc (chartFittingIdeal k Q h₁ h₂ D).map (P.toChart h₁ h₂ hu)
      = ((fittingIdeal (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄k[X]] D).map
          (algebraMap (Q.Chart h₁ h₂) (Localization N))).map ψ := by
        rw [hψ₁, Ideal.map_map]
        rfl
    _ = (fittingIdeal (Localization N) Ω[Localization N⁄k[X]] D).map ψ := by rw [hF₁]
    _ = ((fittingIdeal (Q.Chart h₁' h₂') Ω[Q.Chart h₁' h₂'⁄k[X]] D).map
          (algebraMap (Q.Chart h₁' h₂') (Localization N))).map ψ := by rw [hF₂]
    _ = (chartFittingIdeal k Q h₁' h₂' D).map (P.toChart h₁' h₂' hu') := by
        rw [hψ₂, Ideal.map_map]
        rfl

theorem fittingNorm_chart_independent (hA : Algebra.FiniteType k A) (hSS : Q.bigradedAlgebra.FG) (P : Q.FibrePoint (HahnRing κ))
    {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
    (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (hu' : IsUnit (P.eval (Q.generator h₁' * Q.generator h₂'))) (D : ℕ) :
    fittingValueAtArc k P h₁ h₂ hu D = fittingValueAtArc k P h₁' h₂' hu' D := by
  rw [fittingValueAtArc, fittingValueAtArc, sSup_norm_map, sSup_norm_map,
    chartFittingIdeal_map_eq hA hSS P h₁ h₂ h₁' h₂' hu hu' D]

theorem fittingNorm_mono (hA : Algebra.FiniteType k A) (hSS : Q.bigradedAlgebra.FG) (P : Q.FibrePoint (HahnRing κ))
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) {j j' : ℕ} (hj : j ≤ j') :
    fittingValueAtArc k P h₁ h₂ hu j ≤ fittingValueAtArc k P h₁ h₂ hu j' := by
  rw [fittingValueAtArc, fittingValueAtArc]
  exact sSup_norm_mono _ (fittingIdeal_le_of_le hj)

end

end ChartFittingNorms

end

end Desingularization.FunctorialResolution.JetTubes

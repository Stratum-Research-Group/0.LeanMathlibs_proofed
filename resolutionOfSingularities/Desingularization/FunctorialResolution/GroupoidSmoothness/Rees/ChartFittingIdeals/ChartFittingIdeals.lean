import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeTransport
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

open scoped TensorProduct

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.FormalTubes

section

theorem fittingIdeal_le_of_linearEquiv {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M ≃ₗ[R] M') (j : ℕ) : fittingIdeal R M j ≤ fittingIdeal R M' j := by
  unfold fittingIdeal
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  have hm' : Submodule.span R (Set.range fun i => e (m i)) = ⊤ := by
    have hr : Set.range (fun i => e (m i)) = (e : M →ₗ[R] M') '' Set.range m := by
      ext x; simp
    rw [hr, Submodule.span_image, hm, Submodule.map_top]
    exact LinearEquiv.range e
  refine le_trans ?_ (le_iSup _ n)
  refine le_trans ?_ (le_iSup _ (fun i => e (m i)))
  refine le_trans ?_ (le_iSup _ hm')
  refine Ideal.span_mono ?_
  rintro x ⟨r, c, hr, hx⟩
  refine ⟨r, c, fun a => ?_, hx⟩
  have h := congrArg e (hr a)
  simpa [map_sum, map_smul] using h

theorem fittingIdeal_congr {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M ≃ₗ[R] M') (j : ℕ) : fittingIdeal R M j = fittingIdeal R M' j := by
  exact le_antisymm (fittingIdeal_le_of_linearEquiv e j) (fittingIdeal_le_of_linearEquiv e.symm j)

end

section

variable {R C Λ : Type u} [CommRing R] [CommRing C] [Algebra R C] [CommRing Λ] [Algebra C Λ]

def IsRelativeDerivation (R : Type u) {C Λ : Type u} [CommRing R] [CommRing C] [Algebra R C] [CommRing Λ] [Algebra C Λ]
    {N : Type u} [AddCommGroup N] [Module Λ N] (δ : C → N) : Prop :=
  (∀ a b, δ (a + b) = δ a + δ b) ∧ (∀ a b, δ (a * b) = algebraMap C Λ a • δ b + algebraMap C Λ b • δ a) ∧
    ∀ r, δ (algebraMap R C r) = 0

theorem IsRelativeDerivation.comp {N N' : Type u} [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
    {δ : C → N} (h : IsRelativeDerivation R (Λ := Λ) δ) (f : N →ₗ[Λ] N') : IsRelativeDerivation R (Λ := Λ) (f ∘ δ) := by
  obtain ⟨hadd, hmul, halg⟩ := h
  refine ⟨fun a b => ?_, fun a b => ?_, fun r => ?_⟩
  · simp only [Function.comp_apply, hadd, map_add]
  · simp only [Function.comp_apply, hmul, map_add, map_smul]
  · simp only [Function.comp_apply, halg, map_zero]

noncomputable def universalDerivation (R : Type u) (C Λ : Type u) [CommRing R] [CommRing C] [Algebra R C] [CommRing Λ]
    [Algebra C Λ] : C → Λ ⊗[C] Ω[C⁄R] := fun c => (1 : Λ) ⊗ₜ KaehlerDifferential.D R C c

private lemma f1_one_tmul_smul (c : C) (x : Ω[C⁄R]) :
    ((1 : Λ) ⊗ₜ[C] (c • x) : Λ ⊗[C] Ω[C⁄R]) = algebraMap C Λ c • ((1 : Λ) ⊗ₜ[C] x) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, smul_eq_mul, mul_one]

theorem isRelativeDerivation_universalDerivation : IsRelativeDerivation R (Λ := Λ) (universalDerivation R C Λ) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun r => ?_⟩
  · simp only [universalDerivation, map_add, TensorProduct.tmul_add]
  · simp only [universalDerivation, Derivation.leibniz, TensorProduct.tmul_add, f1_one_tmul_smul]
  · simp only [universalDerivation, Derivation.map_algebraMap, TensorProduct.tmul_zero]

theorem universalDerivation_ext {N : Type u} [AddCommGroup N] [Module Λ N] {f g : Λ ⊗[C] Ω[C⁄R] →ₗ[Λ] N}
    (h : ∀ c, f (universalDerivation R C Λ c) = g (universalDerivation R C Λ c)) : f = g := by
  have hD : ∀ x : Ω[C⁄R], f ((1 : Λ) ⊗ₜ[C] x) = g ((1 : Λ) ⊗ₜ[C] x) := by
    intro x
    have hx : x ∈ Submodule.span C (Set.range (KaehlerDifferential.D R C)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨c, rfl⟩ := hy; exact h c
    | zero => simp
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add, map_add, map_add, hy, hz]
    | smul c y _ hy => rw [f1_one_tmul_smul, map_smul, map_smul, hy]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    have ha : (a ⊗ₜ[C] x : Λ ⊗[C] Ω[C⁄R]) = a • ((1 : Λ) ⊗ₜ[C] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul, hD]
  | add y z hy hz => rw [map_add, map_add, hy, hz]

theorem universalDerivation_universal {N : Type u} [AddCommGroup N] [Module Λ N] (δ : C → N) (hδ : IsRelativeDerivation R (Λ := Λ) δ) :
    ∃ f : Λ ⊗[C] Ω[C⁄R] →ₗ[Λ] N, ∀ c, f (universalDerivation R C Λ c) = δ c := by
  obtain ⟨hadd, hmul, halg⟩ := hδ
  letI : Module C N := Module.compHom N (algebraMap C Λ)
  letI : Module R N := Module.compHom N ((algebraMap C Λ).comp (algebraMap R C))
  haveI : IsScalarTower R C N := ⟨fun r c n => by
    show (algebraMap C Λ) (r • c) • n = (algebraMap C Λ) ((algebraMap R C) r) • ((algebraMap C Λ) c • n)
    rw [smul_smul, Algebra.smul_def, map_mul]⟩
  haveI : IsScalarTower C Λ N := ⟨fun c l n => by
    show (c • l) • n = algebraMap C Λ c • (l • n)
    rw [Algebra.smul_def, mul_smul]⟩
  let d : Derivation R C N :=
    { toFun := δ
      map_add' := hadd
      map_smul' := fun r c => by
        show δ (r • c) = (algebraMap C Λ) ((algebraMap R C) r) • δ c
        rw [Algebra.smul_def, hmul, halg, smul_zero, add_zero]
      map_one_eq_zero' := by simpa using halg 1
      leibniz' := fun a b => hmul a b }
  refine ⟨(d.liftKaehlerDifferential).liftBaseChange Λ, fun c => ?_⟩
  rw [universalDerivation, LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul]
  rfl

end

section

variable {R R' C C' Λ : Type u} [CommRing R] [CommRing R'] [CommRing C] [CommRing C'] [Algebra R C]
  [Algebra R' C'] [CommRing Λ] [Algebra C Λ] [Algebra C' Λ]

theorem fittingIdeal_map_eq_of_rel (Rel : ∀ (N : Type u) [AddCommGroup N] [Module Λ N], (C → N) → (C' → N) → Prop)
    (hfwd : ∀ (N : Type u) [AddCommGroup N] [Module Λ N] (δ : C → N), IsRelativeDerivation R (Λ := Λ) δ →
      ∃ δ' : C' → N, IsRelativeDerivation R' (Λ := Λ) δ' ∧ Rel N δ δ')
    (hbwd : ∀ (N : Type u) [AddCommGroup N] [Module Λ N] (δ' : C' → N), IsRelativeDerivation R' (Λ := Λ) δ' →
      ∃ δ : C → N, IsRelativeDerivation R (Λ := Λ) δ ∧ Rel N δ δ')
    (huniq' : ∀ (N : Type u) [AddCommGroup N] [Module Λ N] (δ : C → N) (δ₁ δ₂ : C' → N),
      IsRelativeDerivation R (Λ := Λ) δ → IsRelativeDerivation R' (Λ := Λ) δ₁ → IsRelativeDerivation R' (Λ := Λ) δ₂ →
      Rel N δ δ₁ → Rel N δ δ₂ → δ₁ = δ₂)
    (huniq : ∀ (N : Type u) [AddCommGroup N] [Module Λ N] (δ₁ δ₂ : C → N) (δ' : C' → N),
      IsRelativeDerivation R (Λ := Λ) δ₁ → IsRelativeDerivation R (Λ := Λ) δ₂ → IsRelativeDerivation R' (Λ := Λ) δ' →
      Rel N δ₁ δ' → Rel N δ₂ δ' → δ₁ = δ₂)
    (hnat : ∀ (N N' : Type u) [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N'] (f : N →ₗ[Λ] N')
      (δ : C → N) (δ' : C' → N), Rel N δ δ' → Rel N' (f ∘ δ) (f ∘ δ')) (j : ℕ) :
    fittingIdeal Λ (Λ ⊗[C] Ω[C⁄R]) j = fittingIdeal Λ (Λ ⊗[C'] Ω[C'⁄R']) j := by
  have hu := isRelativeDerivation_universalDerivation (R := R) (C := C) (Λ := Λ)
  have hu' := isRelativeDerivation_universalDerivation (R := R') (C := C') (Λ := Λ)
  obtain ⟨δ', hδ', hr1⟩ := hfwd (Λ ⊗[C] Ω[C⁄R]) (universalDerivation R C Λ) hu
  obtain ⟨δ, hδ, hr2⟩ := hbwd (Λ ⊗[C'] Ω[C'⁄R']) (universalDerivation R' C' Λ) hu'
  obtain ⟨g, hg⟩ := universalDerivation_universal (R := R') (C := C') (Λ := Λ) δ' hδ'
  obtain ⟨f, hf⟩ := universalDerivation_universal (R := R) (C := C) (Λ := Λ) δ hδ
  have hgu : (⇑g ∘ universalDerivation R' C' Λ) = δ' := funext hg
  have hfu : (⇑f ∘ universalDerivation R C Λ) = δ := funext hf
  have hgδ : (⇑g ∘ δ) = universalDerivation R C Λ := by
    have hr3 := hnat _ _ g δ (universalDerivation R' C' Λ) hr2
    rw [hgu] at hr3
    exact huniq _ _ _ δ' (hδ.comp g) hu hδ' hr3 hr1
  have hfδ : (⇑f ∘ δ') = universalDerivation R' C' Λ := by
    have hr4 := hnat _ _ f (universalDerivation R C Λ) δ' hr1
    rw [hfu] at hr4
    exact huniq' _ δ _ _ hδ (hδ'.comp f) hu' hr4 hr2
  have hgf : g.comp f = LinearMap.id := by
    apply universalDerivation_ext (R := R) (C := C) (Λ := Λ)
    intro c
    rw [LinearMap.comp_apply, hf, LinearMap.id_apply]
    exact congrFun hgδ c
  have hfg : f.comp g = LinearMap.id := by
    apply universalDerivation_ext (R := R') (C := C') (Λ := Λ)
    intro c
    rw [LinearMap.comp_apply, hg, LinearMap.id_apply]
    exact congrFun hfδ c
  exact fittingIdeal_congr (LinearEquiv.ofLinear f g hfg hgf) j

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

section

variable {κ : Type u} [Field κ]

lemma norm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

lemma norm_le_of_mem_span_pow {t : HahnRing κ} {n : ℕ} {x : HahnRing κ} (hx : x ∈ Ideal.span {t ^ n}) : hahnNorm x ≤ hahnNorm t ^ n := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [hahnNorm_mul, norm_pow]
  have h1 := hahnNorm_le_one y
  have h2 : 0 ≤ hahnNorm t ^ n := pow_nonneg (hahnNorm_nonneg t) n
  nlinarith

noncomputable def idealNorm {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) (I : Ideal C) : ℝ :=
  sSup ((fun f => hahnNorm (φ f)) '' (I : Set C))

lemma le_idealNorm {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) (I : Ideal C) {f : C} (hf : f ∈ I) :
    hahnNorm (φ f) ≤ idealNorm φ I := by
  unfold idealNorm
  refine le_csSup ⟨1, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, -, rfl⟩
  exact hahnNorm_le_one _

lemma idealNorm_le {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) (I : Ideal C) {B : ℝ}
    (h : ∀ f ∈ I, hahnNorm (φ f) ≤ B) : idealNorm φ I ≤ B := by
  unfold idealNorm
  refine csSup_le ⟨_, 0, I.zero_mem, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact h g hg

private def f2_normBall (B : ℝ) (hB : 0 ≤ B) : Ideal (HahnRing κ) where
  carrier := {z | hahnNorm z ≤ B}
  add_mem' {a b} ha hb := (hahnNorm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simpa [hahnNorm_zero] using hB
  smul_mem' c z hz := by
    show hahnNorm (c * z) ≤ B
    rw [hahnNorm_mul]
    have h1 := hahnNorm_le_one c
    have h2 := hahnNorm_nonneg z
    have h3 : hahnNorm z ≤ B := hz
    nlinarith

private lemma f2_mem_normBall {B : ℝ} {hB : 0 ≤ B} {z : HahnRing κ} : z ∈ f2_normBall B hB ↔ hahnNorm z ≤ B := Iff.rfl

theorem max_idealNorm_le {C C' : Type u} [CommRing C] [CommRing C'] (φ : C →+* HahnRing κ) (φ' : C' →+* HahnRing κ)
    (t : HahnRing κ) (n : ℕ) (I : Ideal C) (I' : Ideal C')
    (h : I.map ((Ideal.Quotient.mk (Ideal.span {t ^ n})).comp φ) ≤
      I'.map ((Ideal.Quotient.mk (Ideal.span {t ^ n})).comp φ')) :
    max (idealNorm φ I) (hahnNorm t ^ n) ≤ max (idealNorm φ' I') (hahnNorm t ^ n) := by
  set B := max (idealNorm φ' I') (hahnNorm t ^ n) with hBdef
  have hB : 0 ≤ B := le_max_of_le_right (pow_nonneg (hahnNorm_nonneg t) n)
  have hL : I'.map φ' ≤ f2_normBall B hB := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    exact (le_idealNorm φ' I' hg).trans (le_max_left _ _)
  have hT : Ideal.span {t ^ n} ≤ f2_normBall B hB := by
    intro z hz
    exact (norm_le_of_mem_span_pow hz).trans (le_max_right _ _)
  refine max_le (idealNorm_le φ I fun f hf => ?_) (le_max_right _ _)
  have hmem : Ideal.Quotient.mk (Ideal.span {t ^ n}) (φ f) ∈
      (I'.map φ').map (Ideal.Quotient.mk (Ideal.span {t ^ n})) := by
    rw [Ideal.map_map]
    exact h (Ideal.mem_map_of_mem _ hf)
  have hmem' : φ f ∈ ((I'.map φ').map (Ideal.Quotient.mk (Ideal.span {t ^ n}))).comap
      (Ideal.Quotient.mk (Ideal.span {t ^ n})) := Ideal.mem_comap.mpr hmem
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hmem'
  have hker : Ideal.comap (Ideal.Quotient.mk (Ideal.span {t ^ n})) ⊥ = Ideal.span {t ^ n} := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [hker] at hmem'
  exact (sup_le hL hT) hmem'

theorem max_idealNorm_eq {C C' : Type u} [CommRing C] [CommRing C'] (φ : C →+* HahnRing κ) (φ' : C' →+* HahnRing κ)
    (t : HahnRing κ) (n : ℕ) (I : Ideal C) (I' : Ideal C')
    (h : I.map ((Ideal.Quotient.mk (Ideal.span {t ^ n})).comp φ) =
      I'.map ((Ideal.Quotient.mk (Ideal.span {t ^ n})).comp φ')) :
    max (idealNorm φ' I') (hahnNorm t ^ n) = max (idealNorm φ I) (hahnNorm t ^ n) :=
  le_antisymm (max_idealNorm_le φ' φ t n I' I h.symm.le) (max_idealNorm_le φ φ' t n I I' h.le)

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
  {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

lemma shift_mul_denominator_eq {a b : ℕ} {x : K} (hx : x ∈ Q.piece (a, b + 1)) :
    Q.generator (Q.piece_step a b hx) * (Q.generator h₁ * Q.generator h₂) = Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁ * Q.generator hx := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
  congr 1
  · ext <;> simp <;> omega
  · ring

lemma algebraMap_shift_eq_T_mul {a b : ℕ} {x : K} (hx : x ∈ Q.piece (a, b + 1)) :
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step a b hx)) =
      Q.chartParameter h₁ h₂ * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) := by
  have h := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (shift_mul_denominator_eq Q h₁ h₂ hx)
  have hinv := IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  simp only [map_mul] at h hinv
  unfold BigradedData.chartParameter
  simp only [map_mul]
  linear_combination (IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) * h -
    (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step a b hx))) * hinv

lemma isUnit_map_chartDenominator {Λ' : Type*} [CommRing Λ'] (Φ : Q.Chart h₁ h₂ →+* Λ') :
    IsUnit (Φ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))) := by
  exact (IsLocalization.Away.algebraMap_isUnit (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)).map Φ

noncomputable def pointOfChartHom {Λ' : Type u} [CommRing Λ'] (Φ : Q.Chart h₁ h₂ →+* Λ') : Q.FibrePoint Λ' :=
  ⟨Φ.comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)), ⟨n, n', m₁, m₂, h₁, h₂, by
    simpa only [RingHom.comp_apply, map_mul] using isUnit_map_chartDenominator Q h₁ h₂ Φ⟩⟩

lemma toChart_algebraMap {Λ' : Type u} [CommRing Λ'] (P : Q.FibrePoint Λ') (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (z : Q.bigradedAlgebra) : P.toChart h₁ h₂ hu (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) z) = P.eval z := by
  unfold BigradedData.FibrePoint.toChart
  exact IsLocalization.Away.lift_eq _ hu z

lemma toChart_coordinate {Λ' : Type u} [CommRing Λ'] (P : Q.FibrePoint Λ') (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    {t : Λ'} (hT : P.HasParameter t) : P.toChart h₁ h₂ hu (Q.chartParameter h₁ h₂) = t := by
  have hinv := congrArg (P.toChart h₁ h₂ hu)
    (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
  rw [map_mul, map_one, toChart_algebraMap, map_mul] at hinv
  have hs := hT 0 n' m₂ h₂
  unfold BigradedData.chartParameter
  rw [map_mul, toChart_algebraMap, map_mul]
  linear_combination (P.toChart h₁ h₂ hu (IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))) *
      P.eval (Q.generator h₁) * hs + t * hinv

end

section

abbrev opModule (Λ N : Type u) [CommRing Λ] [AddCommGroup N] [Module Λ N] : Module Λᵐᵒᵖ N :=
  Module.compHom N ((RingEquiv.toOpposite Λ).symm : Λᵐᵒᵖ →+* Λ)

attribute [local instance] opModule

lemma isCentralScalar_op (Λ N : Type u) [CommRing Λ] [AddCommGroup N] [Module Λ N] : IsCentralScalar Λ N := by
  exact ⟨fun _ _ => rfl⟩

attribute [local instance] isCentralScalar_op

variable {Λ : Type u} [CommRing Λ] {N : Type u} [AddCommGroup N] [Module Λ N]

lemma op_smul_eq_smul (b : Λ) (x : N) : MulOpposite.op b • x = b • x := rfl

lemma isLocalRing_trivSqZeroExt [IsLocalRing Λ] : IsLocalRing (TrivSqZeroExt Λ N) := by
  haveI : Nontrivial (TrivSqZeroExt Λ N) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg TrivSqZeroExt.fst h)⟩⟩
  refine { isUnit_or_isUnit_of_add_one := fun {a b} hab => ?_ }
  have h1 : a.fst + b.fst = 1 := by rw [← TrivSqZeroExt.fst_add, hab, TrivSqZeroExt.fst_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with h | h
  · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)
  · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)

def trivSqZeroExtHom {C : Type u} [CommRing C] (ψ : C →+* Λ) (δ : C → N) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a) (h1 : δ 1 = 0) : C →+* TrivSqZeroExt Λ N where
  toFun c := TrivSqZeroExt.inl (ψ c) + TrivSqZeroExt.inr (δ c)
  map_one' := by ext <;> simp [h1]
  map_mul' a b := by
    ext
    · simp
    · simp [hmul, add_comm]
  map_zero' := by
    have h0 : δ 0 = 0 := by have := hadd 0 0; simpa using this
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [hadd]

@[simp] lemma trivSqZeroExtHom_fst {C : Type u} [CommRing C] (ψ : C →+* Λ) (δ : C → N) (ha hm h1) (c : C) :
    (trivSqZeroExtHom ψ δ ha hm h1 c).fst = ψ c := by
  simp [trivSqZeroExtHom]

@[simp] lemma trivSqZeroExtHom_snd {C : Type u} [CommRing C] (ψ : C →+* Λ) (δ : C → N) (ha hm h1) (c : C) :
    (trivSqZeroExtHom ψ δ ha hm h1 c).snd = δ c := by
  simp [trivSqZeroExtHom]

lemma trivSqZeroExt_snd_mul {x y : TrivSqZeroExt Λ N} : (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]

end

section

variable {R : Type u} [CommRing R] {J : JetPresentation R}

def jetBasisChangeMap {Λ Λ' : Type u} [CommRing Λ] [CommRing Λ'] (ε : J.BasisChange Λ) (f : Λ →+* Λ') : J.BasisChange Λ' where
  source := f.comp ε.source
  target := f.comp ε.target
  matrix := ε.matrix.map f
  matrix_unitCoeff := by simpa [RingHom.mapMatrix_apply] using ε.matrix_unitCoeff.map f.mapMatrix
  matrix_degree s l h := ε.matrix_degree s l (fun h0 => h (by simp [Matrix.map_apply, h0]))
  matrix_one s := by simpa [Matrix.map_apply, map_sum, map_mul] using congrArg f (ε.matrix_one s)
  matrix_mul i j hij s := by simpa [Matrix.map_apply, map_sum, map_mul] using congrArg f (ε.matrix_mul i j hij s)
  matrix_levelMap i s := by simpa [Matrix.map_apply, map_sum, map_mul] using congrArg f (ε.matrix_levelMap i s)

variable {Λ' : Type u} [CommRing Λ']

def pullStructureHom (ε : J.BasisChange Λ') (lam' : J.AlgebraPoint Λ' ε.target)
    (hgood : ∃ i j, (∃ n, J.degree i = (n + 1, 0)) ∧ (∃ n', J.degree j = (0, n' + 1)) ∧
      IsUnit ((∑ s, ε.matrix s i * lam'.coords s) * (∑ s, ε.matrix s j * lam'.coords s))) : J.AlgebraPoint Λ' ε.source where
  coords l := ∑ s, ε.matrix s l * lam'.coords s
  unit_relation := by
    calc ∑ l, ε.source (J.unitCoeff l) * ∑ s, ε.matrix s l * lam'.coords s
        = ∑ s, (∑ l, ε.matrix s l * ε.source (J.unitCoeff l)) * lam'.coords s := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by simp only [ε.matrix_one]; exact lam'.unit_relation
  mul_relation i j hij := by
    have key : ∀ a b, ε.matrix a i * ε.matrix b j * (lam'.coords a * lam'.coords b) =
        ε.matrix a i * ε.matrix b j * ∑ s, ε.target (J.mulCoeff a b s) * lam'.coords s := by
      intro a b
      by_cases h : ε.matrix a i * ε.matrix b j = 0
      · rw [h, zero_mul, zero_mul]
      · have ha := ε.matrix_degree a i (left_ne_zero_of_mul h)
        have hb := ε.matrix_degree b j (right_ne_zero_of_mul h)
        have hr : J.DegreesInRange a b := by unfold JetPresentation.DegreesInRange at *; rw [ha, hb]; exact hij
        rw [lam'.mul_relation a b hr]
    calc (∑ a, ε.matrix a i * lam'.coords a) * (∑ b, ε.matrix b j * lam'.coords b)
        = ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * (lam'.coords a * lam'.coords b) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ∑ s, ε.target (J.mulCoeff a b s) * lam'.coords s := by simp only [key]
      _ = ∑ s, (∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ε.target (J.mulCoeff a b s)) * lam'.coords s := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ s, (∑ l, ε.matrix s l * ε.source (J.mulCoeff i j l)) * lam'.coords s := by
          exact Finset.sum_congr rfl fun s _ => by rw [ε.matrix_mul i j hij s]
      _ = ∑ l, ε.source (J.mulCoeff i j l) * ∑ s, ε.matrix s l * lam'.coords s := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  coords_spec := hgood

def shiftedValue (J : JetPresentation R) (σ : R →+* Λ') (lam : Fin J.rank → Λ') (i : Fin J.rank) : Λ' := ∑ l, σ (J.levelMap i l) * lam l

def HasPositiveSecondDegree (J : JetPresentation R) (i : Fin J.rank) : Prop := ∃ n n', J.degree i = (n, n' + 1)

def ChartCoordinateCondition (J : JetPresentation R) (σ : R →+* Λ') (lam : Fin J.rank → Λ') (t : Λ') : Prop :=
  ∀ i, HasPositiveSecondDegree J i → shiftedValue J σ lam i = t * lam i

lemma shiftedValue_transfer (ε : J.BasisChange Λ') (lam lam' : Fin J.rank → Λ') (h : ∀ l, lam l = ∑ s, ε.matrix s l * lam' s)
    (i : Fin J.rank) : shiftedValue J ε.source lam i = ∑ a, ε.matrix a i * shiftedValue J ε.target lam' a := by
  unfold shiftedValue
  simp only [h]
  simp only [Finset.mul_sum]
  calc ∑ l, ∑ s, ε.source (J.levelMap i l) * (ε.matrix s l * lam' s)
      = ∑ s, (∑ l, ε.matrix s l * ε.source (J.levelMap i l)) * lam' s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ s, (∑ a, ε.matrix a i * ε.target (J.levelMap a s)) * lam' s := by simp only [ε.matrix_levelMap]
    _ = ∑ a, ∑ s, ε.matrix a i * (ε.target (J.levelMap a s) * lam' s) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

lemma chartCoordinateCondition_forward (ε : J.BasisChange Λ') (lam lam' : Fin J.rank → Λ') (h : ∀ l, lam l = ∑ s, ε.matrix s l * lam' s) {t : Λ'}
    (ht : ChartCoordinateCondition J ε.target lam' t) : ChartCoordinateCondition J ε.source lam t := by
  intro i hi
  rw [shiftedValue_transfer ε lam lam' h i, h i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hm : ε.matrix a i = 0
  · simp [hm]
  · have ha : HasPositiveSecondDegree J a := by
      obtain ⟨n, n', hn⟩ := hi
      exact ⟨n, n', (ε.matrix_degree a i hm).trans hn⟩
    rw [ht a ha]
    ring

lemma chartCoordinateCondition_backward (ε : J.BasisChange Λ') (lam lam' : Fin J.rank → Λ') (h : ∀ l, lam l = ∑ s, ε.matrix s l * lam' s) {t : Λ'}
    (ht : ChartCoordinateCondition J ε.source lam t) : ChartCoordinateCondition J ε.target lam' t := by
  classical
  intro i hi
  let v : Fin J.rank → Λ' := fun a =>
    if HasPositiveSecondDegree J a then shiftedValue J ε.target lam' a - t * lam' a else 0
  have key : ∀ l, ∑ s, ε.matrix s l * v s = ∑ s, ε.matrix s l * (0 : Fin J.rank → Λ') s := by
    intro l
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    by_cases hl : HasPositiveSecondDegree J l
    · have e1 := shiftedValue_transfer ε lam lam' h l
      rw [ht l hl, h l] at e1
      have hsum : ∑ s, ε.matrix s l * v s =
          ∑ s, ε.matrix s l * (shiftedValue J ε.target lam' s - t * lam' s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hm : ε.matrix s l = 0
        · simp [hm]
        · have hs : HasPositiveSecondDegree J s := by
            obtain ⟨n, n', hn⟩ := hl
            exact ⟨n, n', (ε.matrix_degree s l hm).trans hn⟩
          simp only [v, if_pos hs]
      rw [hsum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← e1, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hm : ε.matrix s l = 0
      · simp [hm]
      · have hs : ¬ HasPositiveSecondDegree J s := by
          rintro ⟨n, n', hn⟩
          exact hl ⟨n, n', (ε.matrix_degree s l hm).symm.trans hn⟩
        simp only [v, if_neg hs, mul_zero]
  have hv0 := eq_of_transpose_mul_eq_of_isUnit ε.matrix ε.matrix_unitCoeff v 0 key
  have hi0 := congrFun hv0 i
  simp only [v, if_pos hi, Pi.zero_apply] at hi0
  exact sub_eq_zero.mp hi0

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

attribute [local instance] opModule isCentralScalar_op

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)}
  {w : Fin J.rank → K}

lemma point_ev_eq_of_generators_eq (hJ : Q.IsJetBasis q m κ' J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ' : Type u} [CommRing Λ']
    [IsLocalRing Λ'] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ') (F₁ F₂ : Q.FibrePoint Λ') (l₁ : F₁.LiesOnLevel m) (l₂ : F₂.LiesOnLevel m)
    (o₁ : ∀ c, F₁.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = σ' c)
    (o₂ : ∀ c, F₂.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = σ' c)
    (h : ∀ i, F₁.eval (Q.generator (hJ.1 i)) = F₂.eval (Q.generator (hJ.1 i))) : F₁.eval = F₂.eval := by
  obtain ⟨e, he⟩ := recover_points_from_jets k A K Q q m κ' J w hJ hpres Λ' σ'
  have h12 : e ⟨F₁, l₁, o₁⟩ = e ⟨F₂, l₂, o₂⟩ :=
    jetStructureHom_ext (funext fun i => by rw [he, he]; exact h i)
  have h3 : F₁ = F₂ := congrArg Subtype.val (e.injective h12)
  rw [h3]

lemma exists_point_of_structureHom (hJ : Q.IsJetBasis q m κ' J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ' : Type u} [CommRing Λ']
    [IsLocalRing Λ'] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ') (lam : J.AlgebraPoint Λ' σ') :
    ∃ F : Q.FibrePoint Λ', F.LiesOnLevel m ∧ (∀ c, F.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = σ' c) ∧
      ∀ i, F.eval (Q.generator (hJ.1 i)) = lam.coords i := by
  obtain ⟨e, he⟩ := recover_points_from_jets k A K Q q m κ' J w hJ hpres Λ' σ'
  refine ⟨(e.symm lam).1, (e.symm lam).2.1, (e.symm lam).2.2, fun i => ?_⟩
  rw [← he, Equiv.apply_symm_apply]

lemma exists_structureHom_of_point (hJ : Q.IsJetBasis q m κ' J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ' : Type u} [CommRing Λ']
    [IsLocalRing Λ'] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ') (F : Q.FibrePoint Λ') (l : F.LiesOnLevel m)
    (o : ∀ c, F.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = σ' c) :
    ∃ lam : J.AlgebraPoint Λ' σ', ∀ i, lam.coords i = F.eval (Q.generator (hJ.1 i)) := by
  obtain ⟨e, he⟩ := recover_points_from_jets k A K Q q m κ' J w hJ hpres Λ' σ'
  exact ⟨e ⟨F, l, o⟩, fun i => he _ i⟩

lemma shiftedValue_eq (hJ : Q.IsJetBasis q m κ' J w) {Λ' : Type u} [CommRing Λ'] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ')
    (F : Q.bigradedAlgebra →+* Λ') (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0)
    (hσ : ∀ c, F (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = σ' c)
    (i : Fin J.rank) {n n' : ℕ} (hi : J.degree i = (n, n' + 1)) (hw : w i ∈ Q.piece (n, n' + 1)) :
    shiftedValue J σ' (fun l => F (Q.generator (hJ.1 l))) i = F (Q.generator (Q.piece_step n n' hw)) := by
  have hrep : JetRepresents κ' J w (n + 1, n') (w i) (J.levelMap i) := by
    unfold JetRepresents
    rw [jetCombination_eq_sum_subtype]
    simpa only [jetCoeffLift] using hJ.2.2.2.2 i n n' hi
  rw [eval_bigradedGenerator_of_jetRepresents hJ σ' F hlev hσ (Q.piece_step n n' hw) hrep]
  unfold jetValue shiftedValue
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rfl
  · have h0 : J.levelMap i l = 0 := by
      by_contra hne
      obtain ⟨a, b, ha, hb⟩ := J.levelMap_degree i l hne
      rw [hi, Prod.mk.injEq] at ha
      obtain ⟨h1, h2⟩ := ha
      apply hl
      rw [hb]
      congr 1 <;> omega
    simp [h0]

variable {n₀ n₀' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n₀ + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n₀' + 1))

lemma chartCoordinateCondition_of_chart (hJ : Q.IsJetBasis q m κ' J w) {Λ' : Type u} [CommRing Λ'] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ')
    (Φ : Q.Chart h₁ h₂ →+* Λ')
    (hlev : ∀ a ∈ Q.baseIdeal ^ m, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0)
    (hσ : ∀ c, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = σ' c) :
    ChartCoordinateCondition J σ' (fun l => Φ (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l)))) (Φ (Q.chartParameter h₁ h₂)) := by
  rintro i ⟨n, n', hi⟩
  have hw : w i ∈ Q.piece (n, n' + 1) := hi ▸ hJ.1 i
  have e1 := shiftedValue_eq hJ σ' (Φ.comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))) hlev hσ i hi hw
  simp only [RingHom.comp_apply] at e1
  rw [e1, algebraMap_shift_eq_T_mul Q h₁ h₂ hw, map_mul, bigradedGenerator_congr Q hi.symm rfl hw (hJ.1 i)]

lemma map_T_eq_of_chartCoordinateCondition (hJ : Q.IsJetBasis q m κ' J w) {Λ' : Type u} [CommRing Λ'] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ')
    (Φ : Q.Chart h₁ h₂ →+* Λ')
    (hlev : ∀ a ∈ Q.baseIdeal ^ m, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0)
    (hσ : ∀ c, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = σ' c) {t : Λ'}
    (lam : J.AlgebraPoint Λ' σ') (hlam : ∀ l, lam.coords l = Φ (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l))))
    (ht : ChartCoordinateCondition J σ' lam.coords t) : Φ (Q.chartParameter h₁ h₂) = t := by
  obtain ⟨i, j, ⟨a, ha⟩, ⟨b, hb⟩, hu⟩ := lam.coords_spec
  have hj : HasPositiveSecondDegree J j := ⟨0, b, hb⟩
  have e1 := chartCoordinateCondition_of_chart h₁ h₂ hJ σ' Φ hlev hσ j hj
  have hfun : lam.coords = fun l => Φ (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l))) := funext hlam
  rw [← hfun] at e1
  have e2 := ht j hj
  rw [e1] at e2
  exact (isUnit_of_mul_isUnit_right hu).mul_left_injective e2

lemma map_pow_ideal_eq_zero_of_chart {Λ' : Type u} [CommRing Λ']
    (hCD3 : Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    (Φ : Q.Chart h₁ h₂ →+* Λ') (hT : Φ (Q.chartParameter h₁ h₂) ^ m = 0) :
    ∀ a ∈ Q.baseIdeal ^ m, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 := by
  intro a ha
  have h1 : algebraMap A (Q.Chart h₁ h₂) a ∈ Ideal.span {Q.chartParameter h₁ h₂ ^ m} := by
    have hmem : algebraMap A (Q.Chart h₁ h₂) a ∈ (Q.baseIdeal ^ m).map (algebraMap A (Q.Chart h₁ h₂)) :=
      Ideal.mem_map_of_mem _ ha
    rwa [Ideal.map_pow, hCD3, Ideal.span_singleton_pow] at hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  rw [← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), ← hc, map_mul, map_pow, hT, mul_zero]

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {m : ℕ}

lemma snd_frobenius_lift_eq_zero {Λ N : Type u} [CommRing Λ] [AddCommGroup N] [Module Λ N] {p e : ℕ} (he : 1 ≤ e)
    (hp : (p : Λ) = 0) {κ' : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m}
    (hκ' : ∀ x : A, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e)))
    (G : A →+* TrivSqZeroExt Λ N) (hlev : ∀ a ∈ Q.baseIdeal ^ m, G a = 0)
    (hk : ∀ c : k, (G (algebraMap k A c)).snd = 0) :
    ∀ c, (G (quotientLift _ (κ' c))).snd = 0 := by
  obtain ⟨G', hG'⟩ : ∃ G' : A ⧸ Q.baseIdeal ^ m →+* TrivSqZeroExt Λ N, ∀ a, G' (Ideal.Quotient.mk _ a) = G a :=
    ⟨Ideal.Quotient.lift _ G hlev, fun a => Ideal.Quotient.lift_mk _ _ _⟩
  have hG'q : ∀ y, G (quotientLift _ y) = G' y := by
    intro y
    rw [← hG']
    congr 1
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective y
  have key : ∀ x (hx : x ∈ Algebra.adjoin k (Set.range fun y : A ⧸ Q.baseIdeal => y ^ (p ^ e))),
      (G' (κ' ⟨x, hx⟩)).snd = 0 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hκ' a, hG', map_pow, TrivSqZeroExt.snd_pow, ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, hp,
        zero_pow (by omega), zero_smul]
    | algebraMap r =>
      show (G' (κ' (algebraMap k _ r))).snd = 0
      rw [κ'.commutes, ← Ideal.Quotient.mk_algebraMap, hG']
      exact hk r
    | add x y hx hy ihx ihy =>
      show (G' (κ' (⟨x, hx⟩ + ⟨y, hy⟩))).snd = 0
      rw [map_add, map_add, TrivSqZeroExt.snd_add, ihx, ihy, add_zero]
    | mul x y hx hy ihx ihy =>
      show (G' (κ' (⟨x, hx⟩ * ⟨y, hy⟩))).snd = 0
      rw [map_mul, map_mul, TrivSqZeroExt.snd_mul, ihx, ihy, smul_zero, smul_zero, add_zero]
  intro c
  rw [hG'q]
  exact key c.1 c.2

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

attribute [local instance] opModule isCentralScalar_op

def fstHom (Λ N : Type u) [CommRing Λ] [AddCommGroup N] [Module Λ N] : TrivSqZeroExt Λ N →+* Λ where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' x y := TrivSqZeroExt.fst_mul x y
  map_zero' := rfl
  map_add' _ _ := rfl

def inlHom (Λ N : Type u) [CommRing Λ] [AddCommGroup N] [Module Λ N] : Λ →+* TrivSqZeroExt Λ N :=
  TrivSqZeroExt.inlHom Λ N

lemma inlHom_apply {Λ N : Type u} [CommRing Λ] [AddCommGroup N] [Module Λ N] (a : Λ) :
    inlHom Λ N a = TrivSqZeroExt.inl a := rfl

lemma snd_inl_mul {Λ N : Type u} [CommRing Λ] [AddCommGroup N] [Module Λ N] (a : Λ) (x : TrivSqZeroExt Λ N) :
    (TrivSqZeroExt.inl a * x).snd = a • x.snd := by
  rw [trivSqZeroExt_snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero]

lemma fst_inl_mul {Λ N : Type u} [CommRing Λ] [AddCommGroup N] [Module Λ N] (a : Λ) (x : TrivSqZeroExt Λ N) :
    (TrivSqZeroExt.inl a * x).fst = a * x.fst := by
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]

section

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  (Q : BigradedData A K) {Λ : Type u} [CommRing Λ] {N : Type u} [AddCommGroup N] [Module Λ N]
  {n₀ n₀' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n₀ + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n₀' + 1))

def IsChartDerivation (ψ : Q.Chart h₁ h₂ →+* Λ) (δ : Q.Chart h₁ h₂ → N) : Prop :=
  (∀ a b, δ (a + b) = δ a + δ b) ∧ (∀ a b, δ (a * b) = ψ a • δ b + ψ b • δ a) ∧
  (∀ c : k, δ (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) = 0) ∧ δ (Q.chartParameter h₁ h₂) = 0

variable {k Q h₁ h₂}

noncomputable def derivationHom {ψ : Q.Chart h₁ h₂ →+* Λ} {δ : Q.Chart h₁ h₂ → N} (hδ : IsChartDerivation k Q h₁ h₂ ψ δ) :
    Q.Chart h₁ h₂ →+* TrivSqZeroExt Λ N :=
  trivSqZeroExtHom ψ δ hδ.1 hδ.2.1 (by have := hδ.2.2.1 1; simpa using this)

@[simp] lemma derivationHom_fst {ψ : Q.Chart h₁ h₂ →+* Λ} {δ : Q.Chart h₁ h₂ → N} (hδ : IsChartDerivation k Q h₁ h₂ ψ δ)
    (c : Q.Chart h₁ h₂) : (derivationHom hδ c).fst = ψ c := by
  exact trivSqZeroExtHom_fst ψ δ _ _ _ c

@[simp] lemma derivationHom_snd {ψ : Q.Chart h₁ h₂ →+* Λ} {δ : Q.Chart h₁ h₂ → N} (hδ : IsChartDerivation k Q h₁ h₂ ψ δ)
    (c : Q.Chart h₁ h₂) : (derivationHom hδ c).snd = δ c := by
  exact trivSqZeroExtHom_snd ψ δ _ _ _ c

variable {p e m : ℕ} {κ' : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m}

private lemma f5_kill_pow {Λ' : Type u} [CommRing Λ']
    (hCD3 : Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    (Φ : Q.Chart h₁ h₂ →+* Λ') (hT : Φ (Q.chartParameter h₁ h₂) ^ m = 0) :
    ∀ a ∈ Q.baseIdeal ^ m, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 := by
  intro a ha
  have h1 : algebraMap A (Q.Chart h₁ h₂) a ∈ Ideal.span {Q.chartParameter h₁ h₂ ^ m} := by
    rw [← Ideal.span_singleton_pow, ← hCD3, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h1
  have h2 : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra a) =
      algebraMap A (Q.Chart h₁ h₂) a := rfl
  rw [h2, ← hz, map_mul, map_pow, hT, mul_zero]

lemma derivationHom_properties (he : 1 ≤ e) (hp : (p : Λ) = 0)
    (hκ' : ∀ x : A, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e)))
    (hCD3 : Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    {ψ : Q.Chart h₁ h₂ →+* Λ} (σ : powerSubalgebra k Q.baseIdeal (p ^ e) →+* Λ)
    (hσ : ∀ c, ψ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = σ c)
    {t : Λ} (hψT : ψ (Q.chartParameter h₁ h₂) = t) (ht : t ^ m = 0)
    {δ : Q.Chart h₁ h₂ → N} (hδ : IsChartDerivation k Q h₁ h₂ ψ δ) :
    (∀ a ∈ Q.baseIdeal ^ m, derivationHom hδ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0) ∧
    (∀ c, derivationHom hδ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = TrivSqZeroExt.inl (σ c)) ∧
    derivationHom hδ (Q.chartParameter h₁ h₂) = TrivSqZeroExt.inl t := by
  have hDT : derivationHom hδ (Q.chartParameter h₁ h₂) = TrivSqZeroExt.inl t := by
    ext
    · rw [derivationHom_fst, hψT, TrivSqZeroExt.fst_inl]
    · rw [derivationHom_snd, hδ.2.2.2, TrivSqZeroExt.snd_inl]
  have hlev : ∀ a ∈ Q.baseIdeal ^ m,
      derivationHom hδ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 :=
    f5_kill_pow hCD3 (derivationHom hδ) (by rw [hDT, TrivSqZeroExt.inl_pow, ht, TrivSqZeroExt.inl_zero])
  refine ⟨hlev, fun c => ?_, hDT⟩
  have hsnd := snd_frobenius_lift_eq_zero (k := k) (Q := Q) (m := m) he hp hκ'
    ((derivationHom hδ).comp ((algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)).comp (algebraMap A Q.bigradedAlgebra)))
    hlev (fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply, derivationHom_snd]
      exact hδ.2.2.1 c) c
  rw [RingHom.comp_apply, RingHom.comp_apply] at hsnd
  ext
  · rw [derivationHom_fst, hσ, TrivSqZeroExt.fst_inl]
  · rw [TrivSqZeroExt.snd_inl]
    exact hsnd

lemma isChartDerivation_of_point (ψ : Q.Chart h₁ h₂ →+* Λ) (σ : powerSubalgebra k Q.baseIdeal (p ^ e) →+* Λ) {t : Λ}
    (Φ : Q.Chart h₁ h₂ →+* TrivSqZeroExt Λ N) (hfst : ∀ c, (Φ c).fst = ψ c)
    (hlev : ∀ a ∈ Q.baseIdeal ^ m, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0)
    (hov : ∀ c, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = TrivSqZeroExt.inl (σ c))
    (hT : Φ (Q.chartParameter h₁ h₂) = TrivSqZeroExt.inl t) : IsChartDerivation k Q h₁ h₂ ψ (fun c => (Φ c).snd) := by
  refine ⟨fun a b => by
    show (Φ (a + b)).snd = (Φ a).snd + (Φ b).snd
    rw [RingHom.map_add, TrivSqZeroExt.snd_add], fun a b => ?_, fun c => ?_, ?_⟩
  · show (Φ (a * b)).snd = ψ a • (Φ b).snd + ψ b • (Φ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst a, hfst b, op_smul_eq_smul]
  · have hab : algebraMap k A c - quotientLift _ (κ' (algebraMap k _ c)) ∈ Q.baseIdeal ^ m := by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_algebraMap]
      have h0 : Ideal.Quotient.mk (Q.baseIdeal ^ m) (quotientLift _ (κ' (algebraMap k _ c))) = κ' (algebraMap k _ c) :=
        Function.surjInv_eq Ideal.Quotient.mk_surjective _
      rw [h0, κ'.commutes]
    have e1 : algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c) =
        algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' (algebraMap k _ c)))) +
        algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra
          (algebraMap k A c - quotientLift _ (κ' (algebraMap k _ c)))) := by
      rw [← RingHom.map_add, ← RingHom.map_add, add_sub_cancel]
      rfl
    show (Φ (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c))).snd = 0
    rw [e1, RingHom.map_add, hov, hlev _ hab, add_zero, TrivSqZeroExt.snd_inl]
  · show (Φ (Q.chartParameter h₁ h₂)).snd = 0
    rw [hT, TrivSqZeroExt.snd_inl]

lemma exists_extension_to_chart (ψ : Q.Chart h₁ h₂ →+* Λ) (F : Q.bigradedAlgebra →+* TrivSqZeroExt Λ N)
    (hfst : ∀ z, (F z).fst = ψ (algebraMap Q.bigradedAlgebra _ z)) :
    ∃ Φ : Q.Chart h₁ h₂ →+* TrivSqZeroExt Λ N, (∀ z, Φ (algebraMap Q.bigradedAlgebra _ z) = F z) ∧ ∀ c, (Φ c).fst = ψ c := by
  have hu : IsUnit (F (Q.generator h₁ * Q.generator h₂)) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst]
    exact (IsLocalization.Away.algebraMap_isUnit _).map ψ
  refine ⟨IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu,
    fun z => IsLocalization.Away.lift_eq _ hu z, fun c => ?_⟩
  have h : (fstHom Λ N).comp (IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu) = ψ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
    refine RingHom.ext fun z => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    exact hfst z
  exact DFunLike.congr_fun h c

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

attribute [local instance] opModule isCentralScalar_op

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {p e m : ℕ} {κ' : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m}
  {J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))} {w : Fin J.rank → K}
  {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
  {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} {h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)} {h₂ : a₂ ∈ Q.piece (0, n₁' + 1)}
  {h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)} {h₂' : b₂ ∈ Q.piece (0, n₂' + 1)}

structure ChartsRelatedByJetBasisChange (hJ : Q.IsJetBasis (p ^ e) m κ' J w)
    (ψ : Q.Chart h₁ h₂ →+* Λ) (ψ' : Q.Chart h₁' h₂' →+* Λ) (ε : J.BasisChange Λ) (t : Λ) : Prop where
  presented : Q.IsPresentedInDegree J.degreeBound
  one_le_exponent : 1 ≤ e
  char_eq_zero : (p : Λ) = 0
  frobenius_lift_spec : ∀ x : A, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))
  ideal_map_eq_span_T : Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}
  ideal_map_eq_span_T' : Ideal.map (algebraMap A (Q.Chart h₁' h₂')) Q.baseIdeal = Ideal.span {Q.chartParameter h₁' h₂'}
  source_base_eq : ∀ c, ψ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = ε.source c
  target_base_eq : ∀ c, ψ' (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) = ε.target c
  source_T_eq : ψ (Q.chartParameter h₁ h₂) = t
  target_T_eq : ψ' (Q.chartParameter h₁' h₂') = t
  pow_level_eq_zero : t ^ m = 0
  generators_transform : ∀ l, ψ (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l))) =
    ∑ s, ε.matrix s l * ψ' (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 s)))

def DerivationsRelated (hJ : Q.IsJetBasis (p ^ e) m κ' J w) (ε : J.BasisChange Λ) (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0))
    (h₂ : a₂ ∈ Q.piece (0, n₁' + 1)) (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
    (N : Type u) [AddCommGroup N] [Module Λ N] (δ : Q.Chart h₁ h₂ → N) (δ' : Q.Chart h₁' h₂' → N) : Prop :=
  ∀ l, δ (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l))) = ∑ s, ε.matrix s l • δ' (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 s)))

variable {hJ : Q.IsJetBasis (p ^ e) m κ' J w} {ψ : Q.Chart h₁ h₂ →+* Λ} {ψ' : Q.Chart h₁' h₂' →+* Λ}
  {ε : J.BasisChange Λ} {t : Λ}

lemma fst_sum_basisChange_mul {N : Type u} [AddCommGroup N] [Module Λ N] (l : Fin J.rank) (x : Fin J.rank → TrivSqZeroExt Λ N) :
    (∑ s, (jetBasisChangeMap ε (inlHom Λ N)).matrix s l * x s).fst = ∑ s, ε.matrix s l * (x s).fst := by
  rw [TrivSqZeroExt.fst_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show (TrivSqZeroExt.inl (ε.matrix s l) * x s).fst = _
  rw [fst_inl_mul]

lemma snd_sum_basisChange_mul {N : Type u} [AddCommGroup N] [Module Λ N] (l : Fin J.rank) (x : Fin J.rank → TrivSqZeroExt Λ N) :
    (∑ s, (jetBasisChangeMap ε (inlHom Λ N)).matrix s l * x s).snd = ∑ s, ε.matrix s l • (x s).snd := by
  rw [TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show (TrivSqZeroExt.inl (ε.matrix s l) * x s).snd = _
  rw [snd_inl_mul]

noncomputable def firstPoint {N : Type u} [AddCommGroup N] [Module Λ N] (F : Q.FibrePoint (TrivSqZeroExt Λ N)) : Q.FibrePoint Λ :=
  ⟨(fstHom Λ N).comp F.eval, by
    obtain ⟨n, n', x₁, x₂, g₁, g₂, hu⟩ := F.eval_spec
    exact ⟨n, n', x₁, x₂, g₁, g₂, by simpa using hu.map (fstHom Λ N)⟩⟩

lemma firstPoint_onLevel {N : Type u} [AddCommGroup N] [Module Λ N] (F : Q.FibrePoint (TrivSqZeroExt Λ N))
    (h : F.LiesOnLevel m) : (firstPoint F).LiesOnLevel m := by
  intro a ha
  show (fstHom Λ N) (F.eval _) = 0
  rw [h a ha, map_zero]

lemma firstPoint_frobenius {N : Type u} [AddCommGroup N] [Module Λ N] (F : Q.FibrePoint (TrivSqZeroExt Λ N))
    (σ : powerSubalgebra k Q.baseIdeal (p ^ e) →+* Λ) (h : ∀ c, F.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = ((inlHom Λ N).comp σ) c) :
    ∀ c, (firstPoint F).eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))) = σ c := by
  intro c
  show (fstHom Λ N) (F.eval _) = σ c
  rw [h c]
  rfl

lemma source_kills_pow_ideal (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) : ∀ a ∈ Q.baseIdeal ^ m, ψ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 := by
  exact f5_kill_pow S.ideal_map_eq_span_T ψ (by rw [S.source_T_eq, S.pow_level_eq_zero])

lemma target_kills_pow_ideal (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) :
    ∀ a ∈ Q.baseIdeal ^ m, ψ' (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 := by
  exact f5_kill_pow S.ideal_map_eq_span_T' ψ' (by rw [S.target_T_eq, S.pow_level_eq_zero])

theorem exists_rel_forward (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) (N : Type u) [AddCommGroup N] [Module Λ N]
    (δ : Q.Chart h₁ h₂ → N) (hδ : IsChartDerivation k Q h₁ h₂ ψ δ) :
    ∃ δ' : Q.Chart h₁' h₂' → N, IsChartDerivation k Q h₁' h₂' ψ' δ' ∧ DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ δ' := by
  haveI : IsLocalRing (TrivSqZeroExt Λ N) := isLocalRing_trivSqZeroExt
  obtain ⟨hlev, hov, hTt⟩ := derivationHom_properties S.one_le_exponent S.char_eq_zero S.frobenius_lift_spec
    S.ideal_map_eq_span_T ε.source S.source_base_eq S.source_T_eq S.pow_level_eq_zero hδ
  obtain ⟨lam, hlam⟩ := exists_structureHom_of_point hJ S.presented (jetBasisChangeMap ε (inlHom Λ N)).source
    (pointOfChartHom Q h₁ h₂ (derivationHom hδ)) hlev hov
  obtain ⟨lam', hrel, -⟩ := existsUnique_transport_of_jetBasisChange _ J _ (jetBasisChangeMap ε (inlHom Λ N)) lam
  obtain ⟨F', hF'lev, hF'ov, hF'gen⟩ := exists_point_of_structureHom hJ S.presented
    (jetBasisChangeMap ε (inlHom Λ N)).target lam'
  have hfst_gen : ∀ s, (lam'.coords s).fst = ψ' (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s))) := by
    have key : ∀ l, ∑ s, ε.matrix s l * (lam'.coords s).fst =
        ∑ s, ε.matrix s l * ψ' (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s))) := by
      intro l
      rw [← fst_sum_basisChange_mul (ε := ε) (N := N) l lam'.coords, ← hrel l, hlam l, ← S.generators_transform l]
      exact derivationHom_fst hδ _
    exact fun s => congrFun (eq_of_transpose_mul_eq_of_isUnit ε.matrix ε.matrix_unitCoeff _ _ key) s
  have hpt : (firstPoint F').eval = (pointOfChartHom Q h₁' h₂' ψ').eval := by
    refine point_ev_eq_of_generators_eq hJ S.presented ε.target (firstPoint F') (pointOfChartHom Q h₁' h₂' ψ')
      (firstPoint_onLevel F' hF'lev) (target_kills_pow_ideal S) (firstPoint_frobenius F' ε.target hF'ov)
      S.target_base_eq ?_
    intro i
    show (F'.eval _).fst = ψ' _
    rw [hF'gen i]
    exact hfst_gen i
  obtain ⟨Φ', hΦ'F, hΦ'fst⟩ := exists_extension_to_chart ψ' F'.eval (fun z => RingHom.congr_fun hpt z)
  have hlev' : ∀ a ∈ Q.baseIdeal ^ m,
      Φ' (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 := by
    intro a ha
    rw [hΦ'F]
    exact hF'lev a ha
  have hov' : ∀ c, Φ' (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) =
      TrivSqZeroExt.inl (ε.target c) := by
    intro c
    rw [hΦ'F]
    exact hF'ov c
  have hT' : Φ' (Q.chartParameter h₁' h₂') = TrivSqZeroExt.inl t := by
    refine map_T_eq_of_chartCoordinateCondition h₁' h₂' hJ (jetBasisChangeMap ε (inlHom Λ N)).target Φ' hlev' hov'
      lam' (fun l => by rw [hΦ'F]; exact (hF'gen l).symm) ?_
    refine chartCoordinateCondition_backward (jetBasisChangeMap ε (inlHom Λ N)) lam.coords lam'.coords hrel ?_
    have h0 := chartCoordinateCondition_of_chart h₁ h₂ hJ (jetBasisChangeMap ε (inlHom Λ N)).source
      (derivationHom hδ) hlev hov
    rw [hTt] at h0
    have hc : (fun l => derivationHom hδ (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l)))) = lam.coords :=
      funext fun l => (hlam l).symm
    rw [hc] at h0
    exact h0
  refine ⟨fun c => (Φ' c).snd, isChartDerivation_of_point ψ' ε.target Φ' hΦ'fst hlev' hov' hT', ?_⟩
  intro l
  have e1 := hrel l
  rw [hlam l] at e1
  have e2 := congrArg TrivSqZeroExt.snd e1
  rw [snd_sum_basisChange_mul (ε := ε) (N := N) l lam'.coords] at e2
  rw [← derivationHom_snd hδ]
  refine e2.trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [← hF'gen s, ← hΦ'F]

theorem exists_rel_backward (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) (N : Type u) [AddCommGroup N] [Module Λ N]
    (δ' : Q.Chart h₁' h₂' → N) (hδ' : IsChartDerivation k Q h₁' h₂' ψ' δ') :
    ∃ δ : Q.Chart h₁ h₂ → N, IsChartDerivation k Q h₁ h₂ ψ δ ∧ DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ δ' := by
  haveI : IsLocalRing (TrivSqZeroExt Λ N) := isLocalRing_trivSqZeroExt
  obtain ⟨hlev', hov', hTt'⟩ := derivationHom_properties S.one_le_exponent S.char_eq_zero S.frobenius_lift_spec
    S.ideal_map_eq_span_T' ε.target S.target_base_eq S.target_T_eq S.pow_level_eq_zero hδ'
  obtain ⟨lam', hlam'⟩ := exists_structureHom_of_point hJ S.presented (jetBasisChangeMap ε (inlHom Λ N)).target
    (pointOfChartHom Q h₁' h₂' (derivationHom hδ')) hlev' hov'
  obtain ⟨lam0, hlam0⟩ := exists_structureHom_of_point hJ S.presented ε.source (pointOfChartHom Q h₁ h₂ ψ)
    (source_kills_pow_ideal S) S.source_base_eq
  obtain ⟨i, j, hi, hj, hu⟩ := lam0.coords_spec
  have hfst' : ∀ s, (lam'.coords s).fst = ψ' (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s))) := by
    intro s
    rw [hlam' s]
    exact derivationHom_fst hδ' _
  have hsum : ∀ l, (∑ s, (jetBasisChangeMap ε (inlHom Λ N)).matrix s l * lam'.coords s).fst =
      ψ (algebraMap _ (Q.Chart h₁ h₂) (Q.generator (hJ.1 l))) := by
    intro l
    rw [fst_sum_basisChange_mul (ε := ε) (N := N) l lam'.coords, S.generators_transform l]
    exact Finset.sum_congr rfl fun s _ => by rw [hfst' s]
  have hu' : IsUnit (ψ (algebraMap _ (Q.Chart h₁ h₂) (Q.generator (hJ.1 i))) *
      ψ (algebraMap _ (Q.Chart h₁ h₂) (Q.generator (hJ.1 j)))) := by
    have h := hu
    rw [hlam0 i, hlam0 j] at h
    exact h
  let lam := pullStructureHom (jetBasisChangeMap ε (inlHom Λ N)) lam' ⟨i, j, hi, hj, by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_mul, hsum i, hsum j]
    exact hu'⟩
  have hrel : ∀ l, lam.coords l = ∑ s, (jetBasisChangeMap ε (inlHom Λ N)).matrix s l * lam'.coords s :=
    fun l => rfl
  obtain ⟨F, hFlev, hFov, hFgen⟩ := exists_point_of_structureHom hJ S.presented
    (jetBasisChangeMap ε (inlHom Λ N)).source lam
  have hpt : (firstPoint F).eval = (pointOfChartHom Q h₁ h₂ ψ).eval := by
    refine point_ev_eq_of_generators_eq hJ S.presented ε.source (firstPoint F) (pointOfChartHom Q h₁ h₂ ψ)
      (firstPoint_onLevel F hFlev) (source_kills_pow_ideal S) (firstPoint_frobenius F ε.source hFov)
      S.source_base_eq ?_
    intro l
    show (F.eval _).fst = ψ _
    rw [hFgen l, hrel l]
    exact hsum l
  obtain ⟨Φ, hΦF, hΦfst⟩ := exists_extension_to_chart ψ F.eval (fun z => RingHom.congr_fun hpt z)
  have hlev : ∀ a ∈ Q.baseIdeal ^ m,
      Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra a)) = 0 := by
    intro a ha
    rw [hΦF]
    exact hFlev a ha
  have hov : ∀ c, Φ (algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c)))) =
      TrivSqZeroExt.inl (ε.source c) := by
    intro c
    rw [hΦF]
    exact hFov c
  have hT : Φ (Q.chartParameter h₁ h₂) = TrivSqZeroExt.inl t := by
    refine map_T_eq_of_chartCoordinateCondition h₁ h₂ hJ (jetBasisChangeMap ε (inlHom Λ N)).source Φ hlev hov
      lam (fun l => by rw [hΦF]; exact (hFgen l).symm) ?_
    refine chartCoordinateCondition_forward (jetBasisChangeMap ε (inlHom Λ N)) lam.coords lam'.coords hrel ?_
    have h0 := chartCoordinateCondition_of_chart h₁' h₂' hJ (jetBasisChangeMap ε (inlHom Λ N)).target
      (derivationHom hδ') hlev' hov'
    rw [hTt'] at h0
    have hc : (fun l => derivationHom hδ' (algebraMap Q.bigradedAlgebra _ (Q.generator (hJ.1 l)))) = lam'.coords :=
      funext fun l => (hlam' l).symm
    rw [hc] at h0
    exact h0
  refine ⟨fun c => (Φ c).snd, isChartDerivation_of_point ψ ε.source Φ hΦfst hlev hov hT, ?_⟩
  intro l
  show (Φ _).snd = _
  rw [hΦF, hFgen l, hrel l, snd_sum_basisChange_mul (ε := ε) (N := N) l lam'.coords]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hlam' s]
  exact congrArg (ε.matrix s l • ·) (derivationHom_snd hδ' _)

private lemma f6_eq_of_sum_smul_eq {Λ N : Type u} [CommRing Λ] [AddCommGroup N] [Module Λ N] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) Λ) (hG : IsUnit G) (x y : Fin n → N)
    (h : ∀ l, ∑ s, G s l • x s = ∑ s, G s l • y s) : x = y := by
  have hz : ∀ l, ∑ s, G s l • (x s - y s) = 0 := fun l => by
    simp only [smul_sub, Finset.sum_sub_distrib, h l, sub_self]
  have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG)
  funext r
  have key : x r - y r = ∑ l, G⁻¹ l r • ∑ s, G s l • (x s - y s) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ s, ∑ l, G⁻¹ l r * G s l = (1 : Matrix (Fin n) (Fin n) Λ) s r := fun s => by
      rw [← hGinv, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp_rw [hc, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← sub_eq_zero, key]
  simp [hz]

theorem eq_of_rel_of_rel_right (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) (N : Type u) [AddCommGroup N] [Module Λ N]
    (δ : Q.Chart h₁ h₂ → N) (δ₁ δ₂ : Q.Chart h₁' h₂' → N) (_hδ : IsChartDerivation k Q h₁ h₂ ψ δ)
    (hδ₁ : IsChartDerivation k Q h₁' h₂' ψ' δ₁) (hδ₂ : IsChartDerivation k Q h₁' h₂' ψ' δ₂)
    (r₁ : DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ δ₁) (r₂ : DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ δ₂) : δ₁ = δ₂ := by
  haveI : IsLocalRing (TrivSqZeroExt Λ N) := isLocalRing_trivSqZeroExt
  have hgen : ∀ s, δ₁ (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s))) =
      δ₂ (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s))) := by
    have h := f6_eq_of_sum_smul_eq ε.matrix ε.matrix_unitCoeff
      (fun s => δ₁ (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s))))
      (fun s => δ₂ (algebraMap _ (Q.Chart h₁' h₂') (Q.generator (hJ.1 s)))) (fun l => (r₁ l).symm.trans (r₂ l))
    exact fun s => congrFun h s
  obtain ⟨hlev₁, hov₁, -⟩ := derivationHom_properties S.one_le_exponent S.char_eq_zero S.frobenius_lift_spec
    S.ideal_map_eq_span_T' ε.target S.target_base_eq S.target_T_eq S.pow_level_eq_zero hδ₁
  obtain ⟨hlev₂, hov₂, -⟩ := derivationHom_properties S.one_le_exponent S.char_eq_zero S.frobenius_lift_spec
    S.ideal_map_eq_span_T' ε.target S.target_base_eq S.target_T_eq S.pow_level_eq_zero hδ₂
  have hpt := point_ev_eq_of_generators_eq hJ S.presented (jetBasisChangeMap ε (inlHom Λ N)).target
    (pointOfChartHom Q h₁' h₂' (derivationHom hδ₁)) (pointOfChartHom Q h₁' h₂' (derivationHom hδ₂))
    hlev₁ hlev₂ hov₁ hov₂ (fun s => by
      show derivationHom hδ₁ _ = derivationHom hδ₂ _
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [derivationHom_fst, derivationHom_fst]
      · rw [derivationHom_snd, derivationHom_snd]
        exact hgen s)
  have hΦ : derivationHom hδ₁ = derivationHom hδ₂ :=
    IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁' * Q.generator h₂')) hpt
  funext c
  rw [← derivationHom_snd hδ₁ c, ← derivationHom_snd hδ₂ c, hΦ]

theorem eq_of_rel_of_rel_left (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) (N : Type u) [AddCommGroup N] [Module Λ N]
    (δ₁ δ₂ : Q.Chart h₁ h₂ → N) (δ' : Q.Chart h₁' h₂' → N) (hδ₁ : IsChartDerivation k Q h₁ h₂ ψ δ₁)
    (hδ₂ : IsChartDerivation k Q h₁ h₂ ψ δ₂)
    (r₁ : DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ₁ δ') (r₂ : DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ₂ δ') : δ₁ = δ₂ := by
  haveI : IsLocalRing (TrivSqZeroExt Λ N) := isLocalRing_trivSqZeroExt
  have hgen : ∀ l, δ₁ (algebraMap _ (Q.Chart h₁ h₂) (Q.generator (hJ.1 l))) =
      δ₂ (algebraMap _ (Q.Chart h₁ h₂) (Q.generator (hJ.1 l))) := fun l => (r₁ l).trans (r₂ l).symm
  obtain ⟨hlev₁, hov₁, -⟩ := derivationHom_properties S.one_le_exponent S.char_eq_zero S.frobenius_lift_spec
    S.ideal_map_eq_span_T ε.source S.source_base_eq S.source_T_eq S.pow_level_eq_zero hδ₁
  obtain ⟨hlev₂, hov₂, -⟩ := derivationHom_properties S.one_le_exponent S.char_eq_zero S.frobenius_lift_spec
    S.ideal_map_eq_span_T ε.source S.source_base_eq S.source_T_eq S.pow_level_eq_zero hδ₂
  have hpt := point_ev_eq_of_generators_eq hJ S.presented (jetBasisChangeMap ε (inlHom Λ N)).source
    (pointOfChartHom Q h₁ h₂ (derivationHom hδ₁)) (pointOfChartHom Q h₁ h₂ (derivationHom hδ₂))
    hlev₁ hlev₂ hov₁ hov₂ (fun l => by
      show derivationHom hδ₁ _ = derivationHom hδ₂ _
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [derivationHom_fst, derivationHom_fst]
      · rw [derivationHom_snd, derivationHom_snd]
        exact hgen l)
  have hΦ : derivationHom hδ₁ = derivationHom hδ₂ :=
    IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) hpt
  funext c
  rw [← derivationHom_snd hδ₁ c, ← derivationHom_snd hδ₂ c, hΦ]

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open scoped Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

lemma isRelativeDerivation_polynomial_iff {k : Type u} [Field k] {C Λ N : Type u} [CommRing C] [CommRing Λ] [AddCommGroup N]
    [Module Λ N] [Algebra C Λ] [Algebra k C] [Algebra k[X] C] (T : C)
    (hX : ∀ r, algebraMap k[X] C r = Polynomial.aeval T r) (δ : C → N) :
    IsRelativeDerivation k[X] (Λ := Λ) δ ↔ (∀ a b, δ (a + b) = δ a + δ b) ∧
      (∀ a b, δ (a * b) = algebraMap C Λ a • δ b + algebraMap C Λ b • δ a) ∧
      (∀ c : k, δ (algebraMap k C c) = 0) ∧ δ T = 0 := by
  constructor
  · rintro ⟨hadd, hmul, hr⟩
    refine ⟨hadd, hmul, fun c => ?_, ?_⟩
    · have h := hr (Polynomial.C c)
      rwa [hX, Polynomial.aeval_C] at h
    · have h := hr Polynomial.X
      rwa [hX, Polynomial.aeval_X] at h
  · rintro ⟨hadd, hmul, hk, hT⟩
    refine ⟨hadd, hmul, fun r => ?_⟩
    rw [hX]
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hadd, hp, hq, add_zero]
    | monomial n a =>
      induction n with
      | zero => rw [Polynomial.monomial_zero_left, Polynomial.aeval_C]; exact hk a
      | succ n ih =>
        have e : Polynomial.monomial (n + 1) a = Polynomial.monomial n a * Polynomial.X := by
          rw [Polynomial.X, Polynomial.monomial_mul_monomial, mul_one]
        rw [e, map_mul, hmul, ih, Polynomial.aeval_X, hT, smul_zero, smul_zero, add_zero]

lemma isLocalRing_arcRing {κ : Type u} [Field κ] : IsLocalRing (HahnRing κ) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have hlt : ∀ x : HahnRing κ, x ∈ nonunits (HahnRing κ) → hahnNorm x < 1 := fun x hx =>
    lt_of_le_of_ne (hahnNorm_le_one x) fun h1 => hx (isUnit_iff_hahnNorm_eq_one.mpr h1)
  intro hu
  have := (hahnNorm_add_le_max a b).trans_lt (max_lt (hlt a ha) (hlt b hb))
  exact absurd (isUnit_iff_hahnNorm_eq_one.mp hu) this.ne

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {p e m : ℕ} {κ' : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m}
  {J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))} {w : Fin J.rank → K}
  {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
  {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} {h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)} {h₂ : a₂ ∈ Q.piece (0, n₁' + 1)}
  {h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)} {h₂' : b₂ ∈ Q.piece (0, n₂' + 1)}
  {hJ : Q.IsJetBasis (p ^ e) m κ' J w} {ψ : Q.Chart h₁ h₂ →+* Λ} {ψ' : Q.Chart h₁' h₂' →+* Λ}
  {ε : J.BasisChange Λ} {t : Λ}

lemma finite_kaehlerDifferential_chart [Algebra.FiniteType k A] (hfg : Q.bigradedAlgebra.FG) {n n' : ℕ} {x₁ x₂ : K} (g₁ : x₁ ∈ Q.piece (n + 1, 0))
    (g₂ : x₂ ∈ Q.piece (0, n' + 1)) [Algebra k (Q.Chart g₁ g₂)] [Algebra k[X] (Q.Chart g₁ g₂)]
    (hk : ∀ c, algebraMap k (Q.Chart g₁ g₂) c = algebraMap A _ (algebraMap k A c))
    (hX : ∀ r, algebraMap k[X] (Q.Chart g₁ g₂) r = Polynomial.aeval (Q.chartParameter g₁ g₂) r) :
    Module.Finite (Q.Chart g₁ g₂) (Ω[Q.Chart g₁ g₂⁄k[X]]) := by
  have h1 : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have h2 : (algebraMap A Q.bigradedAlgebra).FiniteType :=
    RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType _).mp hfg)
  have h3 : (algebraMap Q.bigradedAlgebra (Q.Chart g₁ g₂)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (Q.generator g₁ * Q.generator g₂)) _)
  have h4 : (algebraMap k (Q.Chart g₁ g₂)).FiniteType := by
    have e : algebraMap k (Q.Chart g₁ g₂) =
        (algebraMap Q.bigradedAlgebra (Q.Chart g₁ g₂)).comp ((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A)) := by
      ext c
      rw [hk, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart g₁ g₂)]
      rfl
    rw [e]
    exact h3.comp (h2.comp h1)
  haveI : Algebra.FiniteType k (Q.Chart g₁ g₂) := RingHom.finiteType_algebraMap.mp h4
  haveI : IsScalarTower k k[X] (Q.Chart g₁ g₂) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hX, ← Polynomial.C_eq_algebraMap, Polynomial.aeval_C]
  haveI : Algebra.FiniteType k[X] (Q.Chart g₁ g₂) := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  infer_instance

theorem chartFittingIdeal_map_eq [Algebra.FiniteType k A] (hfg : Q.bigradedAlgebra.FG) (S : ChartsRelatedByJetBasisChange hJ ψ ψ' ε t) (D : ℕ) :
    (chartFittingIdeal k Q h₁ h₂ D).map ψ = (chartFittingIdeal k Q h₁' h₂' D).map ψ' := by
  letI iK : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI iX : Algebra k[X] (Q.Chart h₁ h₂) := (Polynomial.aeval (R := k) (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  letI iK' : Algebra k (Q.Chart h₁' h₂') := ((algebraMap A (Q.Chart h₁' h₂')).comp (algebraMap k A)).toAlgebra
  letI iX' : Algebra k[X] (Q.Chart h₁' h₂') := (Polynomial.aeval (R := k) (Q.chartParameter h₁' h₂')).toRingHom.toAlgebra
  letI iL : Algebra (Q.Chart h₁ h₂) Λ := ψ.toAlgebra
  letI iL' : Algebra (Q.Chart h₁' h₂') Λ := ψ'.toAlgebra
  have eL : chartFittingIdeal k Q h₁ h₂ D = fittingIdeal (Q.Chart h₁ h₂) (Ω[Q.Chart h₁ h₂⁄k[X]]) D := rfl
  have eR : chartFittingIdeal k Q h₁' h₂' D = fittingIdeal (Q.Chart h₁' h₂') (Ω[Q.Chart h₁' h₂'⁄k[X]]) D := rfl
  have finL : Module.Finite (Q.Chart h₁ h₂) (Ω[Q.Chart h₁ h₂⁄k[X]]) :=
    finite_kaehlerDifferential_chart hfg h₁ h₂ (fun _ => rfl) (fun _ => rfl)
  have finR : Module.Finite (Q.Chart h₁' h₂') (Ω[Q.Chart h₁' h₂'⁄k[X]]) :=
    finite_kaehlerDifferential_chart hfg h₁' h₂' (fun _ => rfl) (fun _ => rfl)
  have hbc := fittingIdeal_baseChange
  unfold FittingIdealBaseChange at hbc
  have bL := hbc (Q.Chart h₁ h₂) Λ (Ω[Q.Chart h₁ h₂⁄k[X]]) D finL
  have bR := hbc (Q.Chart h₁' h₂') Λ (Ω[Q.Chart h₁' h₂'⁄k[X]]) D finR
  have convL : ∀ (N : Type u) [AddCommGroup N] [Module Λ N] (δ : Q.Chart h₁ h₂ → N),
      IsRelativeDerivation k[X] (Λ := Λ) δ ↔ IsChartDerivation k Q h₁ h₂ ψ δ :=
    fun N _ _ δ => isRelativeDerivation_polynomial_iff (Q.chartParameter h₁ h₂) (fun _ => rfl) δ
  have convR : ∀ (N : Type u) [AddCommGroup N] [Module Λ N] (δ : Q.Chart h₁' h₂' → N),
      IsRelativeDerivation k[X] (Λ := Λ) δ ↔ IsChartDerivation k Q h₁' h₂' ψ' δ :=
    fun N _ _ δ => isRelativeDerivation_polynomial_iff (Q.chartParameter h₁' h₂') (fun _ => rfl) δ
  have key := fittingIdeal_map_eq_of_rel (R := k[X]) (R' := k[X]) (C := Q.Chart h₁ h₂) (C' := Q.Chart h₁' h₂') (Λ := Λ)
    (fun N _ _ δ δ' => DerivationsRelated hJ ε h₁ h₂ h₁' h₂' N δ δ')
    (fun N _ _ δ hδ => by
      obtain ⟨δ', hδ', r⟩ := exists_rel_forward S N δ ((convL N δ).mp hδ)
      exact ⟨δ', (convR N δ').mpr hδ', r⟩)
    (fun N _ _ δ' hδ' => by
      obtain ⟨δ, hδ, r⟩ := exists_rel_backward S N δ' ((convR N δ').mp hδ')
      exact ⟨δ, (convL N δ).mpr hδ, r⟩)
    (fun N _ _ δ δ₁ δ₂ hδ hδ₁ hδ₂ r₁ r₂ =>
      eq_of_rel_of_rel_right S N δ δ₁ δ₂ ((convL N δ).mp hδ) ((convR N δ₁).mp hδ₁) ((convR N δ₂).mp hδ₂) r₁ r₂)
    (fun N _ _ δ₁ δ₂ δ' hδ₁ hδ₂ _ r₁ r₂ =>
      eq_of_rel_of_rel_left S N δ₁ δ₂ δ' ((convL N δ₁).mp hδ₁) ((convL N δ₂).mp hδ₂) r₁ r₂)
    (fun N N' _ _ _ _ f δ δ' r l => by
      simp only [Function.comp_apply, r l, map_sum, map_smul])
    D
  rw [eL, eR]
  change Ideal.map (algebraMap (Q.Chart h₁ h₂) Λ) _ = Ideal.map (algebraMap (Q.Chart h₁' h₂') Λ) _
  rw [← bL, ← bR]
  exact key

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

open scoped Polynomial

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals

theorem fittingValueAtArc_eq_of_jetBasisChange : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueInvariantUnderJetBasisChange.{u} := by
  unfold FittingValueInvariantUnderJetBasisChange
  intro k _ _ p _ _ κ _ _ A K _ _ _ _ _ Q e m κ' J w hJ hpres hfg _hrad _hm he _hprime _hsm hκ' hCD3 D P P' t₀ _hk _hk' hP hP'
    _ht0 ht1 _hdiv _hdiv' m' hm' ε hsrc htgt hgen n₁ n₁' n₂ n₂' a₁ a₂ b₁ b₂ h₁ h₂ h₁' h₂' hu hu'
  show max (idealNorm (P'.toChart h₁' h₂' hu') (chartFittingIdeal k Q h₁' h₂' D)) (hahnNorm t₀ ^ m') =
    max (idealNorm (P.toChart h₁ h₂ hu) (chartFittingIdeal k Q h₁ h₂ D)) (hahnNorm t₀ ^ m')
  rcases Nat.eq_zero_or_pos m' with h0 | hpos
  · subst h0
    have hle : ∀ {C : Type u} [CommRing C] (φ : C →+* HahnRing κ) (I : Ideal C), idealNorm φ I ≤ 1 :=
      fun φ I => idealNorm_le φ I fun f _ => hahnNorm_le_one _
    rw [pow_zero, max_eq_right (hle _ _), max_eq_right (hle _ _)]
  · haveI : IsLocalRing (HahnRing κ) := isLocalRing_arcRing
    have hne : Ideal.span {t₀ ^ m'} ≠ ⊤ := by
      intro htop
      rw [Ideal.span_singleton_eq_top, isUnit_iff_hahnNorm_eq_one, ChartFittingIdeals.norm_pow] at htop
      have : hahnNorm t₀ ^ m' < 1 := pow_lt_one₀ (hahnNorm_nonneg _) ht1 hpos.ne'
      exact absurd htop this.ne
    haveI : Nontrivial (HahnRing κ ⧸ Ideal.span {t₀ ^ m'}) := Ideal.Quotient.nontrivial_iff.mpr hne
    haveI : IsLocalRing (HahnRing κ ⧸ Ideal.span {t₀ ^ m'}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hpk : ((p : ℕ) : κ) = 0 := by
      rw [← map_natCast (algebraMap k κ), CharP.cast_eq_zero, map_zero]
    have hpH : ((p : ℕ) : HahnRing κ) = 0 := by
      rw [← map_natCast (HahnSeries.C (Γ := NNReal) (R := κ)) p, hpk, map_zero]
    let S : ChartsRelatedByJetBasisChange hJ ((Ideal.Quotient.mk (Ideal.span {t₀ ^ m'})).comp (P.toChart h₁ h₂ hu))
        ((Ideal.Quotient.mk (Ideal.span {t₀ ^ m'})).comp (P'.toChart h₁' h₂' hu')) ε
        (Ideal.Quotient.mk (Ideal.span {t₀ ^ m'}) t₀) :=
      { presented := hpres
        one_le_exponent := he
        char_eq_zero := by rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {t₀ ^ m'})), hpH, map_zero]
        frobenius_lift_spec := hκ'
        ideal_map_eq_span_T := hCD3 _ _ _ _ h₁ h₂
        ideal_map_eq_span_T' := hCD3 _ _ _ _ h₁' h₂'
        source_base_eq := fun c => by
          rw [RingHom.comp_apply, toChart_algebraMap Q h₁ h₂ P hu, hsrc c]
        target_base_eq := fun c => by
          rw [RingHom.comp_apply, toChart_algebraMap Q h₁' h₂' P' hu', htgt c]
        source_T_eq := by rw [RingHom.comp_apply, toChart_coordinate Q h₁ h₂ P hu hP]
        target_T_eq := by rw [RingHom.comp_apply, toChart_coordinate Q h₁' h₂' P' hu' hP']
        pow_level_eq_zero := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact pow_dvd_pow t₀ hm'
        generators_transform := fun l => by
          simp only [RingHom.comp_apply, toChart_algebraMap Q h₁ h₂ P hu, toChart_algebraMap Q h₁' h₂' P' hu']
          exact hgen l }
    exact max_idealNorm_eq _ _ t₀ m' _ _ (chartFittingIdeal_map_eq hfg S D)

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

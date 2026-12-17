import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.Dilatation
import Desingularization.FunctorialResolution.FormalTubes.NewtonConditions
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

def IntegrallyClosedAtParameter {S : Type u} [CommRing S] (t : S) : Prop :=
  ∀ (b : S) (j n : ℕ) (c : Fin n → S),
    b ^ n + ∑ i : Fin n, c i * t ^ (j * (i.1 + 1)) * b ^ (n - 1 - i.1) = 0 → t ^ j ∣ b

noncomputable abbrev fittingIdealOfFamily {k B : Type u} [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) : Ideal B :=
  letI := polynomialAlgebraOf (k := k) F.parameter
  fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension

def ParameterCompletionProperties : Prop :=
  ∀ (S : Type u) [CommRing S] (t : S), t ∈ nonZeroDivisors S →
    IsAdicCompleteNonZeroDivisor (ParameterCompletion S t) (algebraMap S (ParameterCompletion S t) t) ∧
    (∀ (n : ℕ) (x : ParameterCompletion S t), ∃ s : S, algebraMap S (ParameterCompletion S t) t ^ n ∣ x - algebraMap S (ParameterCompletion S t) s) ∧
    (∀ (n : ℕ) (s : S), algebraMap S (ParameterCompletion S t) t ^ n ∣ algebraMap S (ParameterCompletion S t) s → t ^ n ∣ s) ∧
    ∀ (Q : Type u) [CommRing Q] (f : S →+* Q), IsAdicComplete (Ideal.span {f t}) Q →
      ∃ f' : ParameterCompletion S t →+* Q, f'.comp (algebraMap S (ParameterCompletion S t)) = f

def CompletionIntegrallyClosedAtParameter : Prop :=
  ∀ (S : Type u) [CommRing S] (t : S), t ∈ nonZeroDivisors S → IntegrallyClosedAtParameter t →
    IntegrallyClosedAtParameter (algebraMap S (ParameterCompletion S t) t)

def TaylorUniqueness : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] (T : A) (R : ℕ) (y : Fin R → A),
    @Algebra.Etale (MvPolynomial (Fin (R + 1)) k) A _ _
      (MvPolynomial.aeval (Fin.cons T y : Fin (R + 1) → A)).toRingHom.toAlgebra →
    ∀ (S : Type u) [CommRing S] (f f' : A →+* S), IsHausdorff (Ideal.span {f T}) S → f T = f' T →
      (∀ r : k, f (algebraMap k A r) = f' (algebraMap k A r)) → (∀ i, f (y i) = f' (y i)) →
      (∀ a, f T ∣ f a - f' a) → f = f'

def AmbientChartLifting : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (δ : A) (R : Type u) [CommRing R] (y : A →+* R),
    y E.parameter ∈ nonZeroDivisors R → IntegrallyClosedAtParameter (y E.parameter) →
    (∀ a ∈ E.vanishingIdeal M₄, y E.parameter ^ M₄ ∣ y a) → (∀ a ∈ E.jacobianIdeal N, y δ ∣ y a) → (∀ a ∈ E.newtonIdeal N, y E.parameter ^ M * y δ ∣ y a) →
    ∃ β : E.ambientChart N M₄ M δ →+* R, β.comp (algebraMap A (E.ambientChart N M₄ M δ)) = y

def FittingChartLifting : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (δ : A) (R : Type u) [CommRing R] (β : B →+* R),
    β F.parameter ∈ nonZeroDivisors R → IntegrallyClosedAtParameter (β F.parameter) → (∀ f ∈ fittingIdealOfFamily F, β (E.restriction δ) ∣ β f) →
    ∃ α : E.fittingChart δ →+* R, α.comp (algebraMap B (E.fittingChart δ)) = β

def AmbientChartProperties : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (δ : A),
    algebraMap A (E.ambientChart N M₄ M δ) E.parameter ∈ nonZeroDivisors (E.ambientChart N M₄ M δ) ∧
    IntegrallyClosedAtParameter (algebraMap A (E.ambientChart N M₄ M δ) E.parameter) ∧
    (∀ a ∈ E.vanishingIdeal M₄, algebraMap A (E.ambientChart N M₄ M δ) E.parameter ^ M₄ ∣ algebraMap A (E.ambientChart N M₄ M δ) a) ∧
    (∀ a ∈ E.jacobianIdeal N, algebraMap A (E.ambientChart N M₄ M δ) δ ∣ algebraMap A (E.ambientChart N M₄ M δ) a) ∧
    (∀ a ∈ E.newtonIdeal N, algebraMap A (E.ambientChart N M₄ M δ) E.parameter ^ M * algebraMap A (E.ambientChart N M₄ M δ) δ ∣
      algebraMap A (E.ambientChart N M₄ M δ) a) ∧
    ∀ b : E.ambientChart N M₄ M δ, ∃ (a : A) (m : ℕ),
      algebraMap A (E.ambientChart N M₄ M δ) (E.parameter * δ) ^ m * b = algebraMap A (E.ambientChart N M₄ M δ) a

def FittingChartProperties : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (δ : A),
    (∀ f ∈ fittingIdealOfFamily F, algebraMap B (E.fittingChart δ) (E.restriction δ) ∣ algebraMap B (E.fittingChart δ) f) ∧
    (∀ a : E.fittingChart δ, ∃ (b : B) (m : ℕ), algebraMap B (E.fittingChart δ) (F.parameter * E.restriction δ) ^ m * a =
      algebraMap B (E.fittingChart δ) b) ∧
    MvPolynomial.C (σ := Fin E.codim) (algebraMap B (E.fittingChart δ) (E.restriction E.parameter)) ∈
      nonZeroDivisors (MvPolynomial (Fin E.codim) (E.fittingChart δ)) ∧
    IntegrallyClosedAtParameter (MvPolynomial.C (σ := Fin E.codim) (algebraMap B (E.fittingChart δ) (E.restriction E.parameter)))

def FittingIdealLeJacobian : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (N : ℕ), fittingIdealOfFamily F ≤ Ideal.span (E.restriction '' E.jacobianDets N) ⊔ Ideal.span {F.parameter ^ N}

def TaylorChartDivisibility : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (M₄ M N : ℕ), M₄ ≤ M → F.fittingExponent < M → 2 * M ≤ N →
    ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) → ∀ (Y : A →+* E.completedChartPolynomials g J),
      (∀ r : k, Y (algebraMap k A r) = algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.constantMap g J (algebraMap k A r))) →
      Y E.parameter = algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) →
      (∀ j, Y (E.coord (J j)) = algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.constantMap g J (E.coord (J j))) +
        algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ M *
          algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.X j)) →
      (∀ i, i ∉ Set.range J → Y (E.coord i) = algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.constantMap g J (E.coord i))) →
      (∀ a, algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ∣
        Y a - algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.constantMap g J a)) →
      (∀ a ∈ E.vanishingIdeal M₄, algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ M₄ ∣ Y a) ∧
      (∀ a ∈ E.jacobianIdeal N, Y (E.jacobianDet g J) ∣ Y a) ∧
      (∀ a ∈ E.newtonIdeal N, algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ M * Y (E.jacobianDet g J) ∣ Y a) ∧
      ∀ i, ∃ w, Y (E.newtonVector g J i) = Y (E.jacobianDet g J) * algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ M *
        (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.X i) +
          algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ (M - F.fittingExponent) * w)

namespace CompletionComparison

variable {R : Type u} [CommRing R]

theorem eq_zero_of_forall_pow_dvd {t : R} (hT : IsHausdorff (Ideal.span {t}) R) (x : R) (hx : ∀ n, t ^ n ∣ x) : x = 0 := by
  refine hT.haus x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hx n

theorem isUnit_one_add_mul {t : R} (hT : IsAdicComplete (Ideal.span {t}) R) (x : R) : IsUnit (1 + t * x) := by
  haveI := hT
  have h := Ideal.mem_jacobson_bot.mp
    (IsAdicComplete.le_jacobson_bot (Ideal.span {t}) (Ideal.mem_span_singleton_self t)) x
  rwa [add_comm] at h

theorem mem_nonZeroDivisors_of_dvd_pow {t d : R} (ht : t ∈ nonZeroDivisors R) {k : ℕ} (h : d ∣ t ^ k) : d ∈ nonZeroDivisors R := by
  obtain ⟨e, he⟩ := h
  have htk : t ^ k ∈ nonZeroDivisors R := pow_mem ht k
  refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (mem_nonZeroDivisors_iff.mp htk).1 x (by rw [he, mul_right_comm, hx, zero_mul])
  · exact (mem_nonZeroDivisors_iff.mp htk).2 x (by rw [he, ← mul_assoc, hx, zero_mul])

theorem mul_left_cancel_of_mem_nonZeroDivisors {s a b : R} (hs : s ∈ nonZeroDivisors R) (h : s * a = s * b) : a = b := by
  have hab : a - b = 0 := (mem_nonZeroDivisors_iff.mp hs).1 (a - b) (by rw [mul_sub, h, sub_self])
  exact sub_eq_zero.mp hab

theorem ringHom_eq_of_localization {A S Q : Type u} [CommRing A] [CommRing S] [CommRing Q] (ι : A →+* S) (s : A)
    (hloc : ∀ b : S, ∃ (a : A) (m : ℕ), ι s ^ m * b = ι a) (f₁ f₂ : S →+* Q)
    (h : f₁.comp ι = f₂.comp ι) (hs : f₁ (ι s) ∈ nonZeroDivisors Q) : f₁ = f₂ := by
  ext b
  obtain ⟨a, m, hab⟩ := hloc b
  have h1 : f₁ (ι s ^ m * b) = f₂ (ι s ^ m * b) := by
    rw [hab]; exact RingHom.congr_fun h a
  have hs' : f₂ (ι s) = f₁ (ι s) := (RingHom.congr_fun h s).symm
  rw [map_mul, map_mul, map_pow, map_pow, hs'] at h1
  exact mul_left_cancel_of_mem_nonZeroDivisors (pow_mem hs m) h1

theorem parameterCompletion_ringHom_ext {S Q : Type u} [CommRing S] [CommRing Q] (t : S)
    (hs : ∀ (n : ℕ) (x : ParameterCompletion S t), ∃ s : S, algebraMap S (ParameterCompletion S t) t ^ n ∣ x - algebraMap S (ParameterCompletion S t) s)
    (f₁ f₂ : ParameterCompletion S t →+* Q) (hQ : IsHausdorff (Ideal.span {f₁ (algebraMap S (ParameterCompletion S t) t)}) Q)
    (h : f₁.comp (algebraMap S (ParameterCompletion S t)) = f₂.comp (algebraMap S (ParameterCompletion S t))) : f₁ = f₂ := by
  ext x
  have hτ : f₂ (algebraMap S (ParameterCompletion S t) t) = f₁ (algebraMap S (ParameterCompletion S t) t) :=
    (RingHom.congr_fun h t).symm
  refine sub_eq_zero.mp (eq_zero_of_forall_pow_dvd hQ _ fun n => ?_)
  obtain ⟨s, c, hc⟩ := hs n x
  have hx : x = algebraMap S (ParameterCompletion S t) s + algebraMap S (ParameterCompletion S t) t ^ n * c := by
    rw [← hc]; ring
  have hfs : f₁ (algebraMap S (ParameterCompletion S t) s) = f₂ (algebraMap S (ParameterCompletion S t) s) :=
    RingHom.congr_fun h s
  refine ⟨f₁ c - f₂ c, ?_⟩
  rw [hx, RingHom.map_add, RingHom.map_add, map_mul, map_mul, map_pow, map_pow, hfs, hτ]
  ring

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

theorem ringHom_eq_of_comp_restriction (E : EtaleCoordinateChart F A) {Q : Type u} [CommRing Q] (f₁ f₂ : B →+* Q)
    (hQ : IsHausdorff (Ideal.span {f₁ F.parameter}) Q) (hT : f₁ F.parameter = f₂ F.parameter) (h : ∀ a, f₁ (E.restriction a) = f₂ (E.restriction a)) :
    f₁ = f₂ := by
  have key : ∀ (n : ℕ) (b : B), f₁ F.parameter ^ n ∣ f₁ b - f₂ b := by
    intro n
    induction n with
    | zero => intro b; exact ⟨f₁ b - f₂ b, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro b
      obtain ⟨a, ha⟩ := E.surjective_mod_parameter b
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
      have hb : b = E.restriction a + c * F.parameter := by rw [hc]; ring
      obtain ⟨d, hd⟩ := ih c
      refine ⟨d, ?_⟩
      rw [hb, RingHom.map_add, RingHom.map_add, map_mul, map_mul, h a, ← hT, pow_succ]
      linear_combination (f₁ F.parameter) * hd
  ext b
  exact sub_eq_zero.mp (eq_zero_of_forall_pow_dvd hQ _ fun n => key n b)

theorem taylor_pow_dvd_sub (hTay : TaylorExpansion.{u}) (hTU : TaylorUniqueness.{u}) (E : EtaleCoordinateChart F A) {R : Type u} [CommRing R]
    [Algebra k R] (y : A →ₐ[k] R) (hR : IsAdicCompleteNonZeroDivisor R (y E.parameter)) (M : ℕ) (hM : 0 < M) (J : Fin E.codim ↪ Fin E.numCoords)
    (ζ : Fin E.codim → R) (f : A →ₐ[k] R) (hfT : f E.parameter = y E.parameter)
    (hfJ : ∀ j, f (E.coord (J j)) = y (E.coord (J j)) + y E.parameter ^ M * ζ j)
    (hfo : ∀ i, i ∉ Set.range J → f (E.coord i) = y (E.coord i)) (hfm : ∀ a, f a - y a ∈ Ideal.span {y E.parameter}) :
    ∀ a, y E.parameter ^ M ∣ f a - y a := by
  classical
  let z : Fin E.numCoords → R := fun i => f (E.coord i) - y (E.coord i)
  have hzT : ∀ i, z i ∈ Ideal.span {y E.parameter} := fun i => hfm (E.coord i)
  have hzM : ∀ i, z i ∈ Ideal.span {y E.parameter ^ M} := by
    intro i
    by_cases hi : i ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hi
      have : z (J j) = y E.parameter ^ M * ζ j := by
        simp only [z, hfJ j, add_sub_cancel_left]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · have : z i = 0 := by simp only [z, hfo i hi, sub_self]
      rw [this]
      exact zero_mem _
  obtain ⟨y', ⟨hy'T, hy'c, hy'a⟩, -⟩ :=
    hTay k A E.parameter E.numCoords E.coord E.derivation E.etale_coordinates E.derivation_parameter
      E.derivation_coord R y z hR hzT
  have hfy' : f.toRingHom = y'.toRingHom := by
    refine hTU k A E.parameter E.numCoords E.coord E.etale_coordinates R f.toRingHom y'.toRingHom ?_ ?_ ?_ ?_ ?_
    · show IsHausdorff (Ideal.span {f E.parameter}) R
      rw [hfT]; exact hR.2.toIsHausdorff
    · show f E.parameter = y' E.parameter
      rw [hfT, hy'T]
    · intro r
      show f (algebraMap k A r) = y' (algebraMap k A r)
      rw [AlgHom.commutes, AlgHom.commutes]
    · intro i
      show f (E.coord i) = y' (E.coord i)
      rw [hy'c i]; simp only [z]; ring
    · intro a
      show f E.parameter ∣ f a - y' a
      rw [hfT, ← Ideal.mem_span_singleton]
      have h1 := hfm a
      have h2 := (hy'a a).1
      have : f a - y' a = (f a - y a) - (y' a - y a) := by ring
      rw [this]
      exact sub_mem h1 h2
  intro a
  have hfa : f a = y' a := RingHom.congr_fun hfy' a
  rw [hfa, ← Ideal.mem_span_singleton]
  have hspan : Ideal.span (Set.range z) ≤ Ideal.span {y E.parameter ^ M} := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hzM i
  have hsq : Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {y E.parameter ^ M} ≤ Ideal.span {y E.parameter ^ M} :=
    sup_le ((Ideal.pow_le_self two_ne_zero).trans hspan) le_rfl
  have hT2 := hsq ((hy'a a).2 M)
  have hsum : ∑ i, z i * y ((E.derivation i) a) ∈ Ideal.span {y E.parameter ^ M} :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hzM i)
  have : y' a - y a = (y' a - y a - ∑ i, z i * y ((E.derivation i) a)) + ∑ i, z i * y ((E.derivation i) a) := by ring
  rw [this]
  exact add_mem hT2 hsum

end CompletionComparison

set_option maxHeartbeats 2000000 in
open CompletionComparison in
theorem ambientChartCompletionComparison_of_lemmas (hHat : ParameterCompletionProperties.{u}) (hG7 : CompletionIntegrallyClosedAtParameter.{u}) (hTay : TaylorExpansion.{u}) (hTU : TaylorUniqueness.{u})
    (hBL : AmbientChartLifting.{u}) (hAL : FittingChartLifting.{u}) (hBF : AmbientChartProperties.{u}) (hAF : FittingChartProperties.{u})
    (hFJ : FittingIdealLeJacobian.{u}) (hT2 : TaylorChartDivisibility.{u}) (hNE : NewtonLemmaForFamilies.{u})
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (h₃ : ℕ) (hh₃ : AnnihilatesH1Cotangent F h₃)
    (A : Type u) [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) (hC : AdmissibleExponents F.fittingExponent h₃ M₄ M N) :
    AmbientChartCompletionComparison E M₄ M N := by
  classical
  intro g J hg
  unfold AdmissibleExponents at hC
  obtain ⟨hC1, hC2, hC3⟩ := hC
  have hMpos : 0 < M := by omega
  have heM : F.fittingExponent < M := by omega
  have h2MN : 2 * M ≤ N := by omega
  have hM₄M : M₄ ≤ M := hC2
  obtain ⟨-, -, htP, hICP⟩ := hAF k B F A E (E.jacobianDet g J)
  obtain ⟨hPc, hPdense, hPdvd, hPuniv⟩ := hHat (E.chartPolynomials g J) (E.chartParameter g J) htP
  have hICh : IntegrallyClosedAtParameter ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) := hG7 _ _ htP hICP
  letI instCh : Algebra k (E.completedChartPolynomials g J) :=
    (((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J)).comp (algebraMap k A)).toAlgebra
  let y₀ : A →ₐ[k] (E.completedChartPolynomials g J) :=
    { toRingHom := (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J)
      commutes' := fun r => rfl }
  have hy₀T : y₀ E.parameter = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) := rfl
  let z : Fin E.numCoords → (E.completedChartPolynomials g J) := fun i =>
    if h : ∃ j, J j = i then ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ M * (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X h.choose) else 0
  have hzJ : ∀ j, z (J j) = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ M * (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X j) := by
    intro j
    have h : ∃ j', J j' = J j := ⟨j, rfl⟩
    simp only [z, dif_pos h]
    rw [J.injective h.choose_spec]
  have hzo : ∀ i, i ∉ Set.range J → z i = 0 := by
    intro i hi
    have h : ¬ ∃ j, J j = i := fun ⟨j, hj⟩ => hi ⟨j, hj⟩
    simp only [z, dif_neg h]
  have hz : ∀ i, z i ∈ Ideal.span {y₀ E.parameter} := by
    intro i
    rw [hy₀T]
    by_cases hi : i ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hi
      rw [hzJ j]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) M hMpos)
    · rw [hzo i hi]; exact zero_mem _
  obtain ⟨Y, ⟨hYT, hYc, hYa⟩, -⟩ :=
    hTay k A E.parameter E.numCoords E.coord E.derivation E.etale_coordinates E.derivation_parameter
      E.derivation_coord (E.completedChartPolynomials g J) y₀ z hPc hz
  rw [hy₀T] at hYT
  have hYJ : ∀ j, Y (E.coord (J j)) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (E.coord (J j))) + ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ M * (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X j) := by
    intro j; rw [hYc, hzJ]; rfl
  have hYo : ∀ i, i ∉ Set.range J → Y (E.coord i) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (E.coord i)) := by
    intro i hi; rw [hYc, hzo i hi, add_zero]; rfl
  have hYdvd : ∀ a, ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ∣ Y a - (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a) := fun a => Ideal.mem_span_singleton.mp (hYa a).1
  have hYk : ∀ r : k, Y (algebraMap k A r) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (algebraMap k A r)) := fun r => by
    rw [AlgHom.commutes]; rfl
  obtain ⟨hYvan, hYjac, hYnew, hYnv⟩ :=
    hT2 k B F A E M₄ M N hM₄M heM h2MN g J hg Y.toRingHom hYk hYT hYJ hYo hYdvd
  have hYTnzd : Y E.parameter ∈ nonZeroDivisors (E.completedChartPolynomials g J) := by rw [hYT]; exact hPc.1
  have hYTic : IntegrallyClosedAtParameter (Y E.parameter) := by rw [hYT]; exact hICh
  obtain ⟨θ, hθ⟩ := hBL k B F A E N M₄ M (E.jacobianDet g J) (E.completedChartPolynomials g J) Y.toRingHom hYTnzd hYTic
    (fun a ha => by rw [show (Y.toRingHom E.parameter) = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) from hYT]; exact hYvan a ha) hYjac
    (fun a ha => by rw [show (Y.toRingHom E.parameter) = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) from hYT]; exact hYnew a ha)
  have hθY : ∀ a, θ ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) a) = Y a := fun a => RingHom.congr_fun hθ a
  refine ⟨θ, ?_, ?_⟩
  · unfold EtaleCoordinateChart.IsTaylorShift
    dsimp only
    refine ⟨fun r => ?_, ?_, fun j => ?_, fun i hi => ?_, fun a => ?_⟩
    · exact (hθY _).trans (hYk r)
    · exact (hθY _).trans hYT
    · exact (hθY _).trans (hYJ j)
    · exact (hθY _).trans (hYo i hi)
    · have h := (hYa a).1
      rw [hy₀T] at h
      show θ ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) a) - (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a) ∈ _
      rw [hθY]; exact h
  obtain ⟨hTC, hICC, hvanC, hjacC, hnewC, hlocC⟩ := hBF k B F A E N M₄ M (E.jacobianDet g J)
  obtain ⟨hCc, hCdense, hCdvd, hCuniv⟩ := hHat ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter) hTC
  have hICa : IntegrallyClosedAtParameter ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) := hG7 _ _ hTC hICC
  have hTe : E.parameter ^ (F.fittingExponent + 1) ∈ E.jacobianIdeal N := by
    unfold EtaleCoordinateChart.jacobianIdeal
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  obtain ⟨δ', hδ'⟩ := hjacC _ hTe
  have hnvmem : ∀ i, E.newtonVector g J i ∈ E.newtonIdeal N := by
    intro i
    unfold EtaleCoordinateChart.newtonIdeal EtaleCoordinateChart.newtonEntries
    exact Ideal.subset_span ⟨g, hg, J, i, rfl⟩
  choose cN hcN using fun i => hnewC _ (hnvmem i)
  letI instCa : Algebra k (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) := (((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))).comp (algebraMap A ↥(E.ambientChartAt N M₄ M g J))).comp (algebraMap k A)).toAlgebra
  let yA : A →ₐ[k] (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) := { toRingHom := (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))).comp (algebraMap A ↥(E.ambientChartAt N M₄ M g J)), commutes' := fun r => rfl }
  have hjdA : yA (E.jacobianDet g J) * (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) δ' = yA E.parameter ^ (F.fittingExponent + 1) := by
    have := congrArg (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) hδ'
    simp only [map_mul, map_pow] at this
    exact this.symm
  have hnvA : ∀ i, yA (E.newtonVector g J i) = yA (E.jacobianDet g J) * yA E.parameter ^ M * (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (cN i) := by
    intro i
    have := congrArg (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (hcN i)
    simp only [map_mul, map_pow] at this
    show (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) (E.newtonVector g J i)) = (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) (E.jacobianDet g J)) * (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter) ^ M * (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (cN i)
    rw [this]; ring
  have hvanA : ∀ a ∈ E.vanishingIdeal M₄, yA a ∈ Ideal.span {yA E.parameter ^ M₄} := by
    intro a ha
    rw [Ideal.mem_span_singleton]
    have := map_dvd (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (hvanC a ha)
    rw [map_pow] at this
    exact this
  obtain ⟨ζ, ⟨hζe, ψB, hψT, hψJ, hψo, hψa⟩, -⟩ :=
    hNE k B A F h₃ hh₃ E (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) yA N M₄ M (F.fittingExponent + 1) g J ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) δ') (fun i => (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (cN i))
      hCc hg hjdA (by omega) (by omega) (by omega) (by omega) (by omega) hnvA hvanA
  have hψT' : ψB (E.restriction E.parameter) = yA E.parameter := hψT
  have hψJ' : ∀ j, ψB (E.restriction (E.coord (J j))) = yA (E.coord (J j)) + yA E.parameter ^ M * ζ j := hψJ
  have hψo' : ∀ i, i ∉ Set.range J → ψB (E.restriction (E.coord i)) = yA (E.coord i) := hψo
  have hψa' : ∀ a, yA E.parameter ∣ ψB (E.restriction a) - yA a := fun a => Ideal.mem_span_singleton.mp (hψa a)
  have hψr : ∀ a, yA E.parameter ^ M ∣ ψB (E.restriction a) - yA a :=
    taylor_pow_dvd_sub hTay hTU E yA hCc M hMpos J ζ (ψB.comp E.restriction) hψT hψJ hψo hψa
  have hu : yA (E.jacobianDet g J) ∣ yA E.parameter ^ (F.fittingExponent + 1) := ⟨_, hjdA.symm⟩
  have huM : yA (E.jacobianDet g J) ∣ yA E.parameter ^ M := hu.trans (pow_dvd_pow _ (by omega))
  have huN : yA (E.jacobianDet g J) ∣ yA E.parameter ^ N := hu.trans (pow_dvd_pow _ (by omega))
  obtain ⟨w₀, hw₀⟩ := hψr (E.jacobianDet g J)
  have hψδ : ψB (E.restriction (E.jacobianDet g J)) =
      yA (E.jacobianDet g J) * (1 + yA E.parameter * ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) δ' * yA E.parameter ^ (M - F.fittingExponent - 2) * w₀)) := by
    have hMe : yA E.parameter ^ M = yA E.parameter ^ (F.fittingExponent + 1) *
        yA E.parameter ^ (M - F.fittingExponent - 2) * yA E.parameter := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have h1 : ψB (E.restriction (E.jacobianDet g J)) = yA (E.jacobianDet g J) + yA E.parameter ^ M * w₀ := by rw [← hw₀]; ring
    rw [h1, hMe, ← hjdA]; ring
  have hv : IsUnit (1 + yA E.parameter * ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) δ' * yA E.parameter ^ (M - F.fittingExponent - 2) * w₀)) :=
    isUnit_one_add_mul hCc.2 _
  have hle : Ideal.span (E.restriction '' E.jacobianDets N) ⊔ Ideal.span {F.parameter ^ N} ≤
      Ideal.comap ψB (Ideal.span {yA (E.jacobianDet g J)}) := by
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
      have hxJ : x ∈ E.jacobianIdeal N := by
        unfold EtaleCoordinateChart.jacobianIdeal
        exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span hx))
      have h1 : yA (E.jacobianDet g J) ∣ yA x := map_dvd (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (hjacC x hxJ)
      have h2 : ψB (E.restriction x) = (ψB (E.restriction x) - yA x) + yA x := by ring
      rw [h2]
      exact dvd_add (huM.trans (hψr x)) h1
    · rintro _ rfl
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton, map_pow, ← E.restriction_parameter, hψT']
      exact huN
  have hψpar : ψB F.parameter = yA E.parameter := by rw [← E.restriction_parameter]; exact hψT'
  obtain ⟨α, hα⟩ := hAL k B F A E (E.jacobianDet g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) ψB.toRingHom
    (by show ψB F.parameter ∈ _; rw [hψpar]; exact hCc.1)
    (by show IntegrallyClosedAtParameter (ψB F.parameter); rw [hψpar]; exact hICa)
    (fun f hf => by
      show ψB (E.restriction (E.jacobianDet g J)) ∣ ψB f
      rw [hψδ]
      exact (IsUnit.mul_right_dvd hv).mpr (Ideal.mem_span_singleton.mp (hle (hFJ k B F A E N hf))))
  let Ψ₀ : (E.chartPolynomials g J) →+* (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) := MvPolynomial.eval₂Hom α (fun j => -ζ j)
  have hΨ₀C : ∀ d, Ψ₀ (MvPolynomial.C d) = α d := fun d => MvPolynomial.eval₂_C _ _ _
  have hΨ₀X : ∀ j, Ψ₀ (MvPolynomial.X j) = -ζ j := fun j => MvPolynomial.eval₂_X _ _ _
  have hαB : ∀ b, α (algebraMap B _ b) = ψB b := fun b => RingHom.congr_fun hα b
  have hΨ₀cm : ∀ a, Ψ₀ (E.constantMap g J a) = ψB (E.restriction a) := fun a => by
    show Ψ₀ (MvPolynomial.C (algebraMap B _ (E.restriction a))) = _
    rw [hΨ₀C, hαB]
  have hΨ₀t : Ψ₀ (E.chartParameter g J) = yA E.parameter := (hΨ₀cm _).trans hψT'
  obtain ⟨Ψ, hΨ⟩ := hPuniv (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) Ψ₀ (by rw [hΨ₀t]; exact hCc.2)
  have hΨP : ∀ p, Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) p) = Ψ₀ p := fun p => RingHom.congr_fun hΨ p
  have hθTC : θ ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter) = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) := (hθY _).trans hYT
  obtain ⟨θh, hθh⟩ := hCuniv (E.completedChartPolynomials g J) θ (by rw [hθTC]; exact hPc.2)
  have hθhC : ∀ c, θh ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) c) = θ c := fun c => RingHom.congr_fun hθh c
  have hθhyA : ∀ a, θh (yA a) = Y a := fun a => (hθhC _).trans (hθY a)
  have hΨt : Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) = yA E.parameter := (hΨP _).trans hΨ₀t
  have hΨcm : ∀ a, Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a)) = ψB (E.restriction a) := fun a => (hΨP _).trans (hΨ₀cm a)
  have hΨY : ∀ a, Ψ (Y a) = yA a := by
    have key := hTU k A E.parameter E.numCoords E.coord E.etale_coordinates (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) (Ψ.comp Y.toRingHom)
      yA.toRingHom ?_ ?_ ?_ ?_ ?_
    · exact fun a => RingHom.congr_fun key a
    · show IsHausdorff (Ideal.span {Ψ (Y E.parameter)}) _
      rw [hYT, hΨt]; exact hCc.2.toIsHausdorff
    · show Ψ (Y E.parameter) = yA E.parameter
      rw [hYT, hΨt]
    · intro r
      show Ψ (Y (algebraMap k A r)) = yA (algebraMap k A r)
      rw [hYk, hΨcm]; simp only [AlgHom.commutes]
    · intro i
      show Ψ (Y (E.coord i)) = yA (E.coord i)
      by_cases hi : i ∈ Set.range J
      · obtain ⟨j, rfl⟩ := hi
        rw [hYJ, RingHom.map_add, map_mul, map_pow, hΨcm, hΨt, hΨP, hΨ₀X, hψJ']; ring
      · rw [hYo i hi, hΨcm, hψo' i hi]
    · intro a
      show Ψ (Y E.parameter) ∣ Ψ (Y a) - yA a
      rw [hYT, hΨt]
      obtain ⟨w, hw⟩ := hYdvd a
      have h1 : Ψ (Y a) = Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a)) + Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) * Ψ w := by
        rw [← map_mul, ← hw, ← RingHom.map_add]; congr 1; ring
      rw [h1, hΨcm, hΨt]
      obtain ⟨w', hw'⟩ := hψa' a
      exact ⟨w' + Ψ w, by linear_combination hw'⟩
  have hA : Ψ.comp θh = RingHom.id _ := by
    refine parameterCompletion_ringHom_ext ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter) hCdense (Ψ.comp θh) (RingHom.id _) ?_ ?_
    · show IsHausdorff (Ideal.span {Ψ (θh ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)))}) _
      rw [hθhC, hθTC, hΨt]; exact hCc.2.toIsHausdorff
    · have hloc := ringHom_eq_of_localization (algebraMap A ↥(E.ambientChartAt N M₄ M g J)) (E.parameter * (E.jacobianDet g J)) hlocC (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) (Ψ.comp θ) ?_ ?_
      · refine RingHom.ext fun c => ?_
        show Ψ (θh ((algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) c)) = (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) c
        rw [hθhC]; exact (RingHom.congr_fun hloc c).symm
      · refine RingHom.ext fun a => ?_
        show (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) a) = Ψ (θ ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) a))
        rw [hθY, hΨY]; rfl
      · rw [map_mul, map_mul]
        exact mul_mem hCc.1 (mem_nonZeroDivisors_of_dvd_pow hCc.1 hu)
  let θA : (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter)) →ₐ[k] (E.completedChartPolynomials g J) :=
    { toRingHom := θh
      commutes' := fun r => by
        show θh (yA (algebraMap k A r)) = _
        rw [hθhyA, AlgHom.commutes] }
  let β₀ : B →ₐ[k] (E.completedChartPolynomials g J) :=
    { toRingHom := (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp ((MvPolynomial.C : ↥(E.fittingChartAt g J) →+* (E.chartPolynomials g J)).comp (algebraMap B ↥(E.fittingChartAt g J)))
      commutes' := fun r => by
        show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B _ (algebraMap k B r))) =
          (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B _ (E.restriction (algebraMap k A r))))
        rw [AlgHom.commutes] }
  have hjdY : Y (E.jacobianDet g J) * θ δ' = Y E.parameter ^ (F.fittingExponent + 1) := by
    have := congrArg θ hδ'
    simp only [map_mul, map_pow, hθY] at this
    exact this.symm
  have hnvY : ∀ i, Y (E.newtonVector g J i) = Y (E.jacobianDet g J) * Y E.parameter ^ M * θ (cN i) := by
    intro i
    have := congrArg θ (hcN i)
    simp only [map_mul, map_pow, hθY] at this
    rw [this]; ring
  have hvanY : ∀ a ∈ E.vanishingIdeal M₄, Y a ∈ Ideal.span {Y E.parameter ^ M₄} := by
    intro a ha; rw [hYT, Ideal.mem_span_singleton]; exact hYvan a ha
  have hYc' : IsAdicCompleteNonZeroDivisor (E.completedChartPolynomials g J) (Y E.parameter) := by rw [hYT]; exact hPc
  obtain ⟨ζY, -, hζuniq⟩ := hNE k B A F h₃ hh₃ E (E.completedChartPolynomials g J) Y N M₄ M (F.fittingExponent + 1) g J (θ δ')
    (fun i => θ (cN i)) hYc' hg hjdY (by omega) (by omega) (by omega) (by omega) (by omega) hnvY hvanY
  have hW1 : (fun i => θh (ζ i)) = ζY := by
    refine hζuniq _ ⟨fun i => ?_, θA.comp ψB, ?_, fun j => ?_, fun i hi => ?_, fun a => ?_⟩
    · have h := Ideal.mem_span_singleton.mp (hζe i)
      rw [Ideal.mem_span_singleton, hYT]
      have h2 := map_dvd θh h
      rw [RingHom.map_add, map_pow, hθhC, hθhyA, hYT] at h2
      exact h2
    · show θh (ψB (E.restriction E.parameter)) = Y E.parameter
      rw [hψT', hθhyA]
    · show θh (ψB (E.restriction (E.coord (J j)))) = Y (E.coord (J j)) + Y E.parameter ^ M * θh (ζ j)
      rw [hψJ', RingHom.map_add, map_mul, map_pow, hθhyA, hθhyA]
    · show θh (ψB (E.restriction (E.coord i))) = Y (E.coord i)
      rw [hψo' i hi, hθhyA]
    · show θh (ψB (E.restriction a)) - Y a ∈ Ideal.span {Y E.parameter}
      obtain ⟨w, hw⟩ := hψa' a
      rw [Ideal.mem_span_singleton, ← hθhyA, ← hθhyA, ← RingHom.map_sub, hw, map_mul]
      exact dvd_mul_right _ _
  have hYnv' : ∀ i, ∃ w, Y (E.newtonVector g J i) =
      Y (E.jacobianDet g J) * ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ M * ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X i) + ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ (M - F.fittingExponent) * w) := hYnv
  have hcX : ∀ i, ∃ w, θ (cN i) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X i) + ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ (M - F.fittingExponent) * w := by
    intro i
    obtain ⟨w, hw⟩ := hYnv' i
    refine ⟨w, ?_⟩
    have hnz : Y (E.jacobianDet g J) * ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ M ∈ nonZeroDivisors (E.completedChartPolynomials g J) := by
      refine mul_mem (mem_nonZeroDivisors_of_dvd_pow hPc.1 (k := F.fittingExponent + 1) ?_) (pow_mem hPc.1 M)
      rw [← hYT]; exact ⟨_, hjdY.symm⟩
    apply mul_left_cancel_of_mem_nonZeroDivisors hnz
    rw [← hw, hnvY i, hYT]
  have hW2 : (fun i => -(algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X i)) = ζY := by
    refine hζuniq _ ⟨fun i => ?_, β₀, ?_, fun j => ?_, fun i hi => ?_, fun a => ?_⟩
    · obtain ⟨w, hw⟩ := hcX i
      rw [Ideal.mem_span_singleton, hYT]
      show ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ (M - (F.fittingExponent + 1)) ∣ -(algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X i) + θ (cN i)
      rw [hw, neg_add_cancel_left]
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J E.parameter) = Y E.parameter
      rw [hYT]
    · show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (E.coord (J j))) = Y (E.coord (J j)) + Y E.parameter ^ M * -(algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X j)
      rw [hYJ, hYT]; ring
    · show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (E.coord i)) = Y (E.coord i)
      rw [hYo i hi]
    · show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a) - Y a ∈ Ideal.span {Y E.parameter}
      rw [hYT, Ideal.mem_span_singleton]
      obtain ⟨w, hw⟩ := hYdvd a
      exact ⟨-w, by linear_combination -hw⟩
  have hζθ : ∀ j, θh (ζ j) = -(algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X j) := fun j => congrFun (hW1.trans hW2.symm) j
  have hθhψ : ∀ a, θh (ψB (E.restriction a)) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a) := by
    have key := hTU k A E.parameter E.numCoords E.coord E.etale_coordinates (E.completedChartPolynomials g J)
      (θh.comp (ψB.comp E.restriction).toRingHom) ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J)) ?_ ?_ ?_ ?_ ?_
    · exact fun a => RingHom.congr_fun key a
    · show IsHausdorff (Ideal.span {θh (ψB (E.restriction E.parameter))}) _
      rw [hψT', hθhyA, hYT]; exact hPc.2.toIsHausdorff
    · show θh (ψB (E.restriction E.parameter)) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J E.parameter)
      rw [hψT', hθhyA, hYT]
    · intro r
      show θh (ψB (E.restriction (algebraMap k A r))) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (algebraMap k A r))
      rw [← hYk, ← hθhyA]; simp only [AlgHom.commutes]
    · intro i
      show θh (ψB (E.restriction (E.coord i))) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J (E.coord i))
      by_cases hi : i ∈ Set.range J
      · obtain ⟨j, rfl⟩ := hi
        rw [hψJ', RingHom.map_add, map_mul, map_pow, hθhyA, hθhyA, hζθ, hYJ, hYT]; ring
      · rw [hψo' i hi, hθhyA, hYo i hi]
    · intro a
      show θh (ψB (E.restriction E.parameter)) ∣ θh (ψB (E.restriction a)) - (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a)
      rw [hψT', hθhyA, hYT]
      obtain ⟨w, hw⟩ := hψa' a
      obtain ⟨w', hw'⟩ := hYdvd a
      have h1 : θh (ψB (E.restriction a)) = Y a + Y E.parameter * θh w := by
        rw [← hθhyA, ← hθhyA, ← map_mul, ← RingHom.map_add, ← hw]; congr 1; ring
      rw [h1, hYT]
      exact ⟨θh w + w', by linear_combination hw'⟩
  have hparP : (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B ↥(E.fittingChartAt g J) F.parameter)) = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) :=
    congrArg (fun b => (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B ↥(E.fittingChartAt g J) b))) E.restriction_parameter.symm
  have hparP' : (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B ↥(E.fittingChart (E.jacobianDet g J)) F.parameter)) = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) :=
    congrArg (fun b => (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B ↥(E.fittingChart (E.jacobianDet g J)) b))) E.restriction_parameter.symm
  have hBeq : (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp ((MvPolynomial.C : ↥(E.fittingChartAt g J) →+* (E.chartPolynomials g J)).comp (algebraMap B ↥(E.fittingChartAt g J))) =
      θh.comp ψB.toRingHom := by
    refine ringHom_eq_of_comp_restriction E _ _ ?_ ?_ (fun a => ?_)
    · show IsHausdorff (Ideal.span {(algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B _ F.parameter))}) _
      rw [hparP]; exact hPc.2.toIsHausdorff
    · show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B _ F.parameter)) = θh (ψB F.parameter)
      rw [hψpar, hθhyA, hYT]; exact hparP
    · show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.constantMap g J a) = θh (ψB (E.restriction a))
      exact (hθhψ a).symm
  have hDeq : (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (MvPolynomial.C : ↥(E.fittingChartAt g J) →+* (E.chartPolynomials g J)) = θh.comp α := by
    obtain ⟨hfitD, hlocD, -, -⟩ := hAF k B F A E (E.jacobianDet g J)
    refine ringHom_eq_of_localization (algebraMap B _) (F.parameter * E.restriction (E.jacobianDet g J)) hlocD _ _ ?_ ?_
    · refine RingHom.ext fun b => ?_
      show (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C (algebraMap B _ b)) = θh (α (algebraMap B _ b))
      rw [hαB]; exact RingHom.congr_fun hBeq b
    · have he : F.parameter ^ F.fittingExponent ∈ fittingIdealOfFamily F := F.parameter_pow_mem_fittingIdeal
      obtain ⟨q, hq⟩ := hfitD _ he
      simp only [map_mul, RingHom.comp_apply]
      refine mul_mem ?_ (mem_nonZeroDivisors_of_dvd_pow hPc.1 (k := F.fittingExponent) ?_)
      · rw [hparP']; exact hPc.1
      · refine ⟨(algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C q), ?_⟩
        have := congrArg (fun x => (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C x)) hq
        simp only [map_mul, map_pow] at this
        rw [hparP'] at this
        exact this
  have hB : θh.comp Ψ = RingHom.id _ := by
    refine parameterCompletion_ringHom_ext (E.chartParameter g J) hPdense (θh.comp Ψ) (RingHom.id _) ?_ ?_
    · show IsHausdorff (Ideal.span {θh (Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)))}) _
      rw [hΨt, hθhyA, hYT]; exact hPc.2.toIsHausdorff
    · refine MvPolynomial.ringHom_ext (fun d => ?_) (fun j => ?_)
      · show θh (Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C d))) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.C d)
        rw [hΨP, hΨ₀C]; exact (RingHom.congr_fun hDeq d).symm
      · show θh (Ψ ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X j))) = (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (MvPolynomial.X j)
        rw [hΨP, hΨ₀X, RingHom.map_neg, hζθ, neg_neg]
  intro n
  refine ⟨fun x => ?_, fun b hb => ?_⟩
  · obtain ⟨s, w, hw⟩ := hCdense n (Ψ x)
    refine ⟨s, ?_⟩
    rw [Ideal.mem_span_singleton]
    have hx : θh (Ψ x) = x := RingHom.congr_fun hB x
    refine ⟨θh w, ?_⟩
    calc x - θ s = θh (Ψ x - (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) s) := by rw [RingHom.map_sub, hθhC, hx]
      _ = ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J)) ^ n * θh w := by rw [hw, map_mul, map_pow, hθhC, hθTC]
  · rw [Ideal.mem_span_singleton] at hb ⊢
    apply hCdvd n b
    have h1 := map_dvd Ψ hb
    rw [map_pow, hΨt] at h1
    have h2 : Ψ (θ b) = (algebraMap ↥(E.ambientChartAt N M₄ M g J) (ParameterCompletion ↥(E.ambientChartAt N M₄ M g J) ((algebraMap A ↥(E.ambientChartAt N M₄ M g J)) E.parameter))) b := by rw [← hθhC]; exact RingHom.congr_fun hA _
    rw [h2] at h1
    exact h1

end Desingularization.FunctorialResolution.FormalTubes

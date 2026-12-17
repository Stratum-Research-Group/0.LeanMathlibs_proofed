import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.Uniqueness
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.NewtonDataOfGenerators
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

open MvPolynomial Algebra

section

variable {B : Type*} {V' : Type*} {R : Type*} [CommRing B] [CommRing V'] [CommRing R]
  [Algebra B V'] [Algebra B R]

theorem exists_lift_of_isAdicComplete (ϖ : B) (hH : Subsingleton (H1Cotangent B V'))
    (hΩ : ∀ x : Ω[V'⁄B], ϖ • x = 0) (hϖ : ∀ r : R, algebraMap B R ϖ * r = 0 → r = 0) (ε : R)
    [IsAdicComplete (Ideal.span {ε}) R] (K : ℕ) (hK : ε ^ K ∈ Ideal.span {algebraMap B R ϖ * ε})
    (f : V' →ₐ[B] R ⧸ Ideal.span {algebraMap B R ϖ ^ 2 * ε}) :
    ∃! F : V' →ₐ[B] R, ∀ (x : V') (r : R),
      Ideal.Quotient.mk (Ideal.span {algebraMap B R ϖ ^ 2 * ε}) r = f x →
        F x - r ∈ Ideal.span {algebraMap B R ϖ * ε} := by
  have hle : Ideal.span {algebraMap B R ϖ ^ 2 * ε} ≤ Ideal.span {algebraMap B R ϖ * ε} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨algebraMap B R ϖ, by ring⟩)
  obtain ⟨hh, N⟩ := newtonData_of_generators (Generators.self B V') ϖ hH hΩ
  set φ : MvPolynomial V' B →ₐ[B] V' := aeval (Generators.self B V').val with hφ
  have hφs : Function.Surjective φ := fun x => ⟨X x, by simp [hφ]⟩
  choose l hl using fun x : V' => Ideal.Quotient.mk_surjective (f x)
  have hgf : (Ideal.Quotient.mkₐ B (Ideal.span {algebraMap B R ϖ ^ 2 * ε})).comp (aeval l) =
      f.comp φ :=
    MvPolynomial.algHom_ext (fun x => by simp [hφ, hl])
  have hgf' : ∀ p, Ideal.Quotient.mk (Ideal.span {algebraMap B R ϖ ^ 2 * ε}) (aeval l p) =
      f (φ p) := fun p =>
    congrArg (fun ψ => ψ p) hgf
  obtain ⟨G, hG0, hG1⟩ := N.exists_lift hϖ ε K hK (aeval l) (fun h hI => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hgf', RingHom.mem_ker.1 hI, map_zero])
  have hker : RingHom.ker φ.toRingHom ≤ RingHom.ker G.toRingHom := fun h hI =>
    RingHom.mem_ker.2 (hG0 h (RingHom.mem_ker.2 (RingHom.mem_ker.1 hI)))
  have hex : ∀ (x : V') (r : R),
      Ideal.Quotient.mk (Ideal.span {algebraMap B R ϖ ^ 2 * ε}) r = f x →
      AlgHom.liftOfSurjective φ hφs G hker x - r ∈ Ideal.span {algebraMap B R ϖ * ε} := by
    intro x r hr
    obtain ⟨p, rfl⟩ := hφs x
    rw [AlgHom.liftOfSurjective_apply]
    have h1 : aeval l p - r ∈ Ideal.span {algebraMap B R ϖ * ε} :=
      hle (Ideal.Quotient.eq.1 ((hgf' p).trans hr.symm))
    have := Ideal.add_mem _ (hG1 p) h1
    simpa using this
  refine ⟨_, hex, fun F' hF' => ?_⟩
  refine lift_unique ϖ hΩ hϖ ε _ _ (fun x => ?_)
  have := Ideal.sub_mem _ (hF' x (l x) (hl x)) (hex x (l x) (hl x))
  simpa using this

theorem isAdicComplete_of_pow_mem (π ε : R) (h1 : π ∈ Ideal.span {ε}) (K : ℕ)
    (h2 : ε ^ K ∈ Ideal.span {π}) (hc : IsAdicComplete (Ideal.span {π}) R) :
    IsAdicComplete (Ideal.span {ε}) R := by
  have hπε : ∀ n, Ideal.span {π ^ n} ≤ Ideal.span {ε ^ n} := fun n => by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).2 h1) n
  have hεπ : ∀ n, Ideal.span {ε ^ ((K + 1) * n)} ≤ Ideal.span {π ^ n} := fun n => by
    rw [pow_mul, ← Ideal.span_singleton_pow (ε ^ (K + 1)), ← Ideal.span_singleton_pow π]
    have h3 : ε ^ (K + 1) ∈ Ideal.span {π} := by
      rw [pow_succ]; exact (Ideal.span {π}).mul_mem_right ε h2
    exact Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).2 h3) n
  have hH : IsHausdorff (Ideal.span {ε}) R := ⟨fun x hx => by
    refine eq_zero_of_forall_mem π x (fun n => hεπ n ?_)
    have := hx ((K + 1) * n)
    rwa [top_pow_smul, SModEq.sub_mem, sub_zero] at this⟩
  have hP : IsPrecomplete (Ideal.span {ε}) R := ⟨fun a ha => by
    have ha' : ∀ {m n}, m ≤ n → a n - a m ∈ Ideal.span {ε ^ m} := fun {m n} hmn => by
      have := ha hmn
      rw [top_pow_smul, SModEq.sub_mem, ← neg_sub] at this
      simpa using neg_mem this
    obtain ⟨L, hL⟩ := exists_limit π (fun n => a ((K + 1) * n))
      (fun n => hεπ n (ha' (Nat.mul_le_mul_left _ n.le_succ)))
    refine ⟨L, fun n => ?_⟩
    rw [top_pow_smul, SModEq.sub_mem, ← neg_sub]
    have h3 : a ((K + 1) * n) - a n ∈ Ideal.span {ε ^ n} :=
      ha' (Nat.le_mul_of_pos_left n K.succ_pos)
    have := Ideal.add_mem _ (hπε n (hL n)) h3
    exact neg_mem (by simpa using this)⟩
  exact { hH, hP with }

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

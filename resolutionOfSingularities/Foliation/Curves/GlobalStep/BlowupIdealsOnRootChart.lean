import Foliation.Curves.GlobalStep.ChaseIntoNormalSubring
import Foliation.Curves.GlobalStep.LowerBoundAtPrimeDivisorCore

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels

universe u

section

theorem withTopInt_add_one_le_of_lt {E : ℤ} {x : WithTop ℤ} (h : (E : WithTop ℤ) < x) : ((E + 1 : ℤ) : WithTop ℤ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_top
  | coe c =>
    have : E < c := by exact_mod_cast h
    exact_mod_cast (show E + 1 ≤ c by omega)

section pow
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem powIdeal_eq_spanIn_pow_of_principal {R : Subalgebra k K} {J : IdealSheaf k K} {T : K} (h : J R = spanIn R {T}) (M : ℕ) :
    powIdeal J M R = spanIn R {T ^ M} := by
  unfold powIdeal
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq]
  congr 1
  induction M with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ j ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

end pow

section F2
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem span_tauBracketGenerators_pow_sup_le_one (ch : KummerChart D X W V L) (i₀ : Fin ch.r) {r' : ℕ} (f : Fin r' → K) (m : ℕ)
    (hgen : tauBracketGenerators ch.δ (ch.t i₀) (fun i => algebraMap K L (f i)) ⊆ ch.A') {Tx : K}
    (hTxA : algebraMap K L Tx ∈ ch.A') :
    ((Submodule.span ch.A' (tauBracketGenerators ch.δ (ch.t i₀) (fun i => algebraMap K L (f i)))) ^ m ⊔
      Submodule.span ch.A' {algebraMap K L Tx} : Submodule ch.A' L) ≤ 1 := by
  have hone : ∀ y : L, y ∈ ch.A' → y ∈ (1 : Submodule ch.A' L) := fun y hy =>
    Submodule.mem_one.2 ⟨⟨y, hy⟩, rfl⟩
  refine sup_le ?_ ?_
  · have h1 : Submodule.span ch.A' (tauBracketGenerators ch.δ (ch.t i₀) (fun i => algebraMap K L (f i))) ≤ 1 :=
      Submodule.span_le.2 (fun y hy => hone y (hgen hy))
    calc _ ≤ (1 : Submodule ch.A' L) ^ m := by
          induction m with
          | zero => rw [pow_zero, pow_zero]
          | succ j ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h1
      _ = 1 := one_pow m
  · exact Submodule.span_le.2 (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hone _ hTxA)

theorem tauBracketSup_div_mem_and_exists_le [Desingularization.PerfectBaseField k] (ch : KummerChart D X W V L) {m : ℕ} (hm : ch.m = m) {a Iτ cT : IdealSheaf k K}
    (hTB : IsTwistedBracketPower D X W V m a Iτ cT) (i₀ : Fin ch.r) (hτ : ∀ R' ∈ spec ch.A, Iτ R' = spanIn R' {ch.T i₀})
    {r' : ℕ} (f : Fin r' → K) (hf : IsGeneratedOn ch.A a (Set.range f))
    (hδA : ∀ x ∈ ch.A', ch.δ x ∈ ch.A') (ht : ch.t i₀ ∈ ch.A')
    {Jx : IdealSheaf k K} {Tx : K} {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ spec ch.A) (hJx : Jx R₀ = spanIn R₀ {Tx})
    (hTxA : algebraMap K L Tx ∈ ch.A')
    (μ : AddValuation L (WithTop ℤ)) (hcen : ∀ x ∈ ch.A', 0 ≤ μ x) {e : L} (he0 : e ≠ 0)
    (heI : e ∈ ((Submodule.span ch.A' (tauBracketGenerators ch.δ (ch.t i₀) (fun i => algebraMap K L (f i)))) ^ m ⊔
      Submodule.span ch.A' {algebraMap K L Tx} : Submodule ch.A' L)) :
    (∀ (Bq ξ : Subalgebra k L), ch.A' ≤ Bq →
        (∀ y ∈ ((Submodule.span ch.A' (tauBracketGenerators ch.δ (ch.t i₀) (fun i => algebraMap K L (f i)))) ^ m ⊔
          Submodule.span ch.A' {algebraMap K L Tx} : Submodule ch.A' L), y / e ∈ Bq) →
        IsNormal ξ → Bq ≤ ξ → (∀ y ∈ R₀, algebraMap K L y ∈ ξ) →
        ∀ x ∈ addIdeal cT Jx R₀, algebraMap K L x / e ∈ ξ) ∧
    ∃ a₀ ∈ addIdeal cT Jx R₀, μ (algebraMap K L a₀) ≤ μ e := by
  set gT := tauBracketGenerators ch.δ (ch.t i₀) (fun i => algebraMap K L (f i)) with hgT
  set I : Submodule ch.A' L := (Submodule.span ch.A' gT) ^ m ⊔ Submodule.span ch.A' {algebraMap K L Tx} with hI
  have hmemA' : ∀ x, x ∈ ch.A' ↔ IsIntegral ch.A x := fun x => by rw [← SetLike.mem_coe, ch.A'_eq]; rfl
  have hAA' : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha =>
    (hmemA' _).2 (isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨a, ha⟩))
  have hfA : ∀ i, algebraMap K L (f i) ∈ ch.A' := fun i => hAA' _ (hf.1 ⟨i, rfl⟩)
  have hgen : gT ⊆ ch.A' := tauBracketGenerators_subset ch.δ ch.A' hδA ht _ hfA
  have hEq : idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ m) = ((Submodule.span ch.A' gT ^ m : Submodule ch.A' L) : Set L) :=
    idealCarrier_span_pow ch.A' gT hgen m
  have hSame := (hTB.2.2 L ch hm i₀ hτ r' f hf).2
  unfold PowSameIntegralClosure at hSame

  obtain ⟨S, -, hSA, -, hSgen⟩ := hTB.1 ch.A ch.isChart ch.spec_subset
  have hsec : ∀ s ∈ S, s ∈ sections ch.A cT := fun s hs =>
    ⟨hSA hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs⟩
  have hS_icl : ∀ s ∈ S, algebraMap K L s ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ m)) := by
    intro s hs
    have h2 : algebraMap K L s ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal cT)) :=
      (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span
        ⟨⟨_, hAA' s (hSA hs)⟩, Ideal.subset_span ⟨s, hsec s hs, rfl⟩, rfl⟩)
    rw [hSame]; exact h2
  have hTxJ : Tx ∈ Jx R₀ := by rw [hJx]; exact Submodule.subset_span rfl
  have hTxI : algebraMap K L Tx ∈ I := Submodule.mem_sup_right (Submodule.subset_span rfl)
  refine ⟨?_, ?_⟩
  · intro Bq ξ hA'Bq hIe hN hBqξ hR₀ξ
    have hint : ∀ y : L, IsIntegral Bq y → y ∈ ξ := by
      intro y hy
      let φ : Bq →+* ξ := Subalgebra.inclusion hBqξ
      exact hN _ (IsIntegral.map_of_comp_eq φ (RingHom.id L) (RingHom.ext (fun r => rfl)) hy)
    have hSξ : ∀ s ∈ S, algebraMap K L s / e ∈ ξ := by
      intro s hs
      refine hint _ (isIntegral_div_of_mem_icl hA'Bq (I := idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ m)) ?_ _ (hS_icl s hs))
      intro y hy
      rw [hEq] at hy
      exact hIe y (Submodule.mem_sup_left hy)
    have hcT : ∀ x ∈ cT R₀, algebraMap K L x / e ∈ ξ := by
      rw [hSgen R₀ hR₀]; exact div_mem_of_mem_spanIn hR₀ξ hSξ
    have hJxξ : ∀ x ∈ Jx R₀, algebraMap K L x / e ∈ ξ := by
      rw [hJx]
      refine div_mem_of_mem_spanIn hR₀ξ ?_
      intro s hs; rw [Set.mem_singleton_iff.1 hs]; exact hBqξ (hIe _ hTxI)
    refine div_mem_of_mem_spanIn hR₀ξ ?_
    rintro s (hs | hs)
    · exact hcT s hs
    · exact hJxξ s hs
  · by_contra hcon
    push Not at hcon
    obtain ⟨E, hE⟩ := exists_int_val_eq_of_ne_zero μ he0
    have heA' : e ∈ ch.A' := by
      obtain ⟨y, hy⟩ := Submodule.mem_one.1 (span_tauBracketGenerators_pow_sup_le_one ch i₀ f m hgen hTxA heI)
      rw [← hy]; exact y.2
    have hE0 : (0 : ℤ) ≤ E := by have := hcen e heA'; rw [hE] at this; exact_mod_cast this
    have hlt : ∀ x ∈ addIdeal cT Jx R₀, ((E + 1 : ℤ) : WithTop ℤ) ≤ μ (algebraMap K L x) := fun x hx =>
      withTopInt_add_one_le_of_lt (by rw [← hE]; exact hcon x hx)
    have hext : ∀ z ∈ idealCarrier (ch.extendIdeal cT), ((E + 1 : ℤ) : WithTop ℤ) ≤ μ z := by
      rintro z ⟨w, hw, rfl⟩
      unfold KummerChart.extendIdeal at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, hy⟩ := hy
        rw [hy]
        exact hlt g (Submodule.subset_span (Or.inl (hg.2 R₀ hR₀)))
      | zero => simp
      | add a b _ _ ha hb => simp only [Subalgebra.coe_add]; exact le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
      | smul r a _ ha =>
        rw [smul_eq_mul, Subalgebra.coe_mul, AddValuation.map_mul]
        exact le_add_of_nonneg_of_le (hcen _ r.2) ha
    have hicl := le_val_of_mem_icl μ hcen (show (0 : ℤ) ≤ E + 1 by omega) hext
    have h1 : ∀ y ∈ Submodule.span ch.A' gT ^ m, ((E + 1 : ℤ) : WithTop ℤ) ≤ μ y := by
      intro y hy
      have hy' : y ∈ idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ m) := by rw [hEq]; exact hy
      have hy2 : y ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.twistedDerivativeIdeal f i₀ ^ m)) := (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hy')
      rw [hSame] at hy2
      exact hicl y hy2
    have h2 : ∀ y ∈ Submodule.span ch.A' {algebraMap K L Tx}, ((E + 1 : ℤ) : WithTop ℤ) ≤ μ y :=
      le_valuation_of_mem_span' μ hcen (fun s hs => by
        rw [Set.mem_singleton_iff.1 hs]; exact hlt Tx (Submodule.subset_span (Or.inr hTxJ)))
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 heI
    have h3 : ((E + 1 : ℤ) : WithTop ℤ) ≤ μ e := by
      rw [← hyz]; exact le_trans (le_min (h1 y hy) (h2 z hz)) (AddValuation.map_add μ _ _)
    rw [hE] at h3
    have : E + 1 ≤ E := by exact_mod_cast h3
    omega

end F2

end

end Foliation.Curves.GlobalStep

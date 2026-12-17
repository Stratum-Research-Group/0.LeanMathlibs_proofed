import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.SeriesFamilies.GeneratedByImages
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace DilatationCharts

theorem laurentMonomial_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  simp only [LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_nsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [LogCharts.laurentMonomial]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_ne_zero {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := by
  simp only [LogCharts.laurentMonomial]
  exact Units.ne_zero _

theorem monomialsLinearIndependent_dilatation {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (m : Fin r → ℤ) (hm : m ∈ Q)
    (B : Finset (Fin c)) (h : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) e Q y W) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) e Q (fun i => if i ∈ B then y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e m else y i) W := by
  classical
  unfold LogCharts.MonomialsLinearIndependent at h ⊢
  let δ : Fin c ⊕ Fin d → ℕ := Sum.elim (fun i => if i ∈ B then 1 else 0) (fun _ => 0)
  let nf : (Fin c ⊕ Fin d →₀ ℕ) → ℕ := fun f => f.sum (fun j n => δ j * n)
  have hm0 : LogCharts.laurentMonomial e m ≠ 0 := laurentMonomial_ne_zero e m
  have key_elim : ∀ j, Sum.elim (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W j
      = Sum.elim y W j * (LogCharts.laurentMonomial e m)⁻¹ ^ δ j := by
    intro j
    cases j with
    | inl i => by_cases hi : i ∈ B <;> simp [δ, hi, div_eq_mul_inv]
    | inr i => simp [δ]
  have key_prod : ∀ f : Fin c ⊕ Fin d →₀ ℕ,
      (f.prod fun j n => Sum.elim (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W j ^ n)
      = (f.prod fun j n => Sum.elim y W j ^ n) * (LogCharts.laurentMonomial e m)⁻¹ ^ nf f := by
    intro f
    simp only [key_elim, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    simp only [Finsupp.prod, nf, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [linearIndependent_iff']
  intro s g hs t ht
  let N := s.sup (fun t => nf t.2)
  have hN : ∀ t ∈ s, nf t.2 ≤ N := fun t ht => Finset.le_sup (f := fun t => nf t.2) ht
  let G : ↥Q × (Fin c ⊕ Fin d →₀ ℕ) → ↥Q × (Fin c ⊕ Fin d →₀ ℕ) :=
    fun t => (⟨(t.1 : Fin r → ℤ) + (N - nf t.2) • m, Q.add_mem t.1.2 (Q.nsmul_mem hm _)⟩, t.2)
  have hG : Function.Injective G := by
    rintro ⟨q1, f1⟩ ⟨q2, f2⟩ hq
    simp only [G, Prod.mk.injEq, Subtype.mk.injEq] at hq
    obtain ⟨h1, h2⟩ := hq
    subst h2
    exact Prod.ext (Subtype.ext (add_right_cancel h1)) rfl
  have hv := h.comp G hG
  rw [linearIndependent_iff'] at hv
  refine hv s g ?_ t ht
  have hid : ∀ i ∈ s, (LogCharts.laurentMonomial e ((G i).1 : Fin r → ℤ) * (G i).2.prod fun j n => Sum.elim y W j ^ n)
      = LogCharts.laurentMonomial e m ^ N * (LogCharts.laurentMonomial e (i.1 : Fin r → ℤ) *
          i.2.prod fun j n => Sum.elim (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W j ^ n) := by
    rintro ⟨q, f⟩ hqf
    have hle := hN _ hqf
    obtain ⟨a, ha⟩ : ∃ a, a + nf f = N := ⟨N - nf f, Nat.sub_add_cancel hle⟩
    have hNa : N - nf f = a := by omega
    simp only [G, hNa]
    rw [laurentMonomial_add, laurentMonomial_nsmul, key_prod, ← ha, pow_add, inv_pow]
    field_simp
  have hsum : (∑ i ∈ s, g i • (LogCharts.laurentMonomial e ((G i).1 : Fin r → ℤ) * (G i).2.prod fun j n => Sum.elim y W j ^ n))
      = LogCharts.laurentMonomial e m ^ N * ∑ i ∈ s, g i • (LogCharts.laurentMonomial e (i.1 : Fin r → ℤ) *
          i.2.prod fun j n => Sum.elim (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W j ^ n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hid i hi, mul_smul_comm]
  simp only [Function.comp_apply]
  rw [hsum, hs, mul_zero]

theorem generates_of_le_adjoin {k K : Type u} [Field k] [Field K] [Algebra k K] (A P' : Subalgebra k K) (S : Set K)
    (hS : S ⊆ P') (hA : A ≤ Algebra.adjoin k ((A : Set K) ∪ S))
    (hP : P' ≤ Algebra.adjoin k ((A : Set K) ∪ S)) :
    Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.IsGeneratedByImages (Subalgebra.inclusion hP).toRingHom (Subalgebra.inclusion hA).toRingHom := by
  intro T hTA hTP
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hTA ⟨x, hx⟩
    · exact hTP ⟨x, hS hx⟩
  | algebraMap a => exact hTA (algebraMap k A a)
  | add x y hx hy ihx ihy => exact T.add_mem ihx ihy
  | mul x y hx hy ihx ihy => exact T.mul_mem ihx ihy

end DilatationCharts

open DilatationCharts in
theorem isLogChartOfDilatation_of_unramified (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hU : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfUnramified k) : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfDilatation k := by
  intro K _ _ π π' A r c d e Q y W a₀ m B hE hm hrad
  obtain ⟨⟨hAfg, hAfrac, -⟩, hQfg, hsat, hcl, ⟨hMA, het⟩, hli, ha₀, hcof, -⟩ := hE
  have hm0 : LogCharts.laurentMonomial e m ≠ 0 := laurentMonomial_ne_zero e m
  have hA_le : A ≤ Algebra.adjoin k ((A : Set K) ∪ (fun i => y i / LogCharts.laurentMonomial e m) '' (B : Set (Fin c))) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hyA : ∀ i, y i ∈ A := fun i => hMA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hM'le : LogCharts.monomialSubalgebra e Q (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W
      ≤ Algebra.adjoin k ((A : Set K) ∪ (fun i => y i / LogCharts.laurentMonomial e m) '' (B : Set (Fin c))) := by
    apply Algebra.adjoin_le
    rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact hA_le (hMA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
    · by_cases hi : i ∈ B
      · simp only [hi, if_true]
        exact Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)
      · simp only [hi, if_false]
        exact hA_le (hyA i)
    · exact hA_le (hMA (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
  have hMM' : LogCharts.monomialSubalgebra (k := k) e Q y W
      ≤ LogCharts.monomialSubalgebra e Q (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W := by
    apply Algebra.adjoin_le
    rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    · by_cases hi : i ∈ B
      · have hyi : y i = (y i / LogCharts.laurentMonomial e m) * LogCharts.laurentMonomial e m :=
          (div_mul_cancel₀ _ hm0).symm
        rw [hyi]
        refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, ?_⟩)))
          (Algebra.subset_adjoin (Or.inl (Or.inl ⟨m, hm, rfl⟩)))
        simp only [hi, if_true]
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, by simp only [hi, if_false]⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  have hSsub : (fun i => y i / LogCharts.laurentMonomial e m) '' (B : Set (Fin c)) ⊆
      (LogCharts.monomialSubalgebra (k := k) e Q (fun i => if i ∈ B then y i / LogCharts.laurentMonomial e m else y i) W : Set K) := by
    rintro _ ⟨i, hi, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, by simp only [Finset.mem_coe.mp hi, if_true]⟩))
  have hs : (Subalgebra.inclusion hMA).toRingHom.FormallyUnramified := by
    unfold LogCharts.IsEtaleInclusion at het
    let _ := (Subalgebra.inclusion hMA).toRingHom.toAlgebra
    have _ := het
    exact (inferInstance : Algebra.FormallyUnramified ↥(LogCharts.monomialSubalgebra (k := k) e Q y W) ↥A)
  have hs₁ := Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.formallyUnramified_of_comp_eq_of_isGeneratedByImages
    (Subalgebra.inclusion hMA).toRingHom (Subalgebra.inclusion hM'le).toRingHom (Subalgebra.inclusion hMM').toRingHom
    (Subalgebra.inclusion hA_le).toRingHom (by ext; rfl) hs
    (generates_of_le_adjoin _ _ _ hSsub hA_le hM'le)
  refine hU K π' _ r c d e Q _ W a₀ ?_ ?_ hQfg hsat hcl ⟨hM'le, hs₁⟩
    (monomialsLinearIndependent_dilatation e Q y W m hm B hli) ha₀ hcof hrad
  · rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hAfg.sup (Subalgebra.fg_def.2 ⟨_, Set.Finite.image _ B.finite_toSet, rfl⟩)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAfrac x
    exact ⟨a, hA_le ha, b, hA_le hb, hb0, rfl⟩

end Desingularization.LogResolution.RegularSystemMonomials

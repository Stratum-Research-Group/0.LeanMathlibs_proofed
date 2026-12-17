import Foliation.AllRanks.Global.Stages.FreeTangentFromStageAction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_pow_smul_mem_of_forall_prime_not_mem {C : Type*} [CommRing C] {M : Type*} [AddCommGroup M] [Module C M] (T : Submodule C M)
    (δ : M) (f : C) (hloc : ∀ Q : Ideal C, Q.IsPrime → f ∉ Q → ∃ w ∉ Q, w • δ ∈ T) : ∃ N : ℕ, f ^ N • δ ∈ T := by
  let I : Ideal C := Submodule.comap (LinearMap.toSpanSingleton C M δ) T
  have hf : f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    by_contra hfJ
    obtain ⟨w, hwJ, hw⟩ := hloc J hJ hfJ
    exact hwJ (hIJ (show w ∈ I from hw))
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, hN⟩

theorem exists_pow_smul_mem_tangent_of_etale_offZ [IsAlgClosed k] [CharZero k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (Bc C : Subalgebra k E) (hBC : Bc ≤ C) (hfgB : Bc.FG)
    (hKB : K ≤ InvariantIdeals.fractionFieldIn Bc) (hBX : ∀ q : Ideal Bc, q.IsPrime → ∃ R ∈ X, LiesOverPoint K Bc q R)
    (T₁ : Submodule C (Derivation k C C)) (hTB : ∀ θ ∈ foliationLogTangent K F X π Bc, θ ∈ InvariantIdeals.derivationExtensions K F C T₁)
    (hEt : ∀ Q' : Ideal C, Q'.IsPrime → PrimeOffZ K X π C Q' → ∃ h ∈ C, h ∉ idealSet Q' ∧ IsEtaleOver Bc (awayE C h)) :
    ∀ δ ∈ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C), ∀ f (hf : f ∈ C), f ∈ idealOnChart K X π C →
      ∃ N : ℕ, (⟨f, hf⟩ : C) ^ N • δ ∈ T₁ := by
  classical
  intro δ hδ f hf hfP
  apply exists_pow_smul_mem_of_forall_prime_not_mem T₁ δ ⟨f, hf⟩
  intro Q' hQ' hfQ'
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨R, hRX, hlo, h1⟩ := exists_liesOver_offCentre_of_mem_idealOnChart_not_mem K X π hXv hπ C Q' hQ' f hf hfP hfQ'
  obtain ⟨h, hhC, hhQ, het⟩ := hEt Q' hQ' ⟨R, hRX, hlo, h1⟩
  have hhQ' : (⟨h, hhC⟩ : C) ∉ Q' := fun hm => hhQ ⟨_, hm, rfl⟩
  have hh0 : h ≠ 0 := by rintro rfl; exact hhQ ⟨0, Q'.zero_mem, rfl⟩
  obtain ⟨⟨δh, hδF, hδagree⟩, -⟩ := hδ
  have hδC : ∀ c ∈ C, δh c ∈ C := fun c hc => by rw [hδagree ⟨c, hc⟩]; exact (δ ⟨c, hc⟩).2
  have hT0 : δh ∈ InvariantIdeals.foliationLogDerivationExtensions K F (awayE C h) ∅ := by
    refine (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F _ ∅ δh).2 ⟨hδF, derivation_mem_awayE_of_preserves C hhC δh hδC, fun x _ hx => ?_⟩
    have hx' : x ∈ Submodule.span (awayE C h) (∅ : Set E) := hx
    rw [Submodule.span_empty, Submodule.mem_bot] at hx'
    rw [hx', map_zero]; exact (Submodule.span (awayE C h) (∅ : Set E)).zero_mem
  have hEtO : InvariantIdeals.IsEtaleOver Bc (awayE C h) := by obtain ⟨h', he⟩ := het; exact ⟨h', he⟩
  have h10 := (InvariantIdeals.logDerivationsEtaleBaseChange k E K hK F Bc (awayE C h) ∅ hfgB hKB (Set.empty_subset _) hEtO).1
  rw [h10] at hT0
  obtain ⟨m, o, t, ho, ht, hδeq⟩ := hT0

  have hq : (Q'.comap (Subalgebra.inclusion hBC)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨R', hR'X, hlo'⟩ := hBX _ hq
  have hlo'C : LiesOverPoint K C Q' R' := by
    have hdom := dominates_locE_comap hBC Q' hQ'
    exact ⟨hlo'.1.trans hdom.1, hlo'.2.trans hdom.2⟩
  have hRR : R' = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ' hR'X hRX hlo'C hlo
  have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ Bc hBX _ hq R' hR'X hlo'
  have h1' : (1 : K) ∈ π R' := by rw [hRR]; exact h1
  have h1E : (1 : E) ∈ spanIn (locE Bc (Q'.comap (Subalgebra.inclusion hBC))) (idealOnChart K X π Bc) :=
    hqc ⟨1, h1', by simp⟩
  have hp : ∃ p ∈ idealOnChart K X π Bc, ∃ hpB : p ∈ Bc,
      (⟨p, hpB⟩ : Bc) ∉ Q'.comap (Subalgebra.inclusion hBC) := by
    by_contra hno0
    have hno : ∀ p ∈ idealOnChart K X π Bc, ∀ hpB : p ∈ Bc,
        (⟨p, hpB⟩ : Bc) ∈ Q'.comap (Subalgebra.inclusion hBC) :=
      fun p hp hpB => by by_contra hh; exact hno0 ⟨p, hp, hpB, hh⟩
    have hLB : IsLocalSubalgebra (locE Bc (Q'.comap (Subalgebra.inclusion hBC))) := Localizations.isLocalSubalgebra_localizationAt hq
    have hsub : idealOnChart K X π Bc ⊆ nonUnits (locE Bc (Q'.comap (Subalgebra.inclusion hBC))) :=
      fun p hp => IntegralClosureProperties.mem_nonUnits_localization_of_mem hq (hno p hp hp.1)
    have hspan : spanIn (locE Bc (Q'.comap (Subalgebra.inclusion hBC))) (idealOnChart K X π Bc) ⊆
        nonUnits (locE Bc (Q'.comap (Subalgebra.inclusion hBC))) := by
      rw [← hBase.nonU_add hLB]; exact Submodule.span_mono hsub
    exact (hspan h1E).2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  obtain ⟨p, hpP, hpB, hpq⟩ := hp
  have hpQ : (⟨p, hBC hpB⟩ : C) ∉ Q' := hpq

  have hpt : ∀ i, p • t i ∈ foliationLogTangent K F X π Bc := by
    intro i
    obtain ⟨hF', hC', -⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F Bc ∅ (t i)).1 (ht i)
    refine ⟨Submodule.smul_mem _ _ hF', fun b hb => ?_, fun f' hf' => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul]; exact Bc.mul_mem hpB (hC' b hb)
    · rw [Derivation.smul_apply, smul_eq_mul]
      have h2 := (idealOnSubmodule K X π Bc).smul_mem (⟨t i f', hC' f' hf'.1⟩ : Bc) hpP
      rw [Subalgebra.smul_def] at h2
      rw [mul_comm]; exact h2
  have hδi := fun i => (hTB _ (hpt i)).2
  choose δi hδiT hδit using hδi

  have hMi : ∀ i, ∃ M : ℕ, h ^ M * o i ∈ C := fun i => (hBase.mem_away hhC hh0).1 (ho i)
  choose Mi hMi using hMi
  have hoC : ∀ i, h ^ (∑ j, Mi j) * o i ∈ C := by
    intro i
    have hle : Mi i ≤ ∑ j, Mi j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [show (∑ j, Mi j) = (∑ j, Mi j - Mi i) + Mi i from (Nat.sub_add_cancel hle).symm, pow_add, mul_assoc]
    exact C.mul_mem (C.pow_mem hhC _) (hMi i)
  refine ⟨⟨h, hhC⟩ ^ (∑ j, Mi j) * ⟨p, hBC hpB⟩, ?_, ?_⟩
  · intro hm
    rcases hQ'.mem_or_mem hm with h2 | h2
    · exact hhQ' (hQ'.mem_of_pow_mem _ h2)
    · exact hpQ h2
  · have heq : (⟨h, hhC⟩ ^ (∑ j, Mi j) * ⟨p, hBC hpB⟩ : C) • δ =
        ∑ i, (⟨h ^ (∑ j, Mi j) * o i, hoC i⟩ : C) • δi i := by
      apply Derivation.ext; intro c; apply Subtype.ext
      rw [derivation_finsetSum_apply_subalgebra]
      simp only [Derivation.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        SubmonoidClass.coe_pow]
      rw [← hδagree c, hδeq, InvariantIdeals.derivation_finsetSum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hδit i c, Derivation.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hδiT i)

end Foliation.AllRanks.Global.Stages

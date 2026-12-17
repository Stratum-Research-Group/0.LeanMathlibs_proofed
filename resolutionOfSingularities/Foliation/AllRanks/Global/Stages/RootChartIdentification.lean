import Foliation.AllRanks.Global.Stages.RootChartNormalFiniteType

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1600000 in

theorem normE_eq_rootChart {Dh Bh A : Subalgebra k E} {G : Set E} {ph t : E} {e : ℕ}
    (hDB : Dh ≤ Bh) (hBn : Bh ≤ normE Dh) (hph : ph ∈ Dh) (he : 0 < e) (ht : t ^ e = ph)
    (hDA : Dh ≤ A) (htA : t ∈ A) (hGA : ∀ f ∈ G, f / ph ∈ A)
    (hAfield : ∀ x ∈ A, x ∈ IntermediateField.adjoin k ((Dh : Set E) ∪ {t}))
    (hAint : ∀ x ∈ A, IsIntegral (Algebra.adjoin k ((Dh : Set E) ∪ (fun f => f / ph) '' G ∪ {t})) x) :
    normE A = rootChart Bh (spanIn Bh G) ph t := by
  set A1 := Algebra.adjoin k ((Bh : Set E) ∪ (fun f => f / ph) '' spanIn Bh G) with hA1
  have hGsp : G ⊆ spanIn Bh G := subset_spanIn_self _ _
  have htint : IsIntegral A1 t :=
    IsIntegral.of_pow he (by rw [ht]; exact isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl (hDB hph))))

  have hA1t : ∀ y ∈ Algebra.adjoin k ((A1 : Set E) ∪ {t}), IsIntegral A1 y := by
    have hle : Algebra.adjoin k ((A1 : Set E) ∪ {t}) ≤ (integralClosure A1 E).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact isIntegral_subalgebra_of_mem hy
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact htint
    exact fun y hy => hle hy
  have hsub : Algebra.adjoin k ((Dh : Set E) ∪ (fun f => f / ph) '' G ∪ {t}) ≤
      Algebra.adjoin k ((A1 : Set E) ∪ {t}) := by
    refine Algebra.adjoin_le ?_
    rintro y ((hy | ⟨f, hf, rfl⟩) | hy)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl (hDB hy))))
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨f, hGsp hf, rfl⟩)))
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hAroot : A ≤ rootChart Bh (spanIn Bh G) ph t := by
    intro x hx
    refine ⟨isIntegral_trans_subalgebra (fun y hy => Algebra.subset_adjoin (Or.inl hy)) hA1t
      (isIntegral_mono_subalgebra hsub (hAint x hx)), ?_⟩
    exact IntermediateField.adjoin.mono k _ _ (Set.union_subset_union_left _ (fun y hy => hDB hy)) (hAfield x hx)
  apply le_antisymm
  · exact normE_le_of_closed hAroot (isIntClosedInFracE_rootChart _ _ _ _)
  · rintro x ⟨hxi, hxf⟩
    have hBA : Bh ≤ normE A := hBn.trans (normE_mono hDA)
    have hA1A : A1 ≤ normE A := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hBA hy
      · have hf' : f ∈ Submodule.span Bh G := hf
        clear hf
        induction hf' using Submodule.span_induction with
        | mem z hz => exact self_le_normE A (hGA z hz)
        | zero => simp
        | add a b _ _ ha hb =>
          show (a + b) / ph ∈ normE A
          rw [add_div]; exact Subalgebra.add_mem _ ha hb
        | smul c a _ ha =>
          show (c • a) / ph ∈ normE A
          rw [Algebra.smul_def, mul_div_assoc]
          exact Subalgebra.mul_mem _ (hBA c.2) ha
    have hnA : ∀ y ∈ normE A, IsIntegral A y := fun y hy => hy.1
    refine ⟨isIntegral_trans_subalgebra (self_le_normE A) hnA (isIntegral_mono_subalgebra hA1A hxi), ?_⟩
    show x ∈ IntermediateField.adjoin k (A : Set E)
    refine IntermediateField.adjoin_le_iff.2 ?_ hxf
    rintro y (hy | hy)
    · exact (hBA hy).2
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact IntermediateField.subset_adjoin k _ htA

theorem rootChart_one_one {B : Subalgebra k E} (hB : IsIntClosedInFracE B) {J : Set E} (hJ : J ⊆ B) : rootChart B J 1 1 = B := by
  apply le_antisymm
  · exact rootChart_le_of_closed J 1 1 hB le_rfl (fun x hx => by rw [div_one]; exact hJ hx) B.one_mem
  · exact base_le_rootChart B J 1 1

theorem exists_finset_avoiding_primes {M : Type*} [CommRing M] (I : Ideal M) (S : Set M)
    (hS : ∀ q : Ideal M, q.IsPrime → I ≤ q → ∃ h ∈ S, h ∉ q) :
    ∃ H : Finset M, (H : Set M) ⊆ S ∧ ∀ q : Ideal M, q.IsPrime → I ≤ q → ∃ h ∈ H, h ∉ q := by
  have htop : I ⊔ Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨h, hhS, hq⟩ := hS m hm.isPrime (le_sup_left.trans hle)
    exact hq (hle ((le_sup_right : Ideal.span S ≤ I ⊔ Ideal.span S) (Ideal.subset_span hhS)))
  have h1 : (1 : M) ∈ I ⊔ Ideal.span S := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  obtain ⟨H, hHS, hzH⟩ := Submodule.mem_span_finite_of_mem_span hz
  refine ⟨H, hHS, fun q hq hIq => ?_⟩
  by_contra hno
  push Not at hno
  have hzq : z ∈ q := (Ideal.span_le.2 (fun x hx => hno x hx)) hzH
  exact hq.ne_top ((Ideal.eq_top_iff_one _).2 (hyz ▸ q.add_mem (hIq hy) hzq))

end Foliation.AllRanks.Global.Stages

end

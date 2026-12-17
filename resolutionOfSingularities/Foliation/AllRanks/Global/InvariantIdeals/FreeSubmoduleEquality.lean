import Foliation.AllRanks.Global.InvariantIdeals.HeightOneValuations
import Foliation.AllRanks.Global.InvariantIdeals.FreeLatticeDirectSummand

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals
open Statement.RationalCharts

section Aux

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_finset_sum_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι)
    (θ : ι → Derivation k A A) (x : A) : (∑ j ∈ s, θ j) x = ∑ j ∈ s, θ j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem coe_submodule_sum_smul_apply (C : Subalgebra k E) (T : Submodule C (Derivation k C C)) {ι : Type*} [Fintype ι] (a : ι → C)
    (v : ι → T) (x : C) :
    (((∑ j, a j • v j : T) : Derivation k C C) x : E) = ∑ j, (a j : E) * (((v j : Derivation k C C) x : C) : E) := by
  rw [Submodule.coe_sum, derivation_finset_sum_apply]
  simp

theorem sum_smul_derivation_apply {ι : Type*} [Fintype ι] (a : ι → E) (θ : ι → Derivation k E E) (x : E) :
    (∑ j, a j • θ j) x = ∑ j, a j * θ j x := by
  rw [derivation_finset_sum_apply]
  simp

theorem exists_common_denominator' (C : Subalgebra k E) (s : Finset E) (hs : ∀ x ∈ s, x ∈ fractionFieldIn C) :
    ∃ d ∈ C, d ≠ 0 ∧ ∀ x ∈ s, d * x ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, C.one_mem, one_ne_zero, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hd0, hds⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨r, hr, b, hb, hb0, hab⟩ := exists_div_ne_zero_of_mem_fractionFieldIn a (hs a (Finset.mem_insert_self a s))
    refine ⟨d * b, C.mul_mem hd hb, mul_ne_zero hd0 hb0, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have : d * b * x = d * r := by rw [hab]; field_simp
      rw [this]; exact C.mul_mem hd hr
    · have : d * b * x = b * (d * x) := by ring
      rw [this]; exact C.mul_mem hb (hds x hx)

theorem mem_of_isIntegral_of_isIntegrallyClosed (C : Subalgebra k E) (hC : IsIntegrallyClosed C) :
    ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C := by
  letI := algebraOfLe (fractionFieldIn C) C (fun a ha => mem_fractionFieldIn_of_mem C ha)
  haveI := algebraOfLe_isFractionRing (fractionFieldIn C) C (fun a ha => mem_fractionFieldIn_of_mem C ha) exists_div_ne_zero_of_mem_fractionFieldIn
  intro x hxF hx
  have hx' : IsIntegral C (⟨x, hxF⟩ : fractionFieldIn C) := by
    obtain ⟨p, hpm, hp⟩ := hx
    refine ⟨p, hpm, ?_⟩
    apply (fractionFieldIn C).val.injective
    rw [map_zero]
    have h1 := Polynomial.hom_eval₂ p (algebraMap C (fractionFieldIn C)) (fractionFieldIn C).val.toRingHom ⟨x, hxF⟩
    have h2 : (fractionFieldIn C).val.toRingHom.comp (algebraMap C (fractionFieldIn C)) = algebraMap C E := RingHom.ext fun _ => rfl
    rw [h2] at h1
    exact h1.trans hp
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (fractionFieldIn C)).1 hC hx'
  have : (y : E) = x := congrArg Subtype.val hy
  rw [← this]; exact y.2

end Aux

set_option maxHeartbeats 2000000 in

theorem freeSubmoduleEqLogDerivations' : FreeSubmoduleEqLogDerivations.{u} := by
  intro k E _ _ _ _ _ _ K hKE F C P hfg hIC hKC hPC hP0 T₁ hT₁le hfree hfin hrank hoff hmu
  classical
  have hnorm := mem_of_isIntegral_of_isIntegrallyClosed C hIC
  apply le_antisymm hT₁le
  intro δ hδ

  let b := Module.Free.chooseBasis C T₁
  let ι := Module.Free.ChooseBasisIndex C T₁
  have hext : ∀ i : ι, ∃ θ : Derivation k E E, θ ∈ foliationLogDerivationExtensions K F C P ∧
      ∀ c : C, θ c = ((((b i : T₁) : Derivation k C C) c : C) : E) :=
    fun i => (tsharp_existsUnique_ext K hKE F C P hKC _ (hT₁le (b i).2)).exists
  choose θ hθT hθc using hext
  have hθC : ∀ i, ∀ c ∈ C, θ i c ∈ C := fun i => ((mem_foliationLogDerivationExtensions_iff K F C P (θ i)).1 (hθT i)).2.1
  obtain ⟨θδ, hθδT, hθδc⟩ := (tsharp_existsUnique_ext K hKE F C P hKC δ hδ).exists

  have hform : ∀ (m : T₁) (η : Derivation k E E), (∀ c : C, η c = (((m : Derivation k C C) c : C) : E)) →
      η = ∑ i, ((b.repr m i : C) : E) • θ i := by
    intro m η hη
    apply derivation_ext_of_agree_on_chart K hKE C hKC
    intro x hx
    rw [hη ⟨x, hx⟩, sum_smul_derivation_apply]
    conv_lhs => rw [← b.sum_repr m]
    rw [coe_submodule_sum_smul_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hθc i ⟨x, hx⟩]

  have hind : LinearIndependent E θ := by
    refine linearIndependent_of_subfield_independent K (fractionFieldIn C) hKE hKC θ (fun i x hx => der_mem_fractionFieldIn C (θ i) (hθC i) hx) ?_
    intro c hc i
    obtain ⟨d, hd, hd0, hdc⟩ := exists_common_denominator' C (Finset.univ.image (fun j => (c j : E)))
      (by intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact (c j).2)
    have hdc' : ∀ j, d * (c j : E) ∈ C := fun j => hdc _ (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)
    have hsum : ∑ j, (⟨d * (c j : E), hdc' j⟩ : C) • b j = 0 := by
      apply Subtype.ext
      apply Derivation.ext
      intro x
      apply Subtype.ext
      have hx := congrArg (fun η : Derivation k E E => d * η x) hc
      simp only [sum_smul_derivation_apply, Derivation.zero_apply, mul_zero] at hx
      rw [coe_submodule_sum_smul_apply]
      simp only [ZeroMemClass.coe_zero, Derivation.zero_apply]
      rw [← hx, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hθc j x]
      ring
    have h0 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hsum i
    have h1 : d * (c i : E) = 0 := congrArg Subtype.val h0
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hd0
    · exact Subtype.ext h

  have huniq : ∀ a a' : ι → E, ∑ i, a i • θ i = ∑ i, a' i • θ i → ∀ i, a i = a' i := by
    intro a a' h i
    have h2 : ∑ i, (a i - a' i) • θ i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hind) _ h2 i)

  have hpow : ∀ (g : E) (hg : g ∈ C), g ≠ 0 → ∀ N : ℕ, (⟨g, hg⟩ : C) ^ N • δ ∈ T₁ →
      ∃ r : ι → C, θδ = ∑ i, ((r i : E) / g ^ N) • θ i := by
    intro g hg hg0 N hN
    refine ⟨fun i => b.repr ⟨_, hN⟩ i, ?_⟩
    have hgN : g ^ N ≠ 0 := pow_ne_zero N hg0
    have h1 := hform ⟨_, hN⟩ (g ^ N • θδ) (by
      intro c
      rw [Derivation.smul_apply, hθδc c, smul_eq_mul]
      show g ^ N * (((δ c : C)) : E) = ((((⟨g, hg⟩ : C) ^ N • δ) c : C) : E)
      rw [Derivation.smul_apply, smul_eq_mul]
      simp)
    have h2 : θδ = (g ^ N)⁻¹ • (g ^ N • θδ) := by rw [smul_smul, inv_mul_cancel₀ hgN, one_smul]
    rw [h2, h1, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, div_eq_inv_mul]

  obtain ⟨f0, hf0P, hf00⟩ := hP0
  have hf0C := hPC hf0P
  obtain ⟨N0, hN0⟩ := hoff δ hδ f0 hf0C hf0P
  obtain ⟨r0, hr0⟩ := hpow f0 hf0C hf00 N0 hN0
  have hcF : ∀ i, (r0 i : E) / f0 ^ N0 ∈ fractionFieldIn C := fun i =>
    div_mem (mem_fractionFieldIn_of_mem C (r0 i).2) (pow_mem (mem_fractionFieldIn_of_mem C hf0C) N0)
  have hcC : ∀ i, (r0 i : E) / f0 ^ N0 ∈ C := by
    intro i
    by_contra hci
    obtain ⟨Q, hQ, hQh, ν, hdiv, hO, hnot⟩ := exists_heightOne_divisorial_not_mem C hfg hnorm (hcF i) hci
    apply hnot

    have hrep : ∃ a : ι → E, (∀ i, a i ∈ Desingularization.LogRegularModels.localizationAt C Q) ∧ θδ = ∑ i, a i • θ i := by
      by_cases hall : ∀ f (hf : f ∈ C), f ∈ P → (⟨f, hf⟩ : C) ∈ Q
      · have hht : IsHeightOneBoundaryValuation C P ν := ⟨hdiv, Q, hQ, hQh, hall, by rw [localizationAt_ideal_eq_localizationAt hQ]; exact hO⟩
        obtain ⟨hθδF, hθδC, hθδP⟩ := (mem_foliationLogDerivationExtensions_iff K F C P θδ).1 hθδT
        have hL : θδ ∈ foliationValuationLattice K F (fractionFieldIn C) ν :=
          ⟨hθδF, mem_valuationLogDerivations_of_heightOne C P hPC ν hdiv Q hQ hall hO ⟨f0, hf0P, hf00⟩ θδ hθδC hθδP⟩
        obtain ⟨n, o, η, ho, hη, hsum⟩ := hmu ν hht hL
        choose hηF t ht hηt using hη
        refine ⟨fun i => ∑ l, o l * ((b.repr ⟨t l, ht l⟩ i : C) : E), fun i => ?_, ?_⟩
        · refine Subalgebra.sum_mem _ (fun l _ => Subalgebra.mul_mem _ ?_ (self_le_localizationAt C Q (b.repr _ i).2))
          have : o l ∈ valuationRingIn (fractionFieldIn C) ν := ho l
          rw [hO] at this; exact this
        · rw [hsum]
          have hηl : ∀ l, η l = ∑ i, ((b.repr ⟨t l, ht l⟩ i : C) : E) • θ i := fun l =>
            hform ⟨t l, ht l⟩ (η l) (hηt l)
          simp only [hηl, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_smul]
      · push Not at hall
        obtain ⟨g, hgC, hgP, hgQ⟩ := hall
        have hg0 : g ≠ 0 := by
          intro h
          apply hgQ
          have : (⟨g, hgC⟩ : C) = 0 := Subtype.ext h
          rw [this]; exact Q.zero_mem
        obtain ⟨M, hM⟩ := hoff δ hδ g hgC hgP
        obtain ⟨r, hr⟩ := hpow g hgC hg0 M hM
        refine ⟨fun i => (r i : E) / g ^ M, fun i => ?_, hr⟩
        have hgM : ((⟨g, hgC⟩ : C) ^ M) ∉ Q := fun h => hgQ (hQ.mem_of_pow_mem M h)
        have hinv := inv_mem_localizationAt_of_not_mem (⟨g, hgC⟩ ^ M : C) hgM
        show (r i : E) / g ^ M ∈ Desingularization.LogRegularModels.localizationAt C Q
        rw [div_eq_mul_inv]
        refine Subalgebra.mul_mem _ (self_le_localizationAt C Q (r i).2) ?_
        simpa using hinv
    obtain ⟨a, ha, hθa⟩ := hrep
    have := huniq _ _ (hr0.symm.trans hθa) i
    rw [this]; exact ha i

  let m : T₁ := ∑ i, (⟨(r0 i : E) / f0 ^ N0, hcC i⟩ : C) • b i
  have hm : (m : Derivation k C C) = δ := by
    apply Derivation.ext
    intro x
    apply Subtype.ext
    rw [coe_submodule_sum_smul_apply, ← hθδc x, hr0, sum_smul_derivation_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hθc i x]
  rw [← hm]
  exact m.2

end Foliation.AllRanks.Global.InvariantIdeals

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem freeSubmoduleEqLogDerivations : FreeSubmoduleEqLogDerivations.{u} := freeSubmoduleEqLogDerivations'

end Foliation.AllRanks.Global.InvariantIdeals

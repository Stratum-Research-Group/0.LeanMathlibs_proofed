import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicIndependenceProductMap

open Algebra Set TensorProduct Cardinal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

universe v

theorem exists_algEquiv_eRk_image_union_eq_add {K κ : Type v} [Field K] [Field κ] [Algebra K κ] [IsAlgClosed κ]
    (hinf : ¬ (algebraicMatroid K κ).IsRkFinite univ) {B C : Set κ}
    (fB : (algebraicMatroid K κ).IsRkFinite B) (fC : (algebraicMatroid K κ).IsRkFinite C) :
    ∃ σ : κ ≃ₐ[K] κ,
      (algebraicMatroid K κ).eRk (σ '' C ∪ B) = (algebraicMatroid K κ).eRk (σ '' C) + (algebraicMatroid K κ).eRk B := by
  obtain ⟨c, hc⟩ := (algebraicMatroid K κ).exists_isBasis C
  obtain ⟨b, hb⟩ := (algebraicMatroid K κ).exists_isBasis B
  obtain ⟨β, hβ, hbβ⟩ := hb.indep.subset_isBasis_of_subset (subset_univ b)
  have hβi : β.Infinite := fun h => hinf (hβ.isBasis'.isRkFinite_of_finite h)
  have hd : (β \ b).Infinite := hβi.sdiff (fB.finite_of_isBasis hb)
  have cf : Finite c := (fC.finite_of_isBasis hc).to_subtype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat c
  let y' : c → β := fun x => ⟨hd.natEmbedding _ (n x), (hd.natEmbedding _ (n x)).2.1⟩
  have hy' : Function.Injective y' := fun a b h =>
    hn ((hd.natEmbedding _).injective (Subtype.ext (congrArg (fun z : β => (z : κ)) h)))
  let y : c → κ := fun x => y' x
  have hy : AlgebraicIndependent K y :=
    (AlgebraicIndependent.matroid_indep_iff.mp hβ.indep).comp y' hy'
  have hx : AlgebraicIndependent K ((↑) : c → κ) :=
    AlgebraicIndependent.matroid_indep_iff.mp hc.indep
  have ht : trdeg K (MvPolynomial c K) < ℵ₀ := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq_of_injective ht (MvPolynomial.aeval ((↑) : c → κ)) (MvPolynomial.aeval y) hx hy
  have hσ' : ∀ x : c, σ x = y x := fun x => by simpa using hσ (MvPolynomial.X x)
  have hsub : σ '' c ⊆ β \ b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ' ⟨x, hx⟩]
    exact (hd.natEmbedding _ (n ⟨x, hx⟩)).2
  have hB := isBasis_image_of_injective σ.toAlgHom σ.injective hc
  refine ⟨σ, eRk_union_eq_add_of_closure_eq _ hB.closure_eq_closure.symm hb.closure_eq_closure.symm ?_⟩
  have hi : (algebraicMatroid K κ).Indep (σ '' c ∪ b) :=
    hβ.indep.subset (union_subset (hsub.trans sdiff_subset) hbβ)
  have hdis : Disjoint (σ '' c) b := disjoint_sdiff_left.mono_left hsub
  have := hB.indep.eRk_eq_encard
  exact hi.eRk_eq_encard.trans ((encard_union_eq hdis).trans
    (congrArg₂ (· + ·) this.symm hb.indep.eRk_eq_encard.symm))

section
variable {κ ι : Type*} [Field κ]

def LinearIndependentWithCoeffsIn (S : Set κ) (m : ι → κ) (J : Set ι) : Prop :=
  ∀ c : ι →₀ κ, (∀ i, c i ≠ 0 → i ∈ J) → (∀ i, c i ∈ S) →
    Finsupp.linearCombination κ m c = 0 → c = 0

theorem linearCombination_mapRange_algebraMap {F : Type*} [CommRing F] [Algebra F κ] (m : ι → κ) (l : ι →₀ F) :
    Finsupp.linearCombination κ m (l.mapRange (algebraMap F κ) (map_zero _)) =
      Finsupp.linearCombination F m l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Algebra.smul_def]

theorem linearIndepOn_iff_linearIndependentWithCoeffsIn {F : Type*} [CommRing F] [Algebra F κ] (hF : Function.Injective (algebraMap F κ))
    (m : ι → κ) (J : Set ι) : LinearIndepOn F m J ↔ LinearIndependentWithCoeffsIn (range (algebraMap F κ)) m J := by
  rw [linearIndepOn_iff]
  constructor
  · intro h c hJ hS hc
    choose g hg using hS
    let l : ι →₀ F := Finsupp.onFinset c.support g (fun i hi => by
      rw [Finsupp.mem_support_iff, ← hg]; exact fun h => hi (hF (by simpa using h)))
    have hl : c = l.mapRange (algebraMap F κ) (map_zero _) := by ext i; simp [l, hg]
    have : l = 0 := by
      refine h l (fun i hi => hJ i ?_) (by rw [← linearCombination_mapRange_algebraMap, ← hl, hc])
      have : g i ≠ 0 := by simpa [l] using hi
      rw [← hg]; exact fun h => this (hF (by simpa using h))
    rw [hl, this]; simp
  · intro h l hl h0
    have := h (l.mapRange (algebraMap F κ) (map_zero _)) (fun i hi => hl (by
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h; simp [h] at hi)) (fun i => ⟨l i, by simp⟩) (by rw [linearCombination_mapRange_algebraMap, h0])
    ext i
    exact hF (by simpa using DFunLike.congr_fun this i)

theorem LinearIndependentWithCoeffsIn.mono {S T : Set κ} {m : ι → κ} {J J' : Set ι} (h : LinearIndependentWithCoeffsIn T m J') (hS : S ⊆ T)
    (hJ : J ⊆ J') : LinearIndependentWithCoeffsIn S m J :=
  fun c h1 h2 h3 => h c (fun i hi => hJ (h1 i hi)) (fun i => hS (h2 i)) h3

theorem exists_linearCombination_eq_zero_coeff_eq_one {A : Subfield κ} {m : ι → κ} {J : Set ι} {i : ι} (hJ : LinearIndependentWithCoeffsIn A m J)
    (h : ¬ LinearIndependentWithCoeffsIn A m (insert i J)) : ∃ c : ι →₀ κ, (∀ j, c j ≠ 0 → j ∈ insert i J) ∧
      (∀ j, c j ∈ A) ∧ Finsupp.linearCombination κ m c = 0 ∧ c i = 1 := by
  simp only [LinearIndependentWithCoeffsIn, not_forall] at h
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hi : c i ≠ 0 := fun h0 => h4 (hJ c (fun j hj => (h1 j hj).resolve_left
    (fun e => hj (e ▸ h0))) h2 h3)
  refine ⟨(c i)⁻¹ • c, fun j hj => h1 j (fun h => hj (by simp [h])), fun j => ?_, ?_, ?_⟩
  · exact A.mul_mem (A.inv_mem (h2 i)) (h2 j)
  · rw [map_smul, h3, smul_zero]
  · simp [hi]

theorem linearIndependentWithCoeffsIn_of_inter {A B D : Subfield κ} (hA : A ≤ D) (hB : B ≤ D) (m : ι → κ)
    (dA : ∀ J, LinearIndependentWithCoeffsIn A m J → LinearIndependentWithCoeffsIn D m J) (dB : ∀ J, LinearIndependentWithCoeffsIn B m J → LinearIndependentWithCoeffsIn D m J)
    (h : LinearIndependentWithCoeffsIn ((A : Set κ) ∩ B) m univ) : LinearIndependentWithCoeffsIn D m univ := by
  have br : ∀ J, LinearIndepOn D m J ↔ LinearIndependentWithCoeffsIn D m J := fun J => by
    rw [linearIndepOn_iff_linearIndependentWithCoeffsIn Subtype.val_injective]
    have : range (algebraMap D κ) = D := Subtype.range_coe
    rw [this]
  obtain ⟨J, hJ, hmax⟩ := exists_maximal_linearIndepOn' D m
  rw [br] at hJ
  refine hJ.mono subset_rfl fun i _ => ?_
  by_contra hi
  have hn : ¬ LinearIndependentWithCoeffsIn D m (insert i J) := fun h' =>
    hi (hmax _ (subset_insert _ _) ((br _).mpr h') ▸ mem_insert i J)
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_linearCombination_eq_zero_coeff_eq_one (hJ.mono hA subset_rfl) (fun h' => hn (dA _ h'))
  obtain ⟨d, d1, d2, d3, d4⟩ := exists_linearCombination_eq_zero_coeff_eq_one (hJ.mono hB subset_rfl) (fun h' => hn (dB _ h'))
  have hcd : c - d = 0 := by
    refine hJ _ (fun j hj => ?_) (fun j => D.sub_mem (hA (c2 j)) (hB (d2 j)))
      (by rw [map_sub, c3, d3, sub_zero])
    have hji : j ≠ i := by rintro rfl; simp [c4, d4] at hj
    by_cases h0 : c j = 0
    · exact (d1 j (fun h => hj (by simp [h, h0]))).resolve_left hji
    · exact (c1 j h0).resolve_left hji
  have e : c = d := sub_eq_zero.mp hcd
  have := h c (fun _ _ => mem_univ _) (fun j => ⟨c2 j, e ▸ d2 j⟩) c3
  simp [this] at c4

theorem linearIndependentWithCoeffsIn_of_eRk_union_eq_add {K : Type*} [Field K] [Algebra K κ] [IsAlgClosed K] {C D : Set κ}
    (fC : (algebraicMatroid K κ).IsRkFinite C) (hDRkFinite : (algebraicMatroid K κ).IsRkFinite D)
    (h : (algebraicMatroid K κ).eRk (D ∪ C) = (algebraicMatroid K κ).eRk D + (algebraicMatroid K κ).eRk C) (m : ι → κ)
    (hm : ∀ i, m i ∈ adjoin K C) (J : Set ι) (hJ : LinearIndependentWithCoeffsIn (range (algebraMap K κ)) m J) :
    LinearIndependentWithCoeffsIn D m J := by
  have hf : (algebraicMatroid K κ).closure (range (adjoin K D).val) = (algebraicMatroid K κ).closure D := by
    rw [← closure_adjoin D]; simp
  have hg : (algebraicMatroid K κ).closure (range (adjoin K C).val) = (algebraicMatroid K κ).closure C := by
    rw [← closure_adjoin C]; simp
  have i1 := productMap_injective_of_eRk_union_eq_add _ _ Subtype.val_injective Subtype.val_injective
    (isRkFinite_of_closure_eq _ hf hDRkFinite) (isRkFinite_of_closure_eq _ hg fC) (eRk_union_eq_add_of_closure_eq _ hf hg h)
  have ld : (adjoin K D).LinearDisjoint (adjoin K C) :=
    Subalgebra.linearDisjoint_iff_injective.mpr i1
  rw [← linearIndepOn_iff_linearIndependentWithCoeffsIn (algebraMap K κ).injective] at hJ
  have h1 : LinearIndependent K (fun j : J => (⟨m j, hm j⟩ : adjoin K C)) :=
    LinearIndependent.of_comp (adjoin K C).val.toLinearMap hJ
  have h2 : LinearIndepOn (adjoin K D) m J := ld.linearIndependent_right_of_flat h1
  rw [linearIndepOn_iff_linearIndependentWithCoeffsIn Subtype.val_injective] at h2
  exact h2.mono (fun x hx => ⟨⟨x, subset_adjoin hx⟩, rfl⟩) subset_rfl

theorem algebraicIndependent_iff_linearIndependentWithCoeffsIn {K : Type*} [Field K] [Algebra K κ] (x : ι → κ) :
    AlgebraicIndependent K x ↔ LinearIndependentWithCoeffsIn (range (algebraMap K κ))
      (fun s : ι →₀ ℕ => s.prod fun i n => x i ^ n) univ := by
  rw [← linearIndepOn_iff_linearIndependentWithCoeffsIn (algebraMap K κ).injective, linearIndepOn_univ_iff]
  have e : (fun s : ι →₀ ℕ => s.prod fun i n => x i ^ n) =
      (MvPolynomial.aeval (R := K) x).toLinearMap ∘ MvPolynomial.basisMonomials ι K := by
    ext s; simp [MvPolynomial.aeval_monomial]
  rw [e]
  refine ⟨fun h => (MvPolynomial.basisMonomials ι K).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  exact (MvPolynomial.aeval (R := K) x).toLinearMap.injective_of_linearIndependent
    (MvPolynomial.basisMonomials ι K).span_eq h

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

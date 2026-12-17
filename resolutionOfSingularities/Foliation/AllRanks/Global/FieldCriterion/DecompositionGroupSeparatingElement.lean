import Foliation.AllRanks.Global.FieldCriterion.ZariskiMainGoingUpSubalgebras
import Foliation.AllRanks.Global.FieldCriterion.AutomorphismExtension

noncomputable section
universe u
namespace Foliation.AllRanks.Global.FieldCriterion
open Compat.Torification Classical Polynomial FieldCriterion

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_integralClosureInField {A : Subalgebra k E} {F : IntermediateField k E} {Ω : IntermediateField F E} {y : E} :
    y ∈ integralClosureInField A Ω ↔ IsIntegral A y ∧ y ∈ Ω := by
  exact Iff.rfl

theorem algEquiv_apply_eq_self_of_mem_le {F : IntermediateField k E} {A : Subalgebra k E} (hAF : A ≤ F.toSubalgebra) (σ : E ≃ₐ[F] E)
    {a : E} (ha : a ∈ A) : σ a = a :=
  σ.commutes ⟨a, hAF ha⟩

theorem isIntegral_algEquiv_apply {F : IntermediateField k E} {A : Subalgebra k E} (hAF : A ≤ F.toSubalgebra) (σ : E ≃ₐ[F] E)
    {y : E} (hy : IsIntegral A y) : IsIntegral A (σ y) :=
  IsIntegral.map_of_comp_eq (RingHom.id A) (σ : E →+* E) (by ext a; exact (algEquiv_apply_eq_self_of_mem_le hAF σ a.2).symm) hy

theorem algEquiv_apply_mem_of_normal {F : IntermediateField k E} {Ω : IntermediateField F E} [Normal F Ω] (σ : E ≃ₐ[F] E) {y : E}
    (hy : y ∈ Ω) : σ y ∈ Ω := by
  have h := AlgEquiv.restrictNormal_commutes σ Ω ⟨y, hy⟩
  have e : (algebraMap Ω E) ⟨y, hy⟩ = y := rfl
  rw [e] at h
  rw [← h]
  exact (σ.restrictNormal Ω ⟨y, hy⟩).2

theorem algEquiv_apply_mem_integralClosureInField {F : IntermediateField k E} {A : Subalgebra k E} (hAF : A ≤ F.toSubalgebra)
    {Ω : IntermediateField F E} [Normal F Ω] (σ : E ≃ₐ[F] E) {y : E} (hy : y ∈ integralClosureInField A Ω) :
    σ y ∈ integralClosureInField A Ω := by
  rw [mem_integralClosureInField] at hy ⊢
  exact ⟨isIntegral_algEquiv_apply hAF σ hy.1, algEquiv_apply_mem_of_normal σ hy.2⟩

theorem mem_decompositionSet {F : IntermediateField k E} {R : Subalgebra k E} {S : Set E} {σ : E ≃ₐ[F] E} :
    σ ∈ decompositionSet F R S ↔ ∀ y ∈ R, (σ y ∈ S ↔ y ∈ S) := Iff.rfl

theorem decompositionSet_congr {F : IntermediateField k E} {A : Subalgebra k E} {Ω : IntermediateField F E} {S : Set E}
    {σ₁ σ₂ : E ≃ₐ[F] E} (h : ∀ y ∈ Ω, σ₁ y = σ₂ y) :
    σ₁ ∈ decompositionSet F (integralClosureInField A Ω) S ↔ σ₂ ∈ decompositionSet F (integralClosureInField A Ω) S := by
  simp only [mem_decompositionSet]
  constructor
  · intro H y hy; rw [← h y (mem_integralClosureInField.1 hy).2]; exact H y hy
  · intro H y hy; rw [h y (mem_integralClosureInField.1 hy).2]; exact H y hy

theorem decompositionSet_trans {F : IntermediateField k E} {A : Subalgebra k E} (hAF : A ≤ F.toSubalgebra)
    {Ω : IntermediateField F E} [Normal F Ω] {S : Set E} {ρ σ : E ≃ₐ[F] E}
    (hρ : ρ ∈ decompositionSet F (integralClosureInField A Ω) S) (hσ : σ ∈ decompositionSet F (integralClosureInField A Ω) S) :
    ρ.trans σ ∈ decompositionSet F (integralClosureInField A Ω) S := by
  intro y hy
  rw [AlgEquiv.trans_apply]
  exact (hσ _ (algEquiv_apply_mem_integralClosureInField hAF ρ hy)).trans (hρ y hy)

theorem decompositionSet_of_trans {F : IntermediateField k E} {A : Subalgebra k E} (hAF : A ≤ F.toSubalgebra)
    {Ω : IntermediateField F E} [Normal F Ω] {S : Set E} {ρ σ : E ≃ₐ[F] E}
    (hρ : ρ ∈ decompositionSet F (integralClosureInField A Ω) S) (hρσ : ρ.trans σ ∈ decompositionSet F (integralClosureInField A Ω) S) :
    σ ∈ decompositionSet F (integralClosureInField A Ω) S := by
  intro z hz
  have hz' : ρ.symm z ∈ integralClosureInField A Ω := algEquiv_apply_mem_integralClosureInField hAF ρ.symm hz
  have h1 := hρσ _ hz'
  rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] at h1
  rw [h1, ← hρ _ hz', AlgEquiv.apply_symm_apply]

theorem decompositionSet_symm {F : IntermediateField k E} {A : Subalgebra k E} (hAF : A ≤ F.toSubalgebra)
    {Ω : IntermediateField F E} [Normal F Ω] {S : Set E} {σ : E ≃ₐ[F] E}
    (hσ : σ ∈ decompositionSet F (integralClosureInField A Ω) S) : σ.symm ∈ decompositionSet F (integralClosureInField A Ω) S := by
  intro y hy
  rw [← hσ _ (algEquiv_apply_mem_integralClosureInField hAF σ.symm hy), AlgEquiv.apply_symm_apply]

theorem prod_mem_and_notMem_idealSet {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) {ι : Type*} (s : Finset ι)
    (g : ι → E) (hR : ∀ i ∈ s, g i ∈ R) (hn : ∀ i ∈ s, g i ∉ Stages.idealSet P) :
    (∏ i ∈ s, g i) ∈ R ∧ (∏ i ∈ s, g i) ∉ Stages.idealSet P := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using R.one_mem, ?_⟩
    simp only [Finset.prod_empty]
    intro h
    obtain ⟨h1, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 h
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [show (1 : R) = ⟨1, h1⟩ from rfl]; exact h2))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ih' := ih (fun i hi => hR i (Finset.mem_insert_of_mem hi)) (fun i hi => hn i (Finset.mem_insert_of_mem hi))
    have hRa := hR a (Finset.mem_insert_self a s)
    exact ⟨R.mul_mem hRa ih'.1, mul_not_mem_idealSet_of_isPrime hP hRa ih'.1 (hn a (Finset.mem_insert_self a s)) ih'.2⟩

theorem isMaximal_of_forall_sub_algebraMap_mem_idealSet {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime)
    (hres : ∀ y ∈ R, ∃ c : k, y - algebraMap k E c ∈ Stages.idealSet P) : P.IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), fun J x hPJ hxP hxJ => ?_⟩
  obtain ⟨c, hc⟩ := hres x x.2
  obtain ⟨h1, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hxP
    convert h2 using 2
    simp
  have e : (1 : R) = algebraMap k R c⁻¹ * x - algebraMap k R c⁻¹ * ⟨(x : E) - algebraMap k E c, h1⟩ := by
    apply Subtype.ext
    simp only [OneMemClass.coe_one, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [mul_sub, sub_sub_cancel, ← _root_.map_mul, inv_mul_cancel₀ hc0, _root_.map_one]
  rw [e]
  exact J.sub_mem (J.mul_mem_left _ hxJ) (J.mul_mem_left _ (hPJ h2))

theorem exists_mem_integralClosureInField_mem_idealSet_separating_decompositionSet (hk : IsAlgClosed k) (hE : IsAlgClosed E) (F : IntermediateField k E) (A : Subalgebra k E)
    (hAF : A ≤ F.toSubalgebra) (Ω : IntermediateField F E) [FiniteDimensional F Ω] [Normal F Ω]
    (P : Ideal (integralClosureInField A Ω)) (hP : P.IsPrime) (hres : ∀ a ∈ A, ∃ c : k, a - algebraMap k E c ∈ Stages.idealSet P) :
    ∃ θ : E, θ ∈ integralClosureInField A Ω ∧ θ ∈ Stages.idealSet P ∧
      (∀ σ : E ≃ₐ[F] E, σ ∈ decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P) → σ θ = θ) ∧
      (∀ σ : E ≃ₐ[F] E, σ ∉ decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P) → σ θ ∉ Stages.idealSet P) := by
  have hAR : A ≤ (integralClosureInField A Ω) := fun a ha => mem_integralClosureInField.2 ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : A)), Ω.algebraMap_mem ⟨a, hAF ha⟩⟩
  have hres' : ∀ y ∈ (integralClosureInField A Ω), ∃ c : k, y - algebraMap k E c ∈ (Stages.idealSet P) := fun y hy =>
    exists_const_sub_mem_idealSet_of_isIntegral hAR hP hres hy (mem_integralClosureInField.1 hy).1
  have hmax : P.IsMaximal := isMaximal_of_forall_sub_algebraMap_mem_idealSet hP hres'
  haveI : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.of_finite F Ω
  choose e he using fun τ : (Ω ≃ₐ[F] Ω) => exists_algEquiv_extending Ω ((Ω.val).comp τ.toAlgHom)
  have he' : ∀ τ : Ω ≃ₐ[F] Ω, ∀ y (hy : y ∈ Ω), e τ y = ((τ ⟨y, hy⟩ : Ω) : E) := fun τ y hy => he τ ⟨y, hy⟩

  have hK : ∀ (σ : E ≃ₐ[F] E) (τ : Ω ≃ₐ[F] Ω), ∀ y ∈ Ω, σ (e τ y) = e (τ.trans (σ.restrictNormal Ω)) y := by
    intro σ τ y hy
    rw [he' τ y hy, he' _ y hy, AlgEquiv.trans_apply]
    exact (AlgEquiv.restrictNormal_commutes σ Ω (τ ⟨y, hy⟩)).symm
  have he1 : ∀ y ∈ Ω, e 1 y = y := fun y hy => by rw [he' 1 y hy]; rfl

  let σR : (Ω ≃ₐ[F] Ω) → ((integralClosureInField A Ω) →+* (integralClosureInField A Ω)) := fun τ =>
    ((((e τ : E →ₐ[F] E).restrictScalars k).comp (integralClosureInField A Ω).val).codRestrict (integralClosureInField A Ω) (fun y => algEquiv_apply_mem_integralClosureInField hAF (e τ) y.2)).toRingHom
  let J : (Ω ≃ₐ[F] Ω) → Ideal (integralClosureInField A Ω) := fun τ => P.comap (σR τ)
  have hJprime : ∀ τ, (J τ).IsPrime := fun τ => Ideal.comap_isPrime (σR τ) P
  have hJ : ∀ τ, ∀ y : (integralClosureInField A Ω), y ∈ J τ ↔ e τ y ∈ (Stages.idealSet P) := by
    intro τ y
    show σR τ y ∈ P ↔ _
    rw [mem_idealSet_iff_exists_mem_ideal]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
  have hJP : ∀ τ, J τ = P ↔ e τ ∈ (decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P)) := by
    intro τ
    constructor
    · intro h y hy
      have := hJ τ ⟨y, hy⟩
      rw [h] at this
      rw [← this, mem_idealSet_iff_exists_mem_ideal]
      exact ⟨fun h' => ⟨hy, h'⟩, fun ⟨_, h'⟩ => h'⟩
    · intro h
      ext y
      rw [hJ τ y, h y y.2, mem_idealSet_iff_exists_mem_ideal]
      exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨y.2, h'⟩⟩

  obtain ⟨x, hxP, hxJ⟩ : ∃ x : (integralClosureInField A Ω), x ∈ P ∧ ∀ τ, J τ ≠ P → x ∉ J τ := by
    by_contra hcon
    push_neg at hcon
    have hsub : (P : Set (integralClosureInField A Ω)) ⊆ ⋃ τ ∈ (↑(Finset.univ.filter (fun τ => J τ ≠ P)) : Set (Ω ≃ₐ[F] Ω)), (J τ : Set (integralClosureInField A Ω)) := by
      intro y hy
      obtain ⟨τ, hτ, hyτ⟩ := hcon y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨τ, hτ, hyτ⟩
    obtain ⟨τ, hτ, hle⟩ := (Ideal.subset_union_prime 1 1 (fun τ _ _ _ => hJprime τ)).1 hsub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact hτ (hmax.eq_of_le (hJprime τ).ne_top hle).symm
  have hxR : (x : E) ∈ (integralClosureInField A Ω) := x.2
  have hxΩ : (x : E) ∈ Ω := (mem_integralClosureInField.1 hxR).2
  have hxpP : (x : E) ∈ (Stages.idealSet P) := mem_idealSet_iff_exists_mem_ideal.2 ⟨x.2, hxP⟩
  let Dfin : Finset (Ω ≃ₐ[F] Ω) := Finset.univ.filter (fun τ => e τ ∈ (decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P)))
  have h1D : (1 : Ω ≃ₐ[F] Ω) ∈ Dfin := by
    simp only [Dfin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    rw [he1 y (mem_integralClosureInField.1 hy).2]

  have hinvL : ∀ σ : E ≃ₐ[F] E, (σ.restrictNormal Ω).trans (σ.symm.restrictNormal Ω) = 1 := by
    intro σ; ext z
    rw [AlgEquiv.trans_apply, AlgEquiv.one_apply]
    have h1 := AlgEquiv.restrictNormal_commutes σ.symm Ω (σ.restrictNormal Ω z)
    have h2 := AlgEquiv.restrictNormal_commutes σ Ω z
    change ((σ.symm.restrictNormal Ω (σ.restrictNormal Ω z) : Ω) : E) = (z : E)
    change ((σ.symm.restrictNormal Ω (σ.restrictNormal Ω z) : Ω) : E) = σ.symm ((σ.restrictNormal Ω z : Ω) : E) at h1
    change ((σ.restrictNormal Ω z : Ω) : E) = σ (z : E) at h2
    rw [h1, h2, AlgEquiv.symm_apply_apply]
  have hinvR : ∀ σ : E ≃ₐ[F] E, (σ.symm.restrictNormal Ω).trans (σ.restrictNormal Ω) = 1 := by
    intro σ
    have := hinvL σ.symm
    rwa [AlgEquiv.symm_symm] at this

  have hDtr : ∀ (σ : E ≃ₐ[F] E) (τ : Ω ≃ₐ[F] Ω), (e (τ.trans (σ.restrictNormal Ω)) ∈ (decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P)) ↔ (e τ).trans σ ∈ (decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P))) := by
    intro σ τ
    refine decompositionSet_congr (fun y hy => ?_)
    rw [AlgEquiv.trans_apply, hK σ τ y hy]
  refine ⟨∏ τ ∈ Dfin, e τ x, ?_, ?_, ?_, ?_⟩
  · exact Subalgebra.prod_mem (integralClosureInField A Ω) (fun τ _ => algEquiv_apply_mem_integralClosureInField hAF (e τ) hxR)
  · rw [← Finset.mul_prod_erase Dfin _ h1D, he1 x hxΩ, mul_comm]
    exact mul_mem_idealSet_of_mem (Subalgebra.prod_mem (integralClosureInField A Ω) (fun τ _ => algEquiv_apply_mem_integralClosureInField hAF (e τ) hxR)) hxpP
  · intro σ hσ
    rw [_root_.map_prod]
    refine Finset.prod_nbij' (fun τ => τ.trans (σ.restrictNormal Ω)) (fun τ => τ.trans (σ.symm.restrictNormal Ω))
      ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Dfin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact (hDtr σ τ).2 (decompositionSet_trans hAF hτ hσ)
    · intro τ hτ
      simp only [Dfin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact (hDtr σ.symm τ).2 (decompositionSet_trans hAF hτ (decompositionSet_symm hAF hσ))
    · intro τ _
      ext z
      have := DFunLike.congr_fun (hinvL σ) (τ z)
      rw [AlgEquiv.trans_apply, AlgEquiv.one_apply] at this
      exact congrArg Subtype.val this
    · intro τ _
      ext z
      have := DFunLike.congr_fun (hinvR σ) (τ z)
      rw [AlgEquiv.trans_apply, AlgEquiv.one_apply] at this
      exact congrArg Subtype.val this
    · intro τ _
      exact hK σ τ x hxΩ
  · intro σ hσ
    rw [_root_.map_prod]
    have := prod_mem_and_notMem_idealSet hP Dfin (fun τ => σ (e τ x)) (fun τ _ => algEquiv_apply_mem_integralClosureInField hAF σ (algEquiv_apply_mem_integralClosureInField hAF (e τ) hxR))
      (fun τ hτ => by
        simp only [Dfin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        rw [hK σ τ x hxΩ]
        have hnD : e (τ.trans (σ.restrictNormal Ω)) ∉ (decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P)) := fun h =>
          hσ (decompositionSet_of_trans hAF hτ ((hDtr σ τ).1 h))
        have hne : J (τ.trans (σ.restrictNormal Ω)) ≠ P := fun h => hnD ((hJP _).1 h)
        exact (hJ _ x).not.1 (hxJ _ hne))
    exact this.2

end Foliation.AllRanks.Global.FieldCriterion
